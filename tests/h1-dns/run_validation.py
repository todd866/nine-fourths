#!/usr/bin/env python3
"""Run the pre-registered synthetic validation suite (a), (b), and (c).

Validations (PREREGISTRATION.md §5):
  (a) Random-phase solenoidal Gaussian field (N = 32, E(k) ~ k^{-5/3}): must give NULL.
  (b) Spectrum-matched field with imposed triad phase coupling (N = 32): must give DETECTED.
  (c) Self-written forced 3D pseudo-spectral Navier-Stokes DNS (N = 48, forced on 1 <= |k| <= 2,
      several eddy turnovers, CPU only): run the exact frozen decision rule and report honestly.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np

from h1_dns.stats import H1TestConfig, evaluate_h1_test
from h1_dns.synthetic import (
    generate_coupled_triad_field,
    generate_gaussian_solenoidal_field,
    run_forced_ns_dns,
)
from h1_dns.triads import select_band_triads


def main() -> int:
    t_all = time.perf_counter()
    results = {}

    # ------------------------------------------------------------------
    # (a) Random-phase solenoidal Gaussian field (N = 32)
    # ------------------------------------------------------------------
    print("=" * 72)
    print("VALIDATION (a): Random-phase solenoidal Gaussian field (N = 32)")
    print("=" * 72)
    cfg_32 = H1TestConfig(
        k_min=2.0,
        k_max=10.0,
        n_triads=2000,
        n_surrogates=500,
        alpha=0.01,
        z_floor=3.0,
        triad_seed=20261204,
        phase_seed=100001,
        sign_seed=200001,
    )
    triads_32 = select_band_triads(
        N=32, k_min=cfg_32.k_min, k_max=cfg_32.k_max, n_triads=cfg_32.n_triads, seed=cfg_32.triad_seed
    )
    u_gauss = generate_gaussian_solenoidal_field(
        N=32, k_min=1.0, k_max=10.0, slope=-5.0 / 3.0, energy=1.0, seed=42
    )
    res_a = evaluate_h1_test(u_gauss, cfg_32, is_fourier=True, triads=triads_32)
    print(res_a.format_summary("Validation (a): Random-phase Gaussian (N=32)"))
    results["a_gaussian"] = res_a.to_dict()

    # ------------------------------------------------------------------
    # (b) Spectrum-matched field with imposed triad phase coupling (N = 32)
    # ------------------------------------------------------------------
    print("\n" + "=" * 72)
    print("VALIDATION (b): Spectrum-matched imposed triad phase coupling (N = 32)")
    print("=" * 72)
    u_coupled, n_locked = generate_coupled_triad_field(
        u_gauss, triads_32, coupling_strength=0.85, lock_fraction=1.0, seed=123
    )
    # Verify exact spectrum preservation
    max_spec_diff = float(np.max(np.abs(np.sum(np.abs(u_coupled) ** 2, axis=-1) - np.sum(np.abs(u_gauss) ** 2, axis=-1))))
    print(f"Locked {n_locked} unique k2 triad modes; max | |u_coupled(k)|^2 - |u_gauss(k)|^2 | = {max_spec_diff:.3e}")
    res_b = evaluate_h1_test(u_coupled, cfg_32, is_fourier=True, triads=triads_32)
    print(res_b.format_summary("Validation (b): Imposed triad phase coupling (N=32)"))
    results["b_coupled"] = res_b.to_dict()
    results["b_coupled"]["n_locked_k2"] = n_locked
    results["b_coupled"]["max_mode_energy_diff"] = max_spec_diff

    # ------------------------------------------------------------------
    # (c) Forced 3D pseudo-spectral Navier-Stokes DNS (N = 48)
    # ------------------------------------------------------------------
    print("\n" + "=" * 72)
    print("VALIDATION (c): Forced 3D pseudo-spectral Navier-Stokes DNS (N = 48)")
    print("=" * 72)
    dns = run_forced_ns_dns(
        N=48,
        nu=0.018,
        eps_force=0.30,
        k_force_max=2.0,
        dt=0.005,
        n_steps=1600,
        n_snapshots=4,
        spinup_fraction=0.5,
        seed=20261204,
    )
    print(
        f"DNS finished in {dns.wall_seconds:.2f} s | N={dns.N}, nu={dns.nu}, eps_force={dns.eps_force}, "
        f"T={dns.t_final:.2f} ({dns.eddy_turnovers:.2f} eddy turnovers)"
    )
    print(
        f"Final state: E={dns.energy_history[-1]:.4f}, diss={dns.dissipation_history[-1]:.4f}, "
        f"Re_lambda={dns.re_lambda_final:.1f}, kmax*eta={dns.kmax_eta_final:.2f}, "
        f"Pi_mid={dns.scale_flux_history[-1]:+.5f} (mean last half={np.mean(dns.scale_flux_history[len(dns.scale_flux_history)//2:]):+.5f})"
    )

    cfg_48 = H1TestConfig(
        k_min=3.0,
        k_max=14.0,
        n_triads=2000,
        n_surrogates=500,
        alpha=0.01,
        z_floor=3.0,
        triad_seed=20261204,
        phase_seed=100001,
        sign_seed=200001,
    )
    triads_48 = select_band_triads(
        N=48, k_min=cfg_48.k_min, k_max=cfg_48.k_max, n_triads=cfg_48.n_triads, seed=cfg_48.triad_seed
    )
    res_c_final = evaluate_h1_test(dns.u_hat_final, cfg_48, is_fourier=True, triads=triads_48)
    print("\n" + res_c_final.format_summary("Validation (c): Forced 3D NS DNS (N=48, final snapshot)"))

    snap_summaries = []
    print("\nStationary snapshot consistency check (4 snapshots across second half of DNS):")
    for idx, (snap, t_s) in enumerate(zip(dns.snapshots, dns.snapshot_times)):
        r_s = evaluate_h1_test(snap, cfg_48, is_fourier=True, triads=triads_48)
        print(
            f"  snap {idx} (t={t_s:.2f}): T_S={r_s.T_S_vs_phase.observed:+.4e} "
            f"(z_ph={r_s.T_S_vs_phase.z_score:+.2f}, p_ph={r_s.T_S_vs_phase.p_value_two_sided:.4f}; "
            f"z_sg={r_s.T_S_vs_sign.z_score:+.2f}, p_sg={r_s.T_S_vs_sign.p_value_two_sided:.4f}) | "
            f"T_band={r_s.T_band_vs_phase.observed:+.4e} (p_ph={r_s.T_band_vs_phase.p_value_two_sided:.4f}) | "
            f"b2_par={r_s.b2_par_vs_phase.observed:.4e} (z={r_s.b2_par_vs_phase.z_score:+.2f}) | "
            f"b2_perp={r_s.b2_perp_vs_phase.observed:.4e} (z={r_s.b2_perp_vs_phase.z_score:+.2f}) | "
            f"Pi={r_s.scale_flux_mid:+.4e} | verdict={r_s.verdict}"
        )
        snap_summaries.append({"t": t_s, **r_s.to_dict()})

    results["c_dns"] = {
        "dns_meta": {
            "N": dns.N,
            "nu": dns.nu,
            "eps_force": dns.eps_force,
            "dt": dns.dt,
            "n_steps": dns.n_steps,
            "t_final": dns.t_final,
            "eddy_turnovers": dns.eddy_turnovers,
            "wall_seconds": dns.wall_seconds,
            "energy_final": float(dns.energy_history[-1]),
            "dissipation_final": float(dns.dissipation_history[-1]),
            "re_lambda_final": dns.re_lambda_final,
            "kmax_eta_final": dns.kmax_eta_final,
            "scale_flux_final": float(dns.scale_flux_history[-1]),
            "scale_flux_second_half_mean": float(
                np.mean(dns.scale_flux_history[len(dns.scale_flux_history) // 2 :])
            ),
        },
        "final_snapshot": res_c_final.to_dict(),
        "snapshots": snap_summaries,
    }

    out_json = Path(__file__).resolve().parent / "validation_summary.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nTotal validation runtime: {time.perf_counter() - t_all:.2f} s")
    print(f"Saved JSON summary to {out_json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
