"""Comprehensive unit tests for the H1 separating-test and triad phase cascade pipeline."""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pytest

import fetch_jhtdb
from h1_dns.cli import apply_3d_tukey_window, main as cli_main
from h1_dns.stats import (
    H1TestConfig,
    _evaluate_channel_surrogates,
    _evaluate_surrogate_batch,
    evaluate_h1_ensemble,
    evaluate_h1_test,
)
from h1_dns.surrogates import (
    TriadSurrogateSampler,
    gaussian_spectrum_matched_field,
    phase_surrogate_field,
    rademacher_surrogate_field,
    translate_field,
    two_point_sign_symmetric,
)
from h1_dns.synthetic import (
    _rotational_rhs_dealiased,
    generate_coupled_triad_field,
    generate_gaussian_solenoidal_field,
    run_forced_ns_dns,
)
from h1_dns.triads import (
    adjugate_2x2,
    bicoherence_sq,
    bicoherence_triads,
    build_triad_set,
    compute_triad_slices_batch,
    compute_triad_slices_exact,
    compute_triad_slices_extended_exact,
    dealias_mask,
    extract_triad_channels,
    extract_triad_components,
    field_energy,
    grid_wavevectors,
    is_pos_wave,
    leray_project_field,
    leray_project_vec,
    navier_quad_pseudospectral,
    pos_rep,
    scale_flux,
    select_band_triads,
    separating_test_2x2,
    shell_spectrum,
    to_fourier,
    to_physical,
    tri_form_on_triad,
    triad_solenoidal_frame,
    wave_sign,
    witness_field_values,
)


# ---------------------------------------------------------------------------
# 1. Exact Lean Witness & Separating Test Identities (SeparatingTest.lean, Triads.lean)
# ---------------------------------------------------------------------------


def test_separating_test_simultaneous_diagonal_vanishes():
    """Matches Whole.separatingTest_simultaneous_diagonal on arbitrary U D_i V triples."""
    rng = np.random.default_rng(7)
    for _ in range(25):
        U = rng.standard_normal((2, 2))
        V = rng.standard_normal((2, 2))
        d0, d1, d2 = rng.standard_normal((3, 2))
        M0 = U @ np.diag(d0) @ V
        M1 = U @ np.diag(d1) @ V
        M2 = U @ np.diag(d2) @ V
        S = separating_test_2x2(M0, M1, M2)
        assert np.allclose(S, 0.0, atol=1e-13)


def test_lean_witness_exact_slices_and_separating_test():
    """Reproduces Triads.nsSlicesR_zero/one/two and Triads.nsSlicesR_separatingTest_eq."""
    (k1, k2, k3), (u1, u2, u3) = witness_field_values()
    # Verify witness modes are solenoidal: k . u(k) = 0
    assert abs(np.dot(k1, u1)) < 1e-15
    assert abs(np.dot(k2, u2)) < 1e-15
    assert abs(np.dot(k3, u3)) < 1e-15

    M0, M1, M2 = compute_triad_slices_exact(u1, u2, u3, k1, k2, k3, normalize=False)
    assert np.allclose(M0, [[-2.0, 0.0], [0.0, -2.0]], atol=1e-14)
    assert np.allclose(M1, [[-2.0, 0.0], [0.0, 0.0]], atol=1e-14)
    assert np.allclose(M2, [[0.0, -1.0], [-1.0, 0.0]], atol=1e-14)

    S = separating_test_2x2(M0, M1, M2)
    assert np.allclose(S, [[0.0, -4.0], [4.0, 0.0]], atol=1e-14)


def test_batch_slices_match_exact_sym_tri_form():
    """Vectorised slices_from_components must match literal Triads.symTriForm on every triad."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=11)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=40, seed=99)

    for normalize in (False, True):
        M0_b, M1_b, M2_b = compute_triad_slices_batch(u_hat, triads, normalize=normalize)
        for t in range(triads.n_triads):
            k1, k2, k3 = triads.k1[t], triads.k2[t], triads.k3[t]
            u1 = u_hat[tuple(k1 % N)]
            u2 = u_hat[tuple(k2 % N)]
            u3 = u_hat[tuple(k3 % N)]
            M0_e, M1_e, M2_e = compute_triad_slices_exact(
                u1, u2, u3, k1, k2, k3, normalize=normalize
            )
            assert np.allclose(M0_b[t], M0_e, atol=1e-13)
            assert np.allclose(M1_b[t], M1_e, atol=1e-13)
            assert np.allclose(M2_b[t], M2_e, atol=1e-13)


def test_translation_invariance_and_triad_negation_invariance():
    """Matches Triads.triForm_translate_invariant and exact O(3)/negation invariance of S."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=19)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=30, seed=21)

    M0, M1, M2 = compute_triad_slices_batch(u_hat, triads, normalize=True)
    S = separating_test_2x2(M0, M1, M2)

    u_shift = translate_field(u_hat, shift=(0.73, -1.41, 2.19))
    M0_s, M1_s, M2_s = compute_triad_slices_batch(u_shift, triads, normalize=True)
    S_s = separating_test_2x2(M0_s, M1_s, M2_s)

    assert np.allclose(M0_s, M0, atol=1e-13)
    assert np.allclose(M1_s, M1, atol=1e-13)
    assert np.allclose(M2_s, M2, atol=1e-13)
    assert np.allclose(S_s, S, atol=1e-13)

    # Triad negation (k1, k2, k3) -> (-k1, -k2, -k3) leaves S strictly invariant
    neg_triads = build_triad_set(N, -triads.k1, -triads.k2, -triads.k3)
    M0_n, M1_n, M2_n = compute_triad_slices_batch(u_hat, neg_triads, normalize=True)
    S_n = separating_test_2x2(M0_n, M1_n, M2_n)
    assert np.allclose(S_n, S, atol=1e-13)


def test_pure_2d_flow_has_zero_separating_test():
    """Purely 2D flow (u_z = 0, k_z = 0) has zero out-of-plane component Y=0 => S=0."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=31)
    # Restrict to k_z = 0 plane with u_z = 0
    u_2d = np.zeros_like(u_hat)
    u_2d[:, :, 0, 0] = u_hat[:, :, 0, 0]
    u_2d[:, :, 0, 1] = u_hat[:, :, 0, 1]
    u_2d = leray_project_field(u_2d, zero_mean=True)

    # Pick planar triads in k_z = 0 plane
    triads_all = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=300, seed=33)
    planar = (triads_all.k1[:, 2] == 0) & (triads_all.k2[:, 2] == 0) & (triads_all.k3[:, 2] == 0)
    assert np.any(planar)
    t_2d = build_triad_set(N, triads_all.k1[planar], triads_all.k2[planar], triads_all.k3[planar])
    M0, M1, M2 = compute_triad_slices_batch(u_2d, t_2d, normalize=True)
    S = separating_test_2x2(M0, M1, M2)
    assert np.allclose(S, 0.0, atol=1e-14)


def test_collinear_shear_null_and_rejection():
    """Matches PhaseCascade.collinear_separatingTest_eq_zero and collinear_scaleFlux_eq_zero."""
    N = 16
    kx, ky, kz, _ = grid_wavevectors(N)
    # 1D collinear shear along axis k0 = (1, 0, 0): only (m, 0, 0) modes active with u_x = 0
    rng = np.random.default_rng(37)
    u_col = np.zeros((N, N, N, 3), dtype=np.complex128)
    for m in (1, 2, 3, 4):
        v = np.array([0.0, rng.standard_normal() + 1j * rng.standard_normal(), rng.standard_normal() + 1j * rng.standard_normal()])
        u_col[m, 0, 0, :] = v
        u_col[N - m, 0, 0, :] = np.conj(v)
    # Zero scale flux across every cutoff (PhaseCascade.collinear_scaleFlux_eq_zero)
    for k_sq_cut in (1, 4, 9):
        assert abs(scale_flux(u_col, k_sq_cut=k_sq_cut, dealias=True)) < 1e-14
    # Collinear triad (1,0,0), (2,0,0), (-3,0,0) has zero symTriForm and is rejected by build_triad_set
    from h1_dns.triads import sym_tri_form_on_triad

    k1c, k2c, k3c = np.array([1, 0, 0]), np.array([2, 0, 0]), np.array([-3, 0, 0])
    a1, a3 = u_col[1, 0, 0], u_col[N - 3, 0, 0]
    b1, b3 = u_col[1, 0, 0] * 1j, u_col[N - 3, 0, 0] * 1j
    c2 = u_col[2, 0, 0]
    assert abs(sym_tri_form_on_triad(a1, a3, b1, b3, c2, k1c, k2c, k3c)) < 1e-15
    with pytest.raises(ValueError, match="collinear"):
        build_triad_set(N, np.array([[1, 0, 0]]), np.array([[2, 0, 0]]), np.array([[-3, 0, 0]]))


def test_large_band_256_triad_selection_path():
    """Verify the real-run JHTDB band (N=256, k in [4, 24], N_T=2000) selects valid triads fast."""
    triads = select_band_triads(N=256, k_min=4.0, k_max=24.0, n_triads=2000, seed=20261204)
    assert triads.n_triads == 2000
    assert np.all(triads.k1 + triads.k2 + triads.k3 == 0)
    n1 = np.linalg.norm(triads.k1, axis=1)
    n2 = np.linalg.norm(triads.k2, axis=1)
    n3 = np.linalg.norm(triads.k3, axis=1)
    assert np.all((n1 >= 4.0 - 1e-9) & (n2 <= 24.0 + 1e-9))
    assert np.all((n1 < n3) & (n3 < n2))
    assert np.all(triads.g_par > 0.0)
    # Every k2 lies in positive half-space (canonical antipodal deduplication)
    assert all(is_pos_wave(k) for k in triads.k2[:50])


# ---------------------------------------------------------------------------
# 2. PhaseCascade Half-Space Predicates, Bicoherence, and Surrogates
# ---------------------------------------------------------------------------


def test_half_space_predicates_match_lean():
    """Matches PhaseCascade.isPosWave_zero, isPosWave_neg_of_ne_zero, posRep_neg, waveSign_neg."""
    assert is_pos_wave((0, 0, 0)) is False
    assert wave_sign((0, 0, 0)) == 0
    for k0 in (-2, -1, 0, 1, 2):
        for k1 in (-2, -1, 0, 1, 2):
            for k2 in (-2, -1, 0, 1, 2):
                k = (k0, k1, k2)
                nk = (-k0, -k1, -k2)
                if k == (0, 0, 0):
                    continue
                assert is_pos_wave(nk) == (not is_pos_wave(k))
                assert pos_rep(nk) == pos_rep(k)
                assert is_pos_wave(pos_rep(k)) is True
                assert wave_sign(nk) == -wave_sign(k)
                assert wave_sign(k) in (-1, 1)


def test_bicoherence_lagrange_identity_and_bounds():
    """Matches PhaseCascade.bicoherence_lagrange_identity and bicoherenceSq_le_one."""
    rng = np.random.default_rng(101)
    X = rng.standard_normal(12) + 1j * rng.standard_normal(12)
    Y = rng.standard_normal(12) + 1j * rng.standard_normal(12)

    lhs = 2.0 * (
        np.sum(np.abs(X) ** 2) * np.sum(np.abs(Y) ** 2) - np.abs(np.sum(X * Y)) ** 2
    )
    diff = X[:, None] * np.conj(Y[None, :]) - X[None, :] * np.conj(Y[:, None])
    rhs = float(np.sum(np.abs(diff) ** 2))
    assert np.isclose(lhs, rhs, rtol=1e-13, atol=1e-13)

    b2 = bicoherence_sq(X, Y)
    assert 0.0 <= b2 <= 1.0
    # Perfect phase locking: Y = conj(X) -> b^2 == 1
    assert np.isclose(bicoherence_sq(X, np.conj(X)), 1.0, atol=1e-14)
    # Zero denominator -> 0
    assert bicoherence_sq(np.zeros(4), Y[:4]) == 0.0


def test_surrogates_preserve_incomp_real_and_exact_spectrum():
    """Matches PhaseCascade.phaseSurrogate_isIncomp, _isReal, _modeNormSq, _fieldEnergy."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=55)
    kx, ky, kz, _ = grid_wavevectors(N)
    e0 = field_energy(u_hat)
    normsq0 = np.sum(np.abs(u_hat) ** 2, axis=-1)
    _, spec0 = shell_spectrum(u_hat)
    rng = np.random.default_rng(56)

    for fn in (phase_surrogate_field, rademacher_surrogate_field):
        u_s = fn(u_hat, rng)
        # Incompressibility: k . u_s(k) = 0
        div = kx * u_s[..., 0] + ky * u_s[..., 1] + kz * u_s[..., 2]
        assert np.max(np.abs(div)) < 1e-13
        # Reality: physical-space imaginary part vanishes
        u_phys_c = np.fft.fftn(u_s, axes=(0, 1, 2))
        assert np.max(np.abs(u_phys_c.imag)) < 1e-13
        # Exact per-mode energy |u(k)|^2 and total energy preserved
        assert np.allclose(np.sum(np.abs(u_s) ** 2, axis=-1), normsq0, atol=1e-14)
        assert np.isclose(field_energy(u_s), e0, rtol=1e-14)

    # Spectrum-matched centered Gaussian preserves shell E(k) and solenoidal reality
    u_g = gaussian_spectrum_matched_field(u_hat, rng)
    _, spec_g = shell_spectrum(u_g)
    assert np.allclose(spec_g, spec0, rtol=1e-12, atol=1e-14)
    assert np.max(np.abs(np.fft.fftn(u_g, axes=(0, 1, 2)).imag)) < 1e-13


def test_two_point_sign_symmetric_exact_zero_mean():
    """Matches PhaseCascade.signSymmetric_expected_scaleFlux_eq_zero and oddness of S."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=71)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=30, seed=72)
    ens = two_point_sign_symmetric(u_hat)

    flux_mean = sum(w * scale_flux(f, k_sq_cut=9, dealias=True) for w, f in ens)
    assert abs(flux_mean) < 1e-14

    S_mean = np.zeros((2, 2), dtype=np.float64)
    for w, f in ens:
        M0, M1, M2 = compute_triad_slices_batch(f, triads, normalize=True)
        S_mean += w * np.mean(separating_test_2x2(M0, M1, M2), axis=0)
    assert np.allclose(S_mean, 0.0, atol=1e-15)


def test_fast_triad_surrogate_matches_full_grid_surrogate():
    """Verify fast TriadSurrogateSampler matches full-grid phaseSurrogate algebraically."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=81)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=50, seed=82)

    # Apply one full-grid phase surrogate and extract exact multipliers F_t
    rng = np.random.default_rng(83)
    u_surr = phase_surrogate_field(u_hat, rng)

    M0_full, M1_full, M2_full = compute_triad_slices_batch(u_surr, triads, normalize=True)
    S_full = separating_test_2x2(M0_full, M1_full, M2_full)
    ts_full = float(np.mean(S_full[:, 0, 1]))
    tb_full = float(
        separating_test_2x2(
            np.mean(M0_full, axis=0), np.mean(M1_full, axis=0), np.mean(M2_full, axis=0)
        )[0, 1]
    )
    b2p_full, b2o_full = bicoherence_triads(u_surr, triads, unit_normalize=True)

    # Extract exact per-mode ratio factor on each triad leg from u_surr / u_hat
    u1_0 = u_hat[triads.idx1]
    u2_0 = u_hat[triads.idx2]
    u3_0 = u_hat[triads.idx3]
    u1_s = u_surr[triads.idx1]
    u2_s = u_surr[triads.idx2]
    u3_s = u_surr[triads.idx3]
    f1 = np.einsum("ij,ij->i", np.conj(u1_0), u1_s) / np.sum(np.abs(u1_0) ** 2, axis=1)
    f2 = np.einsum("ij,ij->i", np.conj(u2_0), u2_s) / np.sum(np.abs(u2_0) ** 2, axis=1)
    f3 = np.einsum("ij,ij->i", np.conj(u3_0), u3_s) / np.sum(np.abs(u3_0) ** 2, axis=1)
    F_t = (f1 * f2 * f3)[None, :]

    u1_par, u2_par, u2_perp, u3_par, u3_perp, w = extract_triad_components(u_hat, triads)
    t_par_n = 1j * triads.g_par * (u1_par * u2_par * u3_par) / w
    y_val_n = triads.c13 * (u1_par * u2_perp * u3_perp) / w

    n1 = np.linalg.norm(u1_0, axis=1)
    n2 = np.linalg.norm(u2_0, axis=1)
    n3 = np.linalg.norm(u3_0, axis=1)
    X_p = np.sign(triads.g_par) * (u1_par / n1) * (u3_par / n3)
    Y_p = u2_par / n2
    X_o = np.sign(triads.c13) * (u1_par / n1) * (u3_perp / n3)
    Y_o = u2_perp / n2

    ts_fast, tb_fast, b2p_fast, b2o_fast = _evaluate_surrogate_batch(
        t_par_n,
        y_val_n,
        X_p * Y_p,
        float(np.sum(np.abs(X_p) ** 2) * np.sum(np.abs(Y_p) ** 2)),
        X_o * Y_o,
        float(np.sum(np.abs(X_o) ** 2) * np.sum(np.abs(Y_o) ** 2)),
        F_t,
    )
    assert np.isclose(ts_fast[0], ts_full, atol=1e-13)
    assert np.isclose(tb_fast[0], tb_full, atol=1e-13)
    assert np.isclose(b2p_fast[0], b2p_full, atol=1e-13)
    assert np.isclose(b2o_fast[0], b2o_full, atol=1e-13)


# ---------------------------------------------------------------------------
# 3. Pseudo-Spectral Navier-Stokes Equivalence & Conservation
# ---------------------------------------------------------------------------


def test_pseudospectral_matches_brute_force_lean_navier_quad():
    """Verify convective and rotational FFT RHS match brute-force Triads.navierQuad to <1e-13."""
    N = 8
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=2.0, seed=91)
    dmask = dealias_mask(N)
    u_hat = u_hat * dmask[..., None]

    n_conv = navier_quad_pseudospectral(u_hat, u_hat, dealias=True)
    kx, ky, kz, k_sq = grid_wavevectors(N)
    inv_ksq = np.where(k_sq > 0, 1.0 / np.where(k_sq > 0, k_sq, 1), 0.0)
    n_rot = _rotational_rhs_dealiased(u_hat, kx, ky, kz, inv_ksq, dmask[..., None])

    # Brute-force Triads.navierQuad sum over active modes |k| < N/3
    active_idx = np.argwhere(dmask)
    active_k = np.stack([kx[dmask], ky[dmask], kz[dmask]], axis=1)
    idx_of_k = {tuple(int(x) for x in k): tuple(int(i) for i in idx) for k, idx in zip(active_k, active_idx)}

    n_brute = np.zeros_like(u_hat)
    for p_tuple, p_idx in idx_of_k.items():
        up = u_hat[p_idx]
        for q_tuple, q_idx in idx_of_k.items():
            k_tuple = (p_tuple[0] + q_tuple[0], p_tuple[1] + q_tuple[1], p_tuple[2] + q_tuple[2])
            k_idx = idx_of_k.get(k_tuple)
            if k_idx is not None:
                n_brute[k_idx] += 1j * np.dot(q_tuple, up) * u_hat[q_idx]
    for k_tuple, k_idx in idx_of_k.items():
        n_brute[k_idx] = leray_project_vec(np.array(k_tuple), n_brute[k_idx])
    n_brute[0, 0, 0, :] = 0.0

    assert np.allclose(n_conv, n_brute, atol=1e-13)
    assert np.allclose(n_rot, n_brute, atol=1e-13)

    # Inviscid energy conservation: Triads.energy_conservation -> Re(T(u, u, u)) = 0
    tri_uuu = np.sum(np.conj(u_hat) * n_rot)
    assert abs(tri_uuu) < 1e-13

    # Exact scaleFlux conservation: scaleFlux + highFlux == 0
    low = k_sq <= 2
    high = k_sq > 2
    pi_low = -float(np.real(np.sum(np.conj(u_hat[low]) * n_rot[low])))
    pi_high = -float(np.real(np.sum(np.conj(u_hat[high]) * n_rot[high])))
    assert abs(pi_low + pi_high) < 1e-13


def test_inviscid_dns_conserves_energy():
    """Short inviscid unforced DNS run (nu=0, eps_force=0) must conserve kinetic energy."""
    res = run_forced_ns_dns(
        N=16, nu=0.0, eps_force=0.0, dt=0.005, n_steps=40, n_snapshots=1, seed=202
    )
    e0 = res.energy_history[0]
    e_end = res.energy_history[-1]
    assert abs(e_end - e0) / e0 < 1e-6


# ---------------------------------------------------------------------------
# 4. Statistical Test Calibration on Synthetic Fields (a) & (b) + CLI
# ---------------------------------------------------------------------------


def test_statistical_test_gaussian_null_and_coupled_detection():
    """Validation (a) Gaussian field gives NULL; (b) imposed coupling gives DETECTED."""
    N = 24
    cfg = H1TestConfig(
        k_min=2.0,
        k_max=7.0,
        n_triads=600,
        n_surrogates=200,
        alpha=0.01,
        z_floor=3.0,
        triad_seed=20261204,
        phase_seed=100001,
        sign_seed=200001,
    )
    triads = select_band_triads(N=N, k_min=cfg.k_min, k_max=cfg.k_max, n_triads=cfg.n_triads, seed=cfg.triad_seed)
    u_gauss = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=7.0, seed=303)
    res_null = evaluate_h1_test(u_gauss, cfg, is_fourier=True, triads=triads)

    assert res_null.verdict == "NULL"
    assert abs(res_null.two_point_sign_mean_T_S) < 1e-15
    assert res_null.T_S_vs_phase.p_value_two_sided > 0.01
    assert res_null.T_S_vs_sign.p_value_two_sided > 0.01

    u_coupled, n_locked = generate_coupled_triad_field(
        u_gauss, triads, coupling_strength=0.9, lock_fraction=1.0, seed=304
    )
    assert n_locked > 20
    # Exact spectrum preservation check
    assert np.allclose(
        np.sum(np.abs(u_coupled) ** 2, axis=-1),
        np.sum(np.abs(u_gauss) ** 2, axis=-1),
        atol=1e-13,
    )
    res_det = evaluate_h1_test(u_coupled, cfg, is_fourier=True, triads=triads)
    assert res_det.verdict == "DETECTED"
    assert res_det.T_S_vs_phase.p_value_two_sided < 0.01
    assert res_det.T_S_vs_sign.p_value_two_sided < 0.01
    assert abs(res_det.T_S_vs_phase.z_score) >= 3.0
    assert res_det.T_band_vs_phase.p_value_two_sided < 0.01


def test_cli_roundtrip_npz(tmp_path: Path):
    """CLI loads a physical .npz field, runs the assay, and writes valid JSON."""
    u_hat = generate_gaussian_solenoidal_field(N=16, k_min=1.0, k_max=5.0, seed=404)
    u_phys = to_physical(u_hat).astype(np.float32)
    in_file = tmp_path / "field.npz"
    out_json = tmp_path / "result.json"
    np.savez(in_file, u=u_phys)

    rc = cli_main(
        [
            str(in_file),
            "--k-min",
            "1",
            "--k-max",
            "5",
            "--n-triads",
            "100",
            "--n-surrogates",
            "50",
            "--json-out",
            str(out_json),
        ]
    )
    assert rc == 0
    payload = json.loads(out_json.read_text(encoding="utf-8"))
    assert payload["grid_n"] == 16
    assert payload["verdict"] in ("NULL", "PARTIAL", "DETECTED")

    # Verify Tukey window helper preserves shape and vanishes on boundaries
    w_u = apply_3d_tukey_window(u_phys.astype(np.float64), alpha=0.25)
    assert w_u.shape == u_phys.shape
    assert np.allclose(w_u[0, :, :, :], 0.0, atol=1e-15)


# ---------------------------------------------------------------------------
# 5. JHTDB Fetch Script Unit Tests (Strictly Offline, Zero Network Calls)
# ---------------------------------------------------------------------------


def test_fetch_jhtdb_spec_and_dry_run(monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]):
    """Verify cutout specs, exact 192 MiB size, env-var token enforcement, and offline dry-run."""
    spec = fetch_jhtdb.build_cutout_spec(grid_n=256, timestep=500, mode="strided")
    assert spec.dataset == "isotropic1024coarse"
    assert spec.strides == (4, 4, 4)
    assert spec.x_range == (1, 1021)
    assert spec.raw_bytes == 256 * 256 * 256 * 3 * 4
    assert np.isclose(spec.raw_mib, 192.0, atol=1e-12)

    sub = fetch_jhtdb.build_cutout_spec(grid_n=256, timestep=500, mode="subcube")
    assert sub.strides == (1, 1, 1)
    assert sub.x_range == (1, 256)
    assert sub.raw_bytes == 201_326_592

    # Oversized cutout rejected to keep downloads modest
    with pytest.raises(ValueError):
        fetch_jhtdb.build_cutout_spec(grid_n=512, timestep=500, mode="strided")

    # Missing token raises clean error
    monkeypatch.delenv(fetch_jhtdb.ENV_TOKEN_VAR, raising=False)
    with pytest.raises(RuntimeError, match=fetch_jhtdb.ENV_TOKEN_VAR):
        fetch_jhtdb.require_auth_token()

    # Env token read properly and never leaked in redacted URL
    monkeypatch.setenv(fetch_jhtdb.ENV_TOKEN_VAR, "FAKE_SECRET_TOKEN_XYZ")
    assert fetch_jhtdb.require_auth_token() == "FAKE_SECRET_TOKEN_XYZ"
    assert "FAKE_SECRET_TOKEN_XYZ" not in spec.redacted_http_url()
    assert "FAKE_SECRET_TOKEN_XYZ" in spec.legacy_http_url("FAKE_SECRET_TOKEN_XYZ")

    # Dry-run succeeds offline without leaking token
    rc = fetch_jhtdb.main(["--dry-run", "--backend", "http"])
    assert rc == 0
    captured = capsys.readouterr().out
    assert "192.00 MiB" in captured
    assert "FAKE_SECRET_TOKEN_XYZ" not in captured


# ---------------------------------------------------------------------------
# 6. Amendment 1: 3D Out-of-Plane Separating Component & Channel Instrumentation
# ---------------------------------------------------------------------------


def test_m3_s_perp_and_full_transfer_match_exact_sym_tri_form():
    """Verify M3, S_perp = S(M2, M1, M3) = -4 y_I |T_par|^2, full transfer, and alternating obstruction."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=501)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=35, seed=502)

    M0_b, M1_b, M2_b = compute_triad_slices_batch(u_hat, triads, normalize=True)
    ch = extract_triad_channels(u_hat, triads)
    S_perp_b = separating_test_2x2(M2_b, M1_b, ch.M3)

    for t in range(triads.n_triads):
        k1, k2, k3 = triads.k1[t], triads.k2[t], triads.k3[t]
        u1 = u_hat[tuple(k1 % N)]
        u2 = u_hat[tuple(k2 % N)]
        u3 = u_hat[tuple(k3 % N)]
        M0_e, M1_e, M2_e, M3_e = compute_triad_slices_extended_exact(
            u1, u2, u3, k1, k2, k3, normalize=True
        )
        assert np.allclose(ch.M3[t], M3_e, atol=1e-13)
        S_perp_e = separating_test_2x2(M2_e, M1_e, M3_e)
        assert np.allclose(S_perp_b[t], S_perp_e, atol=1e-13)
        assert np.allclose(
            S_perp_e,
            [[0.0, ch.s_perp[t]], [-ch.s_perp[t], 0.0]],
            atol=1e-13,
        )
        # Verify alternating trilinear obstruction: every permutation of (M0, M1, M2) yields +-s_hat
        s_orig = separating_test_2x2(M0_e, M1_e, M2_e)[0, 1]
        assert np.isclose(separating_test_2x2(M1_e, M2_e, M0_e)[0, 1], s_orig, atol=1e-13)
        assert np.isclose(separating_test_2x2(M2_e, M0_e, M1_e)[0, 1], s_orig, atol=1e-13)
        assert np.isclose(separating_test_2x2(M2_e, M1_e, M0_e)[0, 1], -s_orig, atol=1e-13)

        # Verify full normalised triad transfer into k2 matches literal triForm(u, u, u_{+-k2}) / W
        w = (
            float(np.linalg.norm(k2))
            * float(np.linalg.norm(u1))
            * float(np.linalg.norm(u2))
            * float(np.linalg.norm(u3))
        )
        exact_full = tri_form_on_triad(u1, u3, u1, u3, u2, k1, k2, k3).real / w
        assert np.isclose(ch.transfer_full_k2[t], exact_full, atol=1e-13)
        assert np.isclose(
            ch.transfer_full_k2[t],
            2.0 * ch.t_r[t] - 2.0 * ch.y_i[t] + ch.transfer_outplane_y31[t],
            atol=1e-13,
        )


def test_s_perp_and_channels_invariances_and_2d_null():
    """Verify translation invariance, triad-negation invariance, 2D null, and sign-symmetry null."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=511)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=30, seed=512)
    ch0 = extract_triad_channels(u_hat, triads)

    # Spatial translation invariance
    u_shift = translate_field(u_hat, shift=(1.13, -0.87, 2.41))
    ch_s = extract_triad_channels(u_shift, triads)
    for field_name in ("t_r", "y_i", "transfer_outplane", "transfer_full_k2", "s_hat", "s_perp"):
        assert np.allclose(getattr(ch_s, field_name), getattr(ch0, field_name), atol=1e-13)

    # Triad negation (k1, k2, k3) -> (-k1, -k2, -k3) invariance
    neg_triads = build_triad_set(N, -triads.k1, -triads.k2, -triads.k3)
    ch_n = extract_triad_channels(u_hat, neg_triads)
    for field_name in ("t_r", "y_i", "transfer_outplane", "transfer_full_k2", "s_hat", "s_perp"):
        assert np.allclose(getattr(ch_n, field_name), getattr(ch0, field_name), atol=1e-13)

    # Purely 2D flow (k_z = 0, u_z = 0) has y_i == 0 and s_perp == 0 identically
    u_2d = np.zeros_like(u_hat)
    u_2d[:, :, 0, 0] = u_hat[:, :, 0, 0]
    u_2d[:, :, 0, 1] = u_hat[:, :, 0, 1]
    u_2d = leray_project_field(u_2d, zero_mean=True)
    triads_all = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=300, seed=513)
    planar = (triads_all.k1[:, 2] == 0) & (triads_all.k2[:, 2] == 0) & (triads_all.k3[:, 2] == 0)
    t_2d = build_triad_set(N, triads_all.k1[planar], triads_all.k2[planar], triads_all.k3[planar])
    ch_2d = extract_triad_channels(u_2d, t_2d)
    assert np.allclose(ch_2d.y_i, 0.0, atol=1e-14)
    assert np.allclose(ch_2d.s_perp, 0.0, atol=1e-14)
    assert np.allclose(ch_2d.transfer_full_k2, 2.0 * ch_2d.t_r, atol=1e-14)

    # Exact two-point sign-symmetric ensemble {+u, -u} gives exact zero mean for s_perp
    ch_neg = extract_triad_channels(-u_hat, triads)
    assert np.allclose(ch_neg.s_perp, -ch0.s_perp, atol=1e-14)


def test_fast_channel_surrogates_match_full_grid_surrogate():
    """Verify _evaluate_channel_surrogates matches full-grid phase_surrogate_field for all channels."""
    N = 16
    u_hat = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=5.0, seed=521)
    triads = select_band_triads(N=N, k_min=1.0, k_max=5.0, n_triads=45, seed=522)

    u_surr = phase_surrogate_field(u_hat, np.random.default_rng(523))
    ch_full = extract_triad_channels(u_surr, triads)

    # Extract exact per-triad phase multiplier F_t = f1 f2 f3 from u_surr / u_hat
    u1_0, u2_0, u3_0 = u_hat[triads.idx1], u_hat[triads.idx2], u_hat[triads.idx3]
    u1_s, u2_s, u3_s = u_surr[triads.idx1], u_surr[triads.idx2], u_surr[triads.idx3]
    f1 = np.einsum("ij,ij->i", np.conj(u1_0), u1_s) / np.sum(np.abs(u1_0) ** 2, axis=1)
    f2 = np.einsum("ij,ij->i", np.conj(u2_0), u2_s) / np.sum(np.abs(u2_0) ** 2, axis=1)
    f3 = np.einsum("ij,ij->i", np.conj(u3_0), u3_s) / np.sum(np.abs(u3_0) ** 2, axis=1)
    F_t = (f1 * f2 * f3)[None, :]

    ch0 = extract_triad_channels(u_hat, triads)
    fast = _evaluate_channel_surrogates(ch0.t_par_norm, ch0.y_val_norm, ch0.y31_val_norm, F_t)

    assert np.isclose(fast["t_R"][0], float(np.mean(ch_full.t_r)), atol=1e-13)
    assert np.isclose(fast["y_I"][0], float(np.mean(ch_full.y_i)), atol=1e-13)
    assert np.isclose(fast["transfer_outplane"][0], float(np.mean(ch_full.transfer_outplane)), atol=1e-13)
    assert np.isclose(fast["transfer_outplane_y31"][0], float(np.mean(ch_full.transfer_outplane_y31)), atol=1e-13)
    assert np.isclose(fast["transfer_outplane_total"][0], float(np.mean(ch_full.transfer_outplane_total)), atol=1e-13)
    assert np.isclose(fast["transfer_full_k2"][0], float(np.mean(ch_full.transfer_full_k2)), atol=1e-13)
    assert np.isclose(fast["s_hat"][0], float(np.mean(ch_full.s_hat)), atol=1e-13)
    assert np.isclose(fast["s_perp"][0], float(np.mean(ch_full.s_perp)), atol=1e-13)


def test_amendment1_s_perp_detects_pure_3d_outplane_coupling_when_ts_is_blind():
    """Lock ONLY the 3D out-of-plane channel u2_perp: original T_S stays NULL while T_S_perp DETECTS."""
    N = 24
    cfg = H1TestConfig(
        k_min=2.0,
        k_max=7.0,
        n_triads=600,
        n_surrogates=200,
        alpha=0.01,
        z_floor=3.0,
        triad_seed=20261204,
        phase_seed=100001,
        sign_seed=200001,
    )
    triads = select_band_triads(N=N, k_min=cfg.k_min, k_max=cfg.k_max, n_triads=cfg.n_triads, seed=cfg.triad_seed)
    u_gauss = generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=7.0, seed=531)

    # First verify Gaussian null gives NULL on both original and Amendment 1 verdicts
    res_null = evaluate_h1_test(u_gauss, cfg, is_fourier=True, triads=triads)
    assert res_null.verdict == "NULL"
    assert res_null.verdict_perp == "NULL"
    assert abs(res_null.two_point_sign_mean_T_S_perp) < 1e-15

    # Now lock ONLY u2_perp toward forward 3D transfer (-y_I > 0) while leaving u2_par untouched
    u_3d = u_gauss.copy()
    order = np.argsort(triads.k2_norm, kind="stable")
    seen_k2 = set()
    for idx in order:
        k2 = triads.k2[idx]
        key = (int(k2[0]), int(k2[1]), int(k2[2]))
        if key in seen_k2:
            continue
        seen_k2.add(key)
        k1, k3 = triads.k1[idx], triads.k3[idx]
        i1 = (int(k1[0]) % N, int(k1[1]) % N, int(k1[2]) % N)
        i2 = (int(k2[0]) % N, int(k2[1]) % N, int(k2[2]) % N)
        i3 = (int(k3[0]) % N, int(k3[1]) % N, int(k3[2]) % N)
        im2 = ((-int(k2[0])) % N, (-int(k2[1])) % N, (-int(k2[2])) % N)
        e1_par, e2_par, e3_par, n_hat = triad_solenoidal_frame(k1, k2, k3)
        u1p = complex(np.dot(u_3d[i1], e1_par))
        u2p = complex(np.dot(u_3d[i2], e2_par))
        u2o = complex(np.dot(u_3d[i2], n_hat))
        u3o = complex(np.dot(u_3d[i3], n_hat))
        if abs(u1p) < 1e-14 or abs(u2o) < 1e-14 or abs(u3o) < 1e-14:
            continue
        target_phi2o = -np.angle(u1p * u3o) + 0.5 * np.pi
        new_u2o = abs(u2o) * np.exp(1j * target_phi2o)
        new_u2 = u2p * e2_par + new_u2o * n_hat
        u_3d[i2] = new_u2
        u_3d[im2] = np.conj(new_u2)

    res_3d = evaluate_h1_test(u_3d, cfg, is_fourier=True, triads=triads)
    # Original primary T_S = mean(4 t_R |Y|^2) is blind to pure out-of-plane phase locking
    assert res_3d.verdict != "DETECTED"
    assert res_3d.T_S_vs_phase.p_value_two_sided > 0.05
    assert res_3d.T_S_vs_sign.p_value_two_sided > 0.05
    assert abs(res_3d.T_S_vs_phase.z_score) < 3.0
    assert abs(res_3d.T_S_vs_sign.z_score) < 3.0
    # Amendment 1 co-primary T_S_perp detects it cleanly against both surrogate nulls
    assert res_3d.verdict_perp == "DETECTED"
    assert res_3d.T_S_perp_vs_phase.p_value_two_sided < 0.01
    assert res_3d.T_S_perp_vs_sign.p_value_two_sided < 0.01
    assert res_3d.T_S_perp_vs_phase.z_score >= 3.0
    assert res_3d.T_S_perp_vs_sign.z_score >= 3.0
    assert res_3d.channels["transfer_outplane"].vs_phase.z_score >= 3.0

    # Also verify multi-snapshot ensemble assay on independent Gaussian vs 3D-coupled snapshots
    gauss_snaps = [generate_gaussian_solenoidal_field(N=N, k_min=1.0, k_max=7.0, seed=600 + i) for i in range(3)]
    ens_null = evaluate_h1_ensemble(gauss_snaps, cfg, is_fourier=True, triads=triads)
    assert ens_null.verdict_T_S == "NULL"
    assert ens_null.verdict_perp == "NULL"
    assert ens_null.n_snapshots == 3

    ens_3d = evaluate_h1_ensemble([u_3d, u_3d], cfg, is_fourier=True, triads=triads)
    assert ens_3d.verdict_T_S == "NULL"
    assert ens_3d.verdict_perp == "DETECTED"
    payload = json.dumps(ens_3d.to_dict())
    assert '"verdict_perp": "DETECTED"' in payload
