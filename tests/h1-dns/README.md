# H1 Empirical Separating-Test & Triad Phase Pipeline (`h1-dns`)

Analysis pipeline for empirically testing Hypothesis **H1** on 3D periodic turbulence data using the Lean-formalised $2 \times 2$ separating commutator
$$S(M_0, M_1, M_2) = M_1 \operatorname{adj}(M_0) M_2 - M_2 \operatorname{adj}(M_0) M_1$$
and spectrum-preserving null ensembles (continuous Hermitian phase randomisation and sign-symmetric surrogates).

## Files

- [PREREGISTRATION.md](PREREGISTRATION.md) — Frozen statistical protocol, band choice ($k \in [4, 24]$), triad count ($N_T = 2{,}000$), surrogate count ($B = 500$), significance level ($\alpha = 0.01$, $|z| \ge 3.0$), and explicit commitment that a null result weakens H1.
- [VALIDATION_RESULTS.md](VALIDATION_RESULTS.md) — Honest report of synthetic validations (a) random-phase Gaussian, (b) imposed triad phase coupling, and (c) self-written $N = 48$ forced 3D pseudo-spectral Navier–Stokes DNS.
- [h1_dns/triads.py](h1_dns/triads.py) — Fourier transforms (`Unification.Triads` convention), half-space predicates (`PhaseCascade.isPosWave`/`posRep`/`waveSign`), Leray projection, `Triads.symTriForm`, exact Lean witness (`Triads.nsSlicesR`), batched $2 \times 2$ response slices, `Whole.separatingTest`, `PhaseCascade.bicoherenceSq`, and `PhaseCascade.scaleFlux`.
- [h1_dns/surrogates.py](h1_dns/surrogates.py) — `PhaseCascade.phaseSurrogate`, `PhaseCascade.rademacherSurrogate`, `PhaseCascade.twoPointSymmetricEnsemble`, spectrum-matched Gaussian ensemble, `Triads.translate`, and exact `O(N_T)` triad surrogate sampler.
- [h1_dns/stats.py](h1_dns/stats.py) — Pre-registered statistical test (`evaluate_h1_test`).
- [h1_dns/synthetic.py](h1_dns/synthetic.py) — Synthetic Gaussian generator, spectrum-preserving triad phase coupler, and dealiased 3D pseudo-spectral forced incompressible Navier–Stokes solver (RK4 + exact viscous integrating factor).
- [h1_dns/cli.py](h1_dns/cli.py) — CLI to run the pre-registered test on any `.npz`, `.npy`, or `.h5` 3D velocity field.
- [fetch_jhtdb.py](fetch_jhtdb.py) — Offline-tested cutout downloader for JHTDB `isotropic1024coarse` (`256^3`, single timestep, `192.00 MiB` raw payload; reads `JHTDB_AUTH_TOKEN` from environment).
- [run_validation.py](run_validation.py) — Runs synthetic validations (a), (b), and (c).
- [tests/test_h1_dns.py](tests/test_h1_dns.py) — `pytest` unit test suite (numpy/scipy only).

## Running Tests & Synthetic Validation

```bash
cd turbulence-ninefourths/h1-dns
pytest -v tests/test_h1_dns.py
python3 run_validation.py
```

## Exact Commands for the Real JHTDB Run (Unmetered Machine Only)

1. Export your personal JHTDB authorization token (never hard-code or commit it):
   ```bash
   export JHTDB_AUTH_TOKEN="<your-jhtdb-token>"
   ```
2. Preview the cutout specification and download size (`192.00 MiB` raw = $256^3 \times 3 \times 4\text{ B}$ float32) offline first:
   ```bash
   cd turbulence-ninefourths/h1-dns
   python3 fetch_jhtdb.py --dry-run
   ```
3. Fetch the strided periodic $256^3$ cutout at timestep `500` (requires `givernylocal`, or pass `--backend http --out data/jhtdb_iso1024_t500_256_strided.h5` for the legacy HTTP HDF5 endpoint):
   ```bash
   python3 fetch_jhtdb.py \
     --mode strided \
     --grid-n 256 \
     --timestep 500 \
     --backend giverny \
     --out data/jhtdb_iso1024_t500_256_strided.npz
   ```
4. Run the exact pre-registered H1 separating-test assay (`k in [4, 24]`, `N_T = 2000`, `B = 500`, `alpha = 0.01`, `|z| >= 3.0`):
   ```bash
   python3 -m h1_dns.cli data/jhtdb_iso1024_t500_256_strided.npz \
     --k-min 4 --k-max 24 \
     --n-triads 2000 \
     --n-surrogates 500 \
     --alpha 0.01 \
     --z-floor 3.0 \
     --triad-seed 20261204 \
     --phase-seed 100001 \
     --sign-seed 200001 \
     --json-out results/jhtdb_iso1024_t500_h1_result.json
   ```
   *(If using `--mode subcube` instead of `--mode strided`, add `--tukey-alpha 0.15` to taper the non-periodic sub-cube boundaries.)*
