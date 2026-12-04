# Preregistration: superfluid (damped Gross–Pitaevskii) control for H1

Frozen 4 Dec 2026, before any GPE run and before the JHTDB `isotropic1024coarse` H1 result was read.

## Question

The Lean library shows the exact matrix model of an ideal fluid is formally a quantum system, with viscosity
acting as decoherence (`Correspondence.lean`). Superfluid helium is a fluid whose backend is quantum and whose
dissipation can be dialled (temperature sets the normal-fluid fraction). We use the damped Gross–Pitaevskii
equation (GPE) as the model, with the damping γ as the decoherence dial, and ask whether the H1 statistics
behave as "dissipation = decoherence" predicts.

## Model

3D damped GPE in a periodic box, `i ∂ψ/∂t = (1 − iγ)[−½∇²ψ + g|ψ|²ψ − μψ]`, decaying from the Taylor–Green
vortex initial state (Nore, Abid & Brachet, Phys. Rev. Lett. 78, 3896, 1997), N³ with N = 128 (256 if compute
allows; the choice is made before any analysis and recorded). Healing length ξ resolved by ≥ 2 grid points.
γ ∈ {0, 0.005, 0.01, 0.02, 0.05} (fixed now). Snapshot: time of peak incompressible enstrophy for each γ (a rule
fixed now, not chosen by looking at statistics). The analysed field is the incompressible (Helmholtz-projected)
part of the density-weighted velocity √ρ v (Nore et al. decomposition), passed to `h1_dns.cli` unchanged.
Intervortex wavenumber k_ℓ = 2π/ℓ, ℓ = L_vortex^{-1/2} (vortex line density measured from the field, by the
rule in the code, before statistics are computed).

## Statistics and decision rule

Exactly as H1 and its Amendment 1: T_S, T_band, T_{S,⊥}; B = 500 phase and 500 sign surrogates (seeds 100001,
200001), triad seed 20261204, N_T = 2000, two-sided α = 0.01, |z| ≥ 3.0, DETECTED / PARTIAL / NULL as in §4.3
and A1.3. Run in each of the logarithmic shells k ∈ [k_a, 2k_a] with k_a = 2, 4, 8, 16, 32 (as N allows).

## Predictions (each with its refutation)

- **P1 (large scales match classical).** At γ = 0, in shells with 2k_a < k_ℓ, T_{S,⊥} is DETECTED.
  Refuted if T_{S,⊥} is NULL in every shell below k_ℓ at γ = 0.
- **P2 (the dial).** Define the cutoff k_c(γ) as the largest shell centre at which T_{S,⊥} is DETECTED. Then
  k_c is non-increasing in γ. If decoherence acts at rate γk² (the GPE damping) against an eddy rate
  ∝ k^{2/3}, k_c ∝ γ^{−3/4}; the fitted exponent over γ > 0 is predicted in [−1.1, −0.4].
  Refuted if k_c increases with γ, is independent of γ across the full range, or the exponent falls outside
  that interval.
- **P3 (the quantum grain).** At γ = 0, k_c is set by the intervortex scale: k_c within a factor 2 of k_ℓ.
  Refuted if k_c ≥ 4 k_ℓ or ≤ k_ℓ/4.

A result consistent with P1 and inconsistent with P2 would say the separating structure is present but is not
governed by dissipation as decoherence; that reading would be weakened, and we will say so.

## Scope

GPE is a model of a superfluid, not helium itself (no normal fluid; γ is phenomenological). A success here
supports the dissipation-as-decoherence reading in a fluid with a quantum backend; it does not show that
classical turbulence uses entanglement. Public helium measurements (particle tracking) are harvested
separately and analysed only by rules written before they are opened.
