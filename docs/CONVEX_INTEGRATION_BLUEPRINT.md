# Convex integration in Lean: blueprint

Goal: formalise the mechanism by which 3D Euler admits continuous or Hölder weak solutions that do not conserve energy. This is the dissipative half of Onsager's threshold. The energy-conserving half is `Unification/OnsagerFlux.lean`.

Bridges:
- De Lellis, C. and Székelyhidi, L. Jr. (2013), "Dissipative continuous Euler flows", Invent. Math. 193, 377–407, doi 10.1007/s00222-012-0429-9. This is the scheme followed here.
- Isett, P., arXiv:1608.08301 (the full threshold 1/3).
- Buckmaster, De Lellis, Székelyhidi and Vicol, arXiv:1701.08678.
- Bruè and De Lellis, arXiv:2207.06301 (forced Navier–Stokes).

Dimension belongs to the record domain. The torus T³ is a record domain of dimension 3. Where a lemma holds for any d, state it for d.

Modules live under `lean/mathlib/Unification/ConvexIntegration/`. Each is a separate worker job. Interfaces are given below; a worker may sharpen a statement, but must report any change of meaning.

Wave 1 (independent):
- **CI1 `Beltrami.lean`.** Finite Fourier sums on T³ over a `Finset` of nonzero integer vectors k with |k| = λ. For each k, pick complex vectors B_k with k·B_k = 0, i k×B_k = λ B_k, and B_{−k} = conj B_k. Then W(x) = Σ a_k B_k e^{ik·x}, with a_{−k} = conj a_k, is real, divergence-free and Beltrami (curl W = λW). It is a stationary Euler solution: div(W⊗W) = ∇(|W|²/2). Derivatives act on finite sums formally (multiplication by ik), which is enough.
- **CI2 `BeltramiAverage.lean`.** The spatial average satisfies ⟨W⊗W⟩ = Σ_k (|a_k|²/2)(Id − k⊗k/|k|²) when the frequency set has no resonant pairs other than k, −k (the De Lellis–Székelyhidi Lemma 3.2 setting).
- **CI3 `GeometricLemma.lean`.** There are finitely many integer directions k_1,…,k_m and continuous (ideally smooth) functions γ_j ≥ 0 on a neighbourhood N of Id in the symmetric 3×3 matrices, with R = Σ_j γ_j(R)² (Id − k_j⊗k_j/|k_j|²) for all R ∈ N (De Lellis–Székelyhidi Lemma 3.3). Route: the six matrices Id − k⊗k/|k|² for a suitable set of six k span Sym(3), and Id has strictly positive coefficients; the coefficients depend linearly on R, so positivity persists on a neighbourhood. Finite-dimensional linear algebra.
- **CI4 `Mollify.lean`.** On ℝ^d with a standard mollifier φ_ℓ:
  - ‖f − f*φ_ℓ‖_∞ ≤ C ℓ^α [f]_α;
  - the commutator estimate ‖(fg)*φ_ℓ − (f*φ_ℓ)(g*φ_ℓ)‖_∞ ≤ C ℓ^{2α} [f]_α [g]_α (Constantin–E–Titi 1994).
  Use Mathlib's `convolution` and `HolderWith`. Periodic versions are optional.
- **CI5 `InverseDivergence.lean`.** On trigonometric polynomials on T^d, define a Fourier-multiplier operator ℛ that takes mean-zero vector fields to symmetric traceless matrix fields, with div ℛ f = f. For f supported at frequencies |ξ| ≥ λ, prove ‖ℛ f‖ ≤ C ‖f‖/λ in an ℓ¹-of-coefficients norm (finite sums). This is the stationary-phase gain.
- **CI6 `EulerReynolds.lean`.** Define the Euler–Reynolds system ∂_t v + div(v⊗v) + ∇p = div R̊ (weak form, with test functions) for fields on T^d × [0,T]. Prove the passage to the limit: if (v_q, p_q, R̊_q) solve it, v_q → v uniformly, p_q → p in L¹, and R̊_q → 0 uniformly, then (v, p) is a weak Euler solution.

Wave 2 (after wave 1 merges):
- **CI7 `OneStep.lean`.** With frozen (constant) coefficients, the perturbation w = Σ_j γ_j(R) B_{k_j} e^{iλ k_j·x} (using CI1–CI3) makes the average of w⊗w cancel R. The residual oscillation is div of an ℛ-term of size O(1/λ) (CI5). This is the demonstrator of one convex-integration step.
- **CI8 `Iteration.lean`.** The inductive proposition of De Lellis–Székelyhidi (2013), stated with its estimates as hypotheses. The scheme converges to a continuous weak solution whose energy follows a prescribed profile e(t). A non-constant e gives non-conservation. Heavy analytic estimates may enter as named inputs here, provided each is stated precisely with its source.

Rules for every module:
- no `sorry`, `admit`, `axiom` or `native_decide`;
- `#print axioms` coverage;
- no hollow theorems;
- named inputs only where the blueprint allows, each stated precisely with its source.
