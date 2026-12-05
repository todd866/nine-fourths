import PulseBridge.TwistedLattice

noncomputable section

namespace PulseBridge

open New Module

/-- The comparison step of `New.star_inequality`, with the inputs from A, B and C.
Take `d` to be the target dimension, `main` the main amount, `remainder` the
number of lifts times the total remainder, and `loss` the size allowance.
The proof of `integral_forms_long` constructs the completion and twists and bounds
their costs. Tuple selection, construction of those inputs and the index bound, and
the final dimension and scale estimates belong to the upstream argument. -/
theorem rh_star_is_squeeze {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] [One T] {L : TwistedLattice V T}
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {main remainder loss b δ b_short b_denom : ℝ}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z))
    (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (hy_short : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ),
      L.normSqAt (y i) σ ≤ Real.exp (main - remainder + loss))
    (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ Real.exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe (finrank ℂ V * (b + loss - main))
      fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι))
    (h_completion : n' * (b_short + b_denom) ≤ finrank ℂ V * b)
    (h_b_le_loss : (finrank ℂ V : ℝ) * b ≤ finrank ℂ V * loss) :
    GrainSqueeze
      (logCovolume L y + 2 * δ)
      (finrank ℂ V * (main - 3 * loss))
      (n * (main - remainder + loss) + 2 * δ) := by
  have hy : LinearIndependent ℂ y := h_indep.comp Sum.inl Sum.inl_injective
  obtain ⟨hcov, hcap⟩ := rh_cap_is_hadamard (h_inj 1) hy hy_short
  have hfloor :=
    (rh_floor_is_grain h_inj h_indep h_card hθ hcov hδ hγ_ne hz_int hz_short hγ hZ).floor_le
  exact ⟨by linarith only [hfloor, h_completion, h_b_le_loss], add_le_add_left hcap (2 * δ)⟩

end PulseBridge
