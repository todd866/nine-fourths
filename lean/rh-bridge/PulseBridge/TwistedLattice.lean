import PulseBridge.Pulse
import New.Reduction.Lattices.TwistedLattice

/-! Gram records and the cap and floor for the least uniform log-covolume bound. -/

noncomputable section

namespace PulseBridge

open New Matrix Module
open scoped BigOperators

section Covolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T]
  [Fintype S] [DecidableEq S] {L : TwistedLattice V T}

/-- Lift each member of a tuple by `L.lift ξ`, then take its Gram determinant.
The evolution is the identity. -/
def gramPulse (L : TwistedLattice V T) (ξ : T) (hξ : Function.Injective (L.lift ξ)) :
    Pulse (S → V) (S → L.Space ξ) ℂ where
  lift y := L.lift ξ ∘ y
  lift_injective := by
    intro y z h
    exact funext fun i => hξ (congrFun h i)
  evolve := id
  collapse v := (gram ℂ v).det

/-- The pulse record is the determinant used in the upstream height calculation. -/
theorem gramPulse_record (ξ : T) (hξ : Function.Injective (L.lift ξ)) (y : S → V) :
    (gramPulse L ξ hξ).record y = (gram ℂ (L.lift ξ ∘ y)).det :=
  rfl

/-- Read out the same-conjugate Gram determinants of a tuple of untwisted lifts.
An automorphism acts on the coordinates before the rational metric pairs them. -/
def conjugateGram (L : TwistedLattice V T) (v : S → L.Space 1) (σ : ℂ ≃+* ℂ) : ℂ :=
  (formGram (L.gramMatrix.map (↑)) (fun i => σ ∘ L.coord (v i))).det

/-- The untwisted lift with a Gram determinant readout at every conjugate. -/
def conjugateGramPulse (L : TwistedLattice V T) (h₁ : Function.Injective (L.lift 1)) :
    Pulse (S → V) (S → L.Space 1) ((ℂ ≃+* ℂ) → ℂ) :=
  let p : Pulse (S → V) (S → L.Space 1) ℂ := gramPulse L 1 h₁
  ⟨p.lift, p.lift_injective, p.evolve, conjugateGram L⟩

/-- The identity component of the conjugate readout is the untwisted pulse record. -/
theorem conjugateGram_refl (h₁ : Function.Injective (L.lift 1)) (y : S → V) :
    conjugateGram L (L.lift 1 ∘ y) (RingEquiv.refl ℂ) = (gramPulse L 1 h₁).record y := by
  rw [gramPulse_record]
  apply congrArg Matrix.det
  ext i j
  exact (L.inner_eq (L.lift 1 (y i)) (L.lift 1 (y j))).symm

/-- The log of the supremum of the conjugate Gram determinant magnitudes.
It describes the least uniform cap when the record is bounded and nonzero at the identity. -/
def logCovolume (L : TwistedLattice V T) (y : S → V) : ℝ :=
  Real.log (⨆ σ : ℂ ≃+* ℂ, ‖conjugateGram L (L.lift 1 ∘ y) σ‖)

theorem logCovolume_eq_record (h₁ : Function.Injective (L.lift 1)) (y : S → V) :
    logCovolume L y = Real.log (⨆ σ : ℂ ≃+* ℂ, ‖(conjugateGramPulse L h₁).record y σ‖) :=
  rfl

/-- A bounded covolume with an independent lifted tuple has an exact uniform cap. -/
theorem covolumeLe_iff_logCovolume_le {y : S → V} {b c : ℝ}
    (h₁ : Function.Injective (L.lift 1)) (hy : LinearIndependent ℂ y)
    (hb : L.CovolumeLe y b) :
    L.CovolumeLe y c ↔ logCovolume L y ≤ c := by
  let size (σ : ℂ ≃+* ℂ) := ‖conjugateGram L (L.lift 1 ∘ y) σ‖
  have hbounded : BddAbove (Set.range size) := ⟨Real.exp b, by
    rintro _ ⟨σ, rfl⟩
    exact hb σ⟩
  have hrecord : (gramPulse L 1 h₁).record y ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.mpr (hy.map_injOn _ h₁.injOn)
  have hpos : 0 < ⨆ σ, size σ := by
    have hid : 0 < size (RingEquiv.refl ℂ) := by
      change 0 < ‖conjugateGram L (L.lift 1 ∘ y) (RingEquiv.refl ℂ)‖
      rw [conjugateGram_refl h₁ y]
      exact norm_pos_iff.mpr hrecord
    exact hid.trans_le (le_ciSup hbounded _)
  let _ : Nonempty (ℂ ≃+* ℂ) := ⟨RingEquiv.refl ℂ⟩
  change (∀ σ, size σ ≤ Real.exp c) ↔ Real.log (⨆ σ, size σ) ≤ c
  rw [Real.log_le_iff_le_exp hpos]
  exact ⟨ciSup_le, fun h σ => (le_ciSup hbounded σ).trans h⟩

/-- Hadamard bounds the covolume predicate and the associated log-size of the record. -/
theorem rh_cap_is_hadamard {n : ℕ} {y : Fin n → V} {h : ℝ}
    (h₁ : Function.Injective (L.lift 1)) (hy : LinearIndependent ℂ y)
    (hshort : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (y i) σ ≤ Real.exp h) :
    L.CovolumeLe y (n * h) ∧ logCovolume L y ≤ n * h := by
  have hcap := TwistedLattice.covolumeLe_of_normSqAt_le (L := L) hshort
  exact ⟨hcap, (covolumeLe_iff_logCovolume_le h₁ hy hcap).mp hcap⟩

end Covolume

/-- The rational product formula used for the norm of the height multiplier.
The real-place entry cancels the finite-place entries once the prime cutoff contains
all primes dividing the numerator or denominator. -/
theorem productFormula_zero_sum {q : ℚ} {M : ℕ}
    (h_num_lt : q.num.natAbs < M) (h_den_lt : q.den < M) :
    Real.log q + ∑ p ∈ Finset.range M with p.Prime, Real.log (padicNorm p q) = 0 :=
  New.log_product_formula h_num_lt h_den_lt

/-- The product-formula inequality supplies the floor at the exact log-covolume.
The completed tuple is used for the arithmetic calculation, and the size in the squeeze
is the covolume of the original tuple. The finite-place terms are height and index budgets. -/
theorem rh_floor_is_grain {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] [One T] {L : TwistedLattice V T}
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ Real.exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    GrainSqueeze (logCovolume L y) (-(2 * δ + n' * (b_short + b_denom) + b_volume)) c := by
  have hy : LinearIndependent ℂ y := h_indep.comp Sum.inl Sum.inl_injective
  have hcap := (covolumeLe_iff_logCovolume_le (h_inj 1) hy hc).mp hc
  have h_tight : L.CovolumeLe y (logCovolume L y) :=
    (covolumeLe_iff_logCovolume_le (h_inj 1) hy hc).mpr le_rfl
  have h_floor := TwistedLattice.covolume_add_index_nonneg (L := L) h_inj h_indep h_card hθ
    h_tight hδ hγ_ne hz_int hz_short hγ hZ
  exact ⟨by linarith [h_floor], hcap⟩

end PulseBridge
