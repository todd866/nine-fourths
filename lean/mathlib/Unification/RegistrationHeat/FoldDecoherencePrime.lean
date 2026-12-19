import Unification.CondensationAxis
import Unification.RegistrationHeat.FoldDecoherence

/-!
# The folds as decoherence: the prime system's parts, and the finite case

Continues `FoldDecoherence`. What can be said exactly about the join between the decoherence
folds and the prime system's folds (`CondensationAxis`), and the standard fact behind the folds'
fourth statement, in its smallest case.

**§7. Parts in the prime system.** (THEOREMS)
* `prime_parts_iff`: the whole splits into prime oscillators, and a normalised Gibbs state exists,
  each exactly when `β > 1` (`CondensationAxis.splits_iff`, `gibbs_exists_iff`).
* `cold_modes_independent`: under that state the exponents of distinct primes are independent
  (`gibbs_independent` for `p^a`, `q^b`).
* `finite_cut_surrogate`: the finite-rung surrogate of the hot side. For every `β > 0` each mode
  of a finite cut of primes has a convergent partition function, so every finite cut splits; the
  cuts' partition functions `∏_{p ∈ s} Z_p(β)` are bounded (by `ζ(β)`) exactly when `β > 1`. No
  finite cut sees `β = 1`; only the sequence of cuts does.

**§8. A finite system does not keep a broken symmetry: two levels.** (THEOREMS; formalisation of a
KNOWN RESULT in its smallest case.) `tunnel θ = cos θ · 1 + i sin θ · σₓ` (`tunnel_eq`; this is the
closed form of `exp(i θ σₓ)`, which is not used) is unitary (`tunnel_unitary`) and
composes by adding angles (`tunnel_add`). A state on one side goes to `(cos θ, i sin θ)`
(`tunnel_left`): on the other side at `θ = π/2` (`tunnel_half_pi`), back at `θ = π`
(`tunnel_pi`). `stationary_symmetric`: every eigenvector of the generator `σₓ` has equal weight on
the two sides. `θ` labels the reversible change; it is not a time.

**What is a theorem and what is not.**
* Theorem: in both places, a distinction that holds for ever needs infinitely many degrees of
  freedom. Decoherence: in a finite whole nothing is lost for ever (`finite_recoheres`), and a
  holder of every part undoes the branching (`canUndo_iff`, `uncopy_branch`); durability needs a
  part carried into an unbounded whole (`lost_cannot_undo`). Primes: no finite cut distinguishes
  the two sides of `β = 1` (`finite_cut_surrogate`).
* Theorem: at `β > 1` the prime modes are independent parts in law (`cold_modes_independent`);
  at `β ≤ 1` there is no normalised state on the levels at all (`prime_parts_iff`).
* NOT SHOWN: that the prime modes at `β > 1` are tensor factors that start in definite states and
  so can hold a copy as the parts of `FoldDecoherence` do. They are thermal (Gibbs) in law; a
  copy into a thermal part holds less than `H` (hazy environments, Zwolak, Quan and Zurek 2009).
  The quantum statement needs the Bost–Connes KMS states as states of the prime modes (Bost and
  Connes, Selecta Math. 1, 1995).
* NOT SHOWN: the many-part statement that the tunnelling between two broken-symmetry states falls
  to zero as the number of parts grows, so that only infinitely many parts keep it (standard:
  Anderson's tower of states; Landsman, "Spontaneous symmetry breaking in quantum systems", 2013).
* NOT SHOWN: that the cosmological first and second folds and the decoherence folds are one
  process by a theorem. The ontology states it (premise 23); here the two share the theorems
  above, and no theorem maps one onto the other.
-/

namespace Unification.RegistrationCore.FoldDecoherence

open Unification.Primes Unification.CondensationAxis Filter Matrix
open scoped Topology

noncomputable section

/-! ## 7. The prime system's folds: when there are independent parts -/

/-- **THEOREM** (the prime modes are parts exactly on the cold side). For every real `β`, the
following are equivalent: the whole splits into prime oscillators (every mode summable, the
product over primes convergent); a normalised Gibbs state on the levels exists; `β > 1`. -/
theorem prime_parts_iff (β : ℝ) :
    (((∀ p, Summable (occupation β p)) ∧ Multipliable (modePartition β)) ↔ 1 < β) ∧
      ((∃ P, IsGibbs β P) ↔ 1 < β) :=
  ⟨splits_iff β, gibbs_exists_iff β⟩

/-- **THEOREM** (independent parts). Under the cold-side Gibbs state, the exponents of two distinct
primes are independent: "`p^a` divides the level and `q^b` divides it" has the product weight. -/
theorem cold_modes_independent {β : ℝ} {P : ℕ+ → ℝ} (hP : IsGibbs β P) (hβ : 1 < β)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ) :
    ∑' n : ℕ+, (if p ^ a ∣ (n : ℕ) ∧ q ^ b ∣ (n : ℕ) then P n else 0) =
      (∑' n : ℕ+, if p ^ a ∣ (n : ℕ) then P n else 0) *
        ∑' n : ℕ+, if q ^ b ∣ (n : ℕ) then P n else 0 := by
  have h := gibbs_independent hP hβ ⟨p ^ a, pow_pos hp.pos a⟩ ⟨q ^ b, pow_pos hq.pos b⟩
    (Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq))
  convert h using 2
  all_goals rfl

private theorem prod_mono_one_le {f : Nat.Primes → ℝ} (hf : ∀ p, 1 ≤ f p) :
    Monotone fun s : Finset Nat.Primes => ∏ p ∈ s, f p := by
  classical
  intro s t h
  dsimp only
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ p ∈ t \ s, f p := by
    simpa using Finset.prod_le_prod₀ (s := t \ s) (fun _ _ => zero_le_one) fun p _ => hf p
  have h0 : 0 ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p _ => by linarith [hf p]
  nlinarith

/-- **THEOREM** (the finite-rung surrogate of the hot side). For `β > 0` every finite cut of
primes splits: each of its modes has a convergent partition function, so the cut's partition
function is the finite product `∏_{p ∈ s} Z_p(β)`. The two sides of `β = 1` differ only in how
these grow with the cut: bounded (by `ζ(β)`) for every cut exactly when `β > 1`; for `0 < β ≤ 1`
unbounded. No finite cut sees the transition; only the sequence of cuts does. -/
theorem finite_cut_surrogate {β : ℝ} (hβ : 0 < β) :
    (∀ p, Summable (occupation β p)) ∧
      ((∃ C, ∀ s : Finset Nat.Primes, ∏ p ∈ s, modePartition β p ≤ C) ↔ 1 < β) := by
  refine ⟨fun p => (mode_summable_iff β p).2 hβ, ⟨fun ⟨C, hC⟩ => ?_, fun h => ?_⟩⟩
  · by_contra h1
    exact partial_products_unbounded hβ (not_lt.1 h1) ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩
  · refine ⟨gasPartition β, fun s => ?_⟩
    exact (prod_mono_one_le fun p => (modePartition_gt_one hβ p).le).ge_of_tendsto
      (gasPartition_hasProd h) s

/-! ## 8. A finite system does not keep a broken symmetry: the two-level case -/

/-- Tunnelling between two states `L = 0`, `R = 1` through the angle `θ`: the matrix
`cos θ · 1 + i sin θ · σₓ` (`tunnel_eq`), the closed form of `exp(i θ σₓ)`; the exponential itself is
not used. A reversible step: `θ` is a label, not a time. -/
def tunnel (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), Complex.I * Real.sin θ; Complex.I * Real.sin θ, (Real.cos θ : ℂ)]

/-- The exchange of the two states, `σₓ`. -/
def flipX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem tunnel_eq (θ : ℝ) :
    tunnel θ = (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * Real.sin θ) • flipX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tunnel, flipX]

/-- **THEOREM**. The tunnelling step is unitary. -/
theorem tunnel_unitary (θ : ℝ) : (tunnel θ)ᴴ * tunnel θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tunnel, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **THEOREM**. Tunnelling composes by adding angles. -/
theorem tunnel_add (θ φ : ℝ) : tunnel θ * tunnel φ = tunnel (θ + φ) := by
  simp only [tunnel, Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] <;> ring

/-- **THEOREM** (the state on one side flips to the other and back). Starting on `L`, after the
angle `θ` the amplitudes are `(cos θ, i sin θ)`: at `θ = π/2` the state is on `R` (up to a phase),
at `θ = π` it is back on `L` (up to a phase). -/
theorem tunnel_left (θ : ℝ) :
    (tunnel θ).mulVec ![1, 0] = ![(Real.cos θ : ℂ), Complex.I * Real.sin θ] := by
  ext i; fin_cases i <;> simp [tunnel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem tunnel_half_pi : (tunnel (Real.pi / 2)).mulVec ![1, 0] = ![0, Complex.I] := by
  rw [tunnel_left]; simp

theorem tunnel_pi : (tunnel Real.pi).mulVec ![1, 0] = ![-1, 0] := by
  rw [tunnel_left]; simp

/-- **THEOREM** (no stationary state breaks the symmetry). Every eigenvector of the tunnelling
generator `σₓ` has equal weight on the two sides: `‖v L‖ = ‖v R‖`. -/
theorem stationary_symmetric {v : Fin 2 → ℂ} {μ : ℂ} (hv : v ≠ 0) (h : flipX.mulVec v = μ • v) :
    ‖v 0‖ = ‖v 1‖ := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [flipX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  -- `v 1 = μ v 0` and `v 0 = μ v 1`
  have hμ : μ * μ = 1 ∨ v = 0 := by
    by_cases h00 : v 0 = 0
    · right; ext i; fin_cases i
      · exact h00
      · simpa [h00] using h0
    · left
      have : v 0 = μ * μ * v 0 := by rw [mul_assoc, ← h0, ← h1]
      have := mul_right_cancel₀ h00 (this.symm.trans (one_mul _).symm)
      exact this
  rcases hμ with hμ | hμ
  · have hn : ‖μ‖ = 1 := by
      have := congrArg norm hμ
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg μ]
    rw [h0, norm_mul, hn, one_mul]
  · exact absurd hμ hv

end

end Unification.RegistrationCore.FoldDecoherence

#print axioms Unification.RegistrationCore.FoldDecoherence.prime_parts_iff
#print axioms Unification.RegistrationCore.FoldDecoherence.cold_modes_independent
#print axioms Unification.RegistrationCore.FoldDecoherence.finite_cut_surrogate
#print axioms Unification.RegistrationCore.FoldDecoherence.tunnel_eq
#print axioms Unification.RegistrationCore.FoldDecoherence.tunnel_unitary
#print axioms Unification.RegistrationCore.FoldDecoherence.tunnel_add
#print axioms Unification.RegistrationCore.FoldDecoherence.tunnel_left
#print axioms Unification.RegistrationCore.FoldDecoherence.tunnel_half_pi
#print axioms Unification.RegistrationCore.FoldDecoherence.tunnel_pi
#print axioms Unification.RegistrationCore.FoldDecoherence.stationary_symmetric
