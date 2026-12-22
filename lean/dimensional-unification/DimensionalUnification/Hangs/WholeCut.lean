import DimensionalUnification.Hangs.Cut
import DimensionalUnification.Hangs.WholeRecord

/-!
# The wave that a view cuts is the state of all the prime modes

`Cut` starts from a wave with a seen side and an unseen side. `Whole` has a mode for every prime. Here they are one object. There is
one state `ψ`, an amplitude over the phases of all the prime modes. A view reads some of the modes, each to one of `N` steps of a
turn. Everything else about `ψ` is the unseen side: every other mode, and where in its step each seen mode is (`branch`).

* `view_apply`: what is seen is the interference between the steps. `view_diag`: its diagonal is the Born weights of `WholeRecord`.
  So the view and the record are readings of one state, and the record is the view without its interference.
* `unseen_turn`: turn the unseen modes in any way, and the view does not change.
* `undisturbed_view`, `view_holds_nothing`: undisturbed, the view has **no** entropy, though a record of the same modes at the same
  steps holds `d log N` (`WholeRecord.undisturbed`). So that entropy is not there to be found. It belongs to the writing.

**Not shown.** Which state is the vacuum of a horizon, and that its view there is thermal. The undisturbed state is not: its view
has no entropy. The boost is not found among the prime modes either, and nothing here is about area.
-/

namespace DimensionalUnification.WholeCut

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {d N : ℕ} [NeZero N]

/-- Each seen mode turned by a number of steps, and no other mode. -/
def shift (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (c : Fin d → ZMod N) : State := extend p (fun X => turn (c X)) 0

theorem read_shift {p : Fin d → Nat.Primes} (hp : Injective p) (c : Fin d → ZMod N) (θ : State) :
    read N p (shift N p c + θ) = c + read N p θ :=
  funext fun X => by simp only [WholeRecord.read, shift, Pi.add_apply, hp.extend_apply, step_turn]

/-- What goes with the reading `c`: the state on that step, turned back to the first step. -/
def branch (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (ψ : State → ℂ) (c : Fin d → ZMod N) : State → ℂ :=
  (read N p ⁻¹' {0}).indicator fun θ => ψ (shift N p c + θ)

theorem memLp_branch {ψ : State → ℂ} (h : MemLp ψ 2 haar) (p : Fin d → Nat.Primes) (c : Fin d → ZMod N) :
    MemLp (branch N p ψ c) 2 haar :=
  (h.comp_measurePreserving (measurePreserving_add_left haar (shift N p c))).indicator (measurableSet_read p 0).nullMeasurableSet

/-- **The wave of `Cut`, from the state of all the prime modes.** -/
def wave (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) {ψ : State → ℂ} (h : MemLp ψ 2 haar) :
    (Fin d → ZMod N) → Lp ℂ 2 haar := fun c => (memLp_branch h p c).toLp

/-- What is seen of the state. -/
def view (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) {ψ : State → ℂ} (h : MemLp ψ 2 haar) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ := Cut.seen (wave N p h)

/-- **What is seen is the interference between the steps.** -/
theorem view_apply (p : Fin d → Nat.Primes) {ψ : State → ℂ} (h : MemLp ψ 2 haar) (a b : Fin d → ZMod N) :
    view N p h a b = ∫ θ in read N p ⁻¹' {0}, ψ (shift N p a + θ) * conj (ψ (shift N p b + θ)) ∂haar := by
  rw [view, Cut.seen_apply, L2.inner_def, ← integral_indicator (measurableSet_read p 0)]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_branch h p a).coeFn_toLp, (memLp_branch h p b).coeFn_toLp] with θ h1 h2
  change inner ℂ ((memLp_branch h p b).toLp _ θ) ((memLp_branch h p a).toLp _ θ) = _
  rw [h1, h2]
  by_cases hθ : θ ∈ read N p ⁻¹' {0} <;> simp [branch, hθ]

/-- **THEOREM** (one state). The diagonal of the view is the Born weights of the record. -/
theorem view_diag {p : Fin d → Nat.Primes} (hp : Injective p) {ψ : State → ℂ} (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (c : Fin d → ZMod N) :
    view N p h c c = (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  have e : (fun θ => shift N p c + θ) ⁻¹' (read N p ⁻¹' {c}) = read N p ⁻¹' {0} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, read_shift hp, add_eq_left]
  have m := (measurePreserving_add_left haar (shift N p c)).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) (fun θ => Complex.normSq (ψ θ)) (read N p ⁻¹' {c})
  rw [e] at m
  rw [view_apply]
  change _ = ((∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar : ℝ) : ℂ)
  rw [← m, ← integral_complex_ofReal]
  simp only [Complex.mul_conj]

/-- **THEOREM** (what is done to the unseen modes is not seen). Turn the modes that the view does not read, in any way. -/
theorem unseen_turn (p : Fin d → Nat.Primes) {ψ : State → ℂ} (h : MemLp ψ 2 haar) (u : State) (hu : ∀ X, u (p X) = 0)
    (h' : MemLp (fun θ => ψ (u + θ)) 2 haar) : view N p h' = view N p h := by
  ext a b
  have e : (fun θ => u + θ) ⁻¹' (read N p ⁻¹' {0}) = read N p ⁻¹' {0} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, WholeRecord.read, Pi.add_apply, hu, zero_add]
  have m := (measurePreserving_add_left haar u).setIntegral_preimage_emb (measurableEmbedding_addLeft _)
    (fun θ => ψ (shift N p a + θ) * conj (ψ (shift N p b + θ))) (read N p ⁻¹' {0})
  rw [e] at m
  rw [view_apply, view_apply, ← m]
  simp only [add_left_comm u]

/-- **THEOREM**. Undisturbed, all the steps interfere in full. -/
theorem undisturbed_view {p : Fin d → Nat.Primes} (hp : Injective p) (a b : Fin d → ZMod N) :
    view N p (memLp_const (1 : ℂ)) a b = ((1 / (N : ℝ) ^ d : ℝ) : ℂ) := by
  rw [view_apply, ← share hp 0]
  simp

/-- A view that is its own square has no entropy. -/
theorem entropy_of_pure {B : Type*} [Fintype B] [DecidableEq B] {ρ : Matrix B B ℂ} (h : ρ.IsHermitian) (h2 : ρ * ρ = ρ) :
    Cut.entropy h = 0 := by
  have key : ∀ i, h.eigenvalues i * h.eigenvalues i = h.eigenvalues i := fun i => by
    set v : B → ℂ := ⇑(h.eigenvectorBasis i)
    have e : ρ *ᵥ v = (h.eigenvalues i : ℂ) • v := by
      simpa using h.mulVec_eigenvectorBasis i
    have e2 : ((h.eigenvalues i : ℂ) * h.eigenvalues i) • v = (h.eigenvalues i : ℂ) • v := by
      rw [← smul_smul, ← e, ← mulVec_smul, ← e, mulVec_mulVec, h2]
    have hv : v ≠ 0 := fun hv => h.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun hv j)
    exact_mod_cast smul_left_injective ℂ hv e2
  rw [Cut.entropy, Finset.sum_eq_zero, neg_zero]
  intro i _
  rcases mul_eq_zero.1 (show h.eigenvalues i * (h.eigenvalues i - 1) = 0 by linarith [key i]) with h0 | h0
  · simp [h0]
  · simp [sub_eq_zero.1 h0]

/-- **THEOREM** (the view holds nothing). Undisturbed, what is seen has no entropy, whichever modes are seen and however finely.
A record of the same steps holds `d log N`. -/
theorem view_holds_nothing {p : Fin d → Nat.Primes} (hp : Injective p) :
    Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_const (1 : ℂ)))).isHermitian = 0 ∧
      shannonEntropy (weights N p (fun _ => 1) (by simp)) = d * Real.log N := by
  refine ⟨entropy_of_pure _ ?_, undisturbed hp⟩
  have hN : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  ext a b
  change (view N p _ * view N p _) a b = view N p _ a b
  simp only [Matrix.mul_apply, undisturbed_view hp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_mul]
  push_cast
  have : ((N : ℂ)) ^ d ≠ 0 := by exact_mod_cast hN
  field_simp

end

end DimensionalUnification.WholeCut

#print axioms DimensionalUnification.WholeCut.view_diag
#print axioms DimensionalUnification.WholeCut.unseen_turn
#print axioms DimensionalUnification.WholeCut.view_holds_nothing
