import Unification.HilbertHydrodynamics.HilbertModes

/-!
The common detector data are just two complex amplitudes and their outer
product. No spacetime, horizon, or temperature hypotheses enter this module.
-/

noncomputable section
namespace HilbertSpine

open Unification Unification.InfiniteWhole

abbrev ChannelVec := Fin 2 → ℂ
abbrev ChannelMat := Matrix (Fin 2) (Fin 2) ℂ

def dyad (ψ : ChannelVec) : ChannelMat := fun i j => ψ i * star (ψ j)
def unitChannel (ψ : ChannelVec) : Prop := ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1

def axis (n : ℕ) : Wave := ![0, 0, (n : ℤ) + 1]

theorem axis_injective : Function.Injective axis := by
  intro m n h
  have he := congrFun h 2
  simpa [axis] using he

theorem axis_ne_neg (m n : ℕ) : axis m ≠ -axis n := by
  intro h
  have he := congrFun h 2
  simp [axis] at he
  omega

def pair (n : ℕ) (ψ : ChannelVec) : FullModeField :=
  Finsupp.single (axis n) ![ψ 0, ψ 1, 0] +
  Finsupp.single (-axis n) (Triads.vecConj ![ψ 0, ψ 1, 0])

theorem pair_mem (n : ℕ) (ψ : ChannelVec) : pair n ψ ∈ FullSolenoidalRealSpace := by
  refine ⟨?_, ?_⟩
  · intro k
    by_cases hp : k = axis n
    · subst k
      simp [pair, (axis_ne_neg n n).symm]
      simp [Triads.kDot, axis, Fin.sum_univ_succ]
    by_cases hm : k = -axis n
    · subst k
      simp [pair, axis_ne_neg]
      simp [Triads.kDot, axis, Triads.vecConj, Fin.sum_univ_succ]
    simp [pair, Ne.symm hp, Ne.symm hm, Triads.kDot_zero_right]
  · intro k
    by_cases hp : k = axis n
    · subst k
      simp [pair, axis_ne_neg, (axis_ne_neg n n).symm]
    by_cases hm : k = -axis n
    · subst k
      simp [pair, axis_ne_neg, (axis_ne_neg n n).symm]
    have hn : axis n ≠ -k := by
      intro e
      exact hm (by rw [e, neg_neg])
    simp [pair, Ne.symm hp, Ne.symm hm, hn]

def transverse (n : ℕ) : Field →ₗ[ℂ] ChannelVec where
  toFun u := ![u (axis n) 0, u (axis n) 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem read_pair (m n : ℕ) (ψ : ChannelVec) :
    transverse m (core (pair n ψ)) = if n = m then ψ else 0 := by
  change ![pair n ψ (axis m) 0, pair n ψ (axis m) 1] = _
  ext j
  by_cases he : n = m
  · subst n
    fin_cases j <;> simp [pair, (axis_ne_neg m m).symm]
  · fin_cases j <;> simp [pair, (axis_ne_neg m n).symm, axis_injective.eq_iff, he]

/-- Even the physically admissible vectors contain an infinite independent family. -/
theorem independent :
    LinearIndependent ℂ (fun n => core (pair n ![1, 0])) := by
  rw [linearIndependent_iff']
  intro s f h i hi
  have he := congrArg (transverse i) h
  simp only [map_sum, map_smul, read_pair, map_zero] at he
  rw [Finset.sum_eq_single_of_mem i hi (by
    intro j _ hji
    simp [hji])] at he
  simpa using congrFun he 0

theorem infinite : ¬ Module.Finite ℂ Field := by
  intro h
  exact @not_finite ℕ inferInstance independent.finite

/-- A bank of independent transverse modes with their conjugate partners. -/
def bank (a : Fin 9 → ChannelVec) : Field := ∑ i, core (pair i.val (a i))

theorem bank_physical (a : Fin 9 → ChannelVec) : physical (bank a) := by
  have hm : (∑ i, pair i.val (a i)) ∈ FullSolenoidalRealSpace :=
    Submodule.sum_mem _ fun i _ => pair_mem i.val (a i)
  rw [bank, ← map_sum]
  exact sol_physical ⟨_, hm⟩

theorem read_bank (a : Fin 9 → ChannelVec) (i : Fin 9) :
    transverse i.val (bank a) = a i := by
  rw [bank, map_sum, Finset.sum_eq_single i]
  · simp [read_pair]
  · intro j _ h
    rw [read_pair, ite_eq_right (fun e => h (Fin.ext e))]
  · simp

end HilbertSpine

#print axioms HilbertSpine.axis_injective
#print axioms HilbertSpine.axis_ne_neg
#print axioms HilbertSpine.pair_mem
#print axioms HilbertSpine.read_pair
#print axioms HilbertSpine.independent
#print axioms HilbertSpine.infinite
#print axioms HilbertSpine.bank_physical
#print axioms HilbertSpine.read_bank
