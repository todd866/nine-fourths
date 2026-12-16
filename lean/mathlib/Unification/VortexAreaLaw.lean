import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite center-vortex area law

Independent piercings give a product over plaquettes (`expected_prod`, any site probabilities).
With a center of order `N ≥ 2` and one common piercing probability `0 < p < (N − 1)/N`, that product
is an exponential in the number of plaquettes spanning a loop (`area_law`); at `p = (N − 1)/N` the
expectation is zero for positive area. If only a boundary strip can be pierced, each selected plaquette
with the same probability `p`, the exponent is the strip's cardinality instead of the area
(`perimeter_law`, `N ≥ 2`).

The surface is just `Fin A`. A piercing contributes an integer charge to the linking
number by definition. No embedding, intersection theory or gauge dynamics is assumed.
For `N ≥ 2` and probabilities in `[0, 1]` the product weights are a probability law.
The finite sum identities also make sense for unrestricted real parameters.

**Physical reading.** The phase product represents a Wilson loop linked by center
vortices. Its area decay illustrates confinement, with the decay rate read as string
tension in plaquette units. A strip of fixed width suggests a perimeter law.

This finite toy does not prove the Yang–Mills mass gap. The Clay problem remains open.
Public Lean constructions of Yang–Mills existence do not establish that gap either.
-/

namespace Unification.VortexAreaLaw

noncomputable section

variable {N A : ℕ}

/-- **DEFINITION**. An empty plaquette is `none`. The label `some j` carries charge `j + 1`. -/
abbrev State (N : ℕ) := Option (Fin (N - 1))

/-- **DEFINITION**. A configuration assigns one state to each of the `A` plaquettes. -/
abbrev Config (N A : ℕ) := Fin A → State N

/-- **DEFINITION**. The integer contribution of one plaquette to linking. -/
def charge : State N → ℕ
  | none => 0
  | some j => j.val + 1

/-- **DEFINITION**. Linking counts all piercings with their charges. -/
def linking (x : Config N A) : ℕ := ∑ i, charge (x i)

/-- **DEFINITION**. The generating phase for the cyclic center of order `N`. -/
def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- **DEFINITION**. A plaquette contributes the generating phase raised to its charge. -/
def phase (s : State N) : ℂ := root N ^ charge s

/-- **DEFINITION**. The Wilson loop is the product of the plaquette phases. -/
def wilson (x : Config N A) : ℂ := ∏ i, phase (x i)

/-- **THEOREM**. The loop phase depends only on the total linking number. -/
theorem wilson_eq_exp (x : Config N A) :
    wilson x = Complex.exp (2 * Real.pi * Complex.I * linking x / N) := by
  unfold wilson phase
  rw [Finset.prod_pow_eq_pow_sum, root, ← Complex.exp_nat_mul, linking]
  congr 1
  ring

/-- **THEOREM**. For the trivial center every configuration has loop value one. -/
theorem wilson_one (x : Config 1 A) : wilson x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  cases x i with
  | none => simp [phase, charge]
  | some j => exact Fin.elim0 j

/-- **DEFINITION**. A piercing of probability `p` splits its weight equally among
the `N - 1` nonzero charges. For the trivial center take `p = 0`. -/
def weight (p : ℝ) : State N → ℝ
  | none => 1 - p
  | some _ => p / (N - 1 : ℕ)

/-- **DEFINITION**. Independent plaquette weights with site probabilities `q`. -/
def configWeight (q : Fin A → ℝ) (x : Config N A) : ℝ := ∏ i, weight (q i) (x i)

/-- **THEOREM**. Site probabilities in the unit interval give nonnegative product weights. -/
theorem configWeight_nonneg {q : Fin A → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (x : Config N A) : 0 ≤ configWeight q x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i with
  | none => exact sub_nonneg.mpr (hq i).2
  | some _ => exact div_nonneg (hq i).1 (Nat.cast_nonneg _)

/-- **THEOREM**. For `N ≥ 2` the product weights sum to one, even for an empty surface. -/
theorem sum_configWeight (hN : 2 ≤ N) (q : Fin A → ℝ) :
    ∑ x : Config N A, configWeight q x = 1 := by
  unfold configWeight
  rw [← Fintype.prod_sum (fun i (s : State N) => weight (q i) s)]
  apply Finset.prod_eq_one
  intro i _
  have hn : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fintype.sum_option]
  simp [weight, nsmul_eq_mul, mul_div_cancel₀ _ hn]

/-- **DEFINITION**. The expected loop is a finite sum over all configurations. -/
def expected (N : ℕ) (q : Fin A → ℝ) : ℂ :=
  ∑ x : Config N A, (configWeight q x : ℂ) * wilson x

/-- **DEFINITION**. The uniform mean `c_N` of the phases of charges `1, …, N - 1`. -/
def centerMean (N : ℕ) : ℂ :=
  (∑ j : Fin (N - 1), root N ^ (j.val + 1)) / (N - 1 : ℕ)

/-- **THEOREM**. Removing the identity from the vanishing sum of all `N`-th roots
leaves sum `-1`, hence mean `-1 / (N - 1)`. -/
theorem centerMean_eq (hN : 2 ≤ N) : centerMean N = -1 / ((N : ℂ) - 1) := by
  have hz : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N (by omega)
  have hs := Finset.sum_range_succ' (fun k => root N ^ k) (N - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), hz.geom_sum_eq_zero hN, pow_zero] at hs
  rw [centerMean, Fin.sum_univ_eq_sum_range (fun k => root N ^ (k + 1)),
    eq_neg_of_add_eq_zero_left hs.symm,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]

/-- **THEOREM**. The single plaquette average mixes the identity and the center mean. -/
theorem mean_phase (N : ℕ) (p : ℝ) :
    ∑ s : State N, (weight p s : ℂ) * phase s = 1 - (p : ℂ) + p * centerMean N := by
  rw [Fintype.sum_option]
  simp only [weight, phase, charge, pow_zero, mul_one, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast, ← Finset.mul_sum, centerMean]
  ring

/-- **THEOREM**. Independence factors the finite expectation into single-site means. -/
theorem expected_prod (N : ℕ) (q : Fin A → ℝ) :
    expected N q = ∏ i, (1 - (q i : ℂ) + q i * centerMean N) := by
  simp_rw [← mean_phase]
  rw [Fintype.prod_sum]
  simp only [expected, configWeight, wilson, Complex.ofReal_prod, Finset.prod_mul_distrib]

/-- **THEOREM**. A constant piercing probability gives the `A`-th power of one mean. -/
theorem factorisation (N A : ℕ) (p : ℝ) :
    expected N (fun _ : Fin A => p) = (1 - (p : ℂ) + p * centerMean N) ^ A := by
  simp [expected_prod]

/-- **THEOREM**. For `N ≥ 2` the single plaquette factor is real and equals
`1 - p N / (N - 1)`. -/
theorem factor_eq (hN : 2 ≤ N) (p : ℝ) :
    1 - (p : ℂ) + p * centerMean N = ((1 - p * N / (N - 1) : ℝ) : ℂ) := by
  have hn : (N : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : N ≠ 1)
  rw [centerMean_eq hN]
  push_cast
  field_simp
  ring

/-- **DEFINITION**. The decay rate is the negative logarithm of the single-site factor. -/
def sigma (N : ℕ) (p : ℝ) : ℝ := -Real.log (1 - p * N / (N - 1))

/-- **THEOREM**. Below the threshold `(N - 1) / N`, a positive piercing probability
puts the single-site factor strictly between zero and one. -/
theorem factor_mem_Ioo (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p)
    (hlt : p < ((N : ℝ) - 1) / N) :
    1 - p * N / (N - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hn' := sub_pos.mpr hn
  have h := (lt_div_iff₀ (zero_lt_one.trans hn)).mp hlt
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hn').mpr (by simpa using h)),
    sub_lt_self _ (div_pos (mul_pos hp (zero_lt_one.trans hn)) hn')⟩

/-- **THEOREM**. The decay rate is strictly positive in the stated probability range. -/
theorem sigma_pos (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p)
    (hlt : p < ((N : ℝ) - 1) / N) : 0 < sigma N p := by
  obtain ⟨h₀, h₁⟩ := factor_mem_Ioo hN hp hlt
  exact neg_pos.mpr (Real.log_neg h₀ h₁)

/-- **THEOREM**. With independent uniform piercing probability in the stated range,
the expected loop equals the real exponential of minus the decay rate times area. -/
theorem area_law (hN : 2 ≤ N) (A : ℕ) {p : ℝ} (hp : 0 < p)
    (hlt : p < ((N : ℝ) - 1) / N) :
    expected N (fun _ : Fin A => p) = (Real.exp (-sigma N p * A) : ℂ) := by
  rw [factorisation, factor_eq hN, sigma, neg_neg, mul_comm _ (A : ℝ),
    Real.exp_nat_mul, Real.exp_log (factor_mem_Ioo hN hp hlt).1, Complex.ofReal_pow]

/-- **THEOREM**. The modulus of the expected loop has the same exponential area law. -/
theorem norm_area_law (hN : 2 ≤ N) (A : ℕ) {p : ℝ} (hp : 0 < p)
    (hlt : p < ((N : ℝ) - 1) / N) :
    ‖expected N (fun _ : Fin A => p)‖ = Real.exp (-sigma N p * A) := by
  rw [area_law hN A hp hlt, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- **THEOREM**. For `N ≥ 2`, if only plaquettes in `strip` can be pierced, each with the same
probability `p`, the exponent is `strip.card` regardless of the area or the positions of the
selected plaquettes. -/
theorem perimeter_law (hN : 2 ≤ N) (strip : Finset (Fin A)) (p : ℝ) :
    expected N (fun i => if i ∈ strip then p else 0) =
      ((1 - p * N / (N - 1) : ℝ) : ℂ) ^ strip.card := by
  rw [expected_prod, ← Finset.prod_const, ← Fintype.prod_ite_mem strip]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ strip
  · simpa [hi] using factor_eq hN p
  · simp [hi]

#print axioms wilson_eq_exp
#print axioms wilson_one
#print axioms configWeight_nonneg
#print axioms sum_configWeight
#print axioms centerMean_eq
#print axioms mean_phase
#print axioms expected_prod
#print axioms factorisation
#print axioms factor_eq
#print axioms factor_mem_Ioo
#print axioms sigma_pos
#print axioms area_law
#print axioms norm_area_law
#print axioms perimeter_law

end

end Unification.VortexAreaLaw
