import DimensionalUnification.Hangs.MostHeld
import DimensionalUnification.Hangs.WholeCut

/-!
# The whole's phases and its levels are one description

`WholeCut` cuts a state of the phases of all the prime modes. `MostHeld` counts levels: whole numbers `n`, with energy `log n`. Here
the levels are waves over the phases. The level `n` winds round each prime's phase as often as that prime divides `n`.

* `level_flow`: the whole's one history turns the level `n` at the rate `log n`. So its energy is `log n`. Nothing is put in.
* `level_mul`: independent doings multiply.
* `level_orthonormal`: different levels do not overlap. The proof is the history itself. It turns two levels at different rates, and the
  whole's measure does not change, so their overlap can only be zero.
* `entropy_le_most`: let a view of any wave read the levels with energy at most `E`. The levels may interfere, and the unseen side may
  have any size. Its entropy is at most `most E`, so at most `E`. `most_reached`: and some wave reaches that.

So the limit on a horizon's view in `Cut` and the whole's own limit in `MostHeld` are about one object.

**What is taken.** That the whole's states wind forwards only (premise 4: each mode is excited or it is not, and energy is not
negative). Winding backwards too would give every positive fraction, with energy of either sign.
-/

namespace DimensionalUnification.Levels

open MeasureTheory Matrix
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.MostHeld
open scoped ComplexConjugate ComplexOrder

noncomputable section

/-- The primes that divide `n`. -/
def primesOf (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

theorem mem_primesOf {n : ℕ} {p : Nat.Primes} : p ∈ primesOf n ↔ (p : ℕ) ∈ n.primeFactors := Finset.mem_subtype

/-- **The level `n` as a wave over the phases of all the prime modes.** -/
def level (n : ℕ) : C(State, ℂ) :=
  ∏ p ∈ primesOf n, (fourier (n.factorization p : ℤ)).comp ⟨fun θ : State => θ p, continuous_apply p⟩

theorem level_apply (n : ℕ) (θ : State) : level n θ = ∏ p ∈ primesOf n, fourier (n.factorization p : ℤ) (θ p) := by
  simp [level, ContinuousMap.prod_apply]

theorem level_eq {n : ℕ} {s : Finset Nat.Primes} (h : primesOf n ⊆ s) (θ : State) :
    level n θ = ∏ p ∈ s, fourier (n.factorization p : ℤ) (θ p) := by
  rw [level_apply]
  refine Finset.prod_subset h fun p _ hp => ?_
  rw [mem_primesOf, ← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  rw [hp, Nat.cast_zero, fourier_zero]

/-- Independent doings multiply. -/
theorem level_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (θ : State) : level (m * n) θ = level m θ * level n θ := by
  classical
  have h : primesOf (m * n) ⊆ primesOf m ∪ primesOf n := fun p hp => by
    rw [mem_primesOf, Nat.primeFactors_mul hm hn, Finset.mem_union] at hp
    rwa [Finset.mem_union, mem_primesOf, mem_primesOf]
  rw [level_eq h, level_eq Finset.subset_union_left, level_eq Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.cast_add, fourier_add]

theorem fourier_add_point (k : ℤ) (x y : ModePhase) : fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem level_add (n : ℕ) (θ φ : State) : level n (θ + φ) = level n θ * level n φ := by
  simp only [level_apply, Pi.add_apply, fourier_add_point, Finset.prod_mul_distrib]

theorem level_norm (n : ℕ) (θ : State) : level n θ * conj (level n θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, level_apply, norm_prod, Finset.prod_eq_one fun p _ => ?_]
  · simp
  · rw [fourier_apply]; exact Circle.norm_coe _

/-- **The history turns the level `n` at the rate `log n`.** -/
theorem level_flow {n : ℕ} (hn : n ≠ 0) (t : ℝ) : level n (flow t) = Complex.exp (t * Real.log n * Complex.I) := by
  have hlog : (Real.log n : ℝ) = ∑ p ∈ primesOf n, (n.factorization p : ℝ) * Real.log (p : ℕ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity]
    simp only [Nat.cast_pow, Real.log_pow]
    exact (Finset.sum_subtype_of_mem (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
      fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [level_apply, hlog, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [flow, fourier_coe_apply]
  congr 1
  have := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Different levels do not overlap.** -/
theorem level_orthonormal {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ θ, level m θ * conj (level n θ) ∂haar = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [level_norm]
  · set I := ∫ θ, level m θ * conj (level n θ) ∂haar with hI
    have hd : Real.log m - Real.log n ≠ 0 := sub_ne_zero.mpr fun e =>
      h (Nat.cast_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hm.bot_lt)) (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hn.bot_lt)) e))
    -- half a turn of one against the other
    set t := Real.pi / (Real.log m - Real.log n) with ht
    have turn : level m (flow t) * conj (level n (flow t)) = -1 := by
      rw [level_flow hm, level_flow hn, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have : (t : ℂ) * (Real.log m - Real.log n) = Real.pi := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ht, div_mul_cancel₀ _ hd]
      linear_combination Complex.I * this
    have move : I = -1 * I := by
      conv_lhs => rw [hI, ← integral_add_left_eq_self _ (flow t)]
      rw [hI, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun θ => ?_)
      simp only [level_add, map_mul]
      linear_combination (level m θ * conj (level n θ)) * turn
    linear_combination move / 2

/-! ## The limit on a view -/

/-- **No view of the levels up to `E` holds more than `most E`**, whatever the wave, however the levels interfere. -/
theorem entropy_le_most {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : ℝ} (ψ : states E → H)
    (h1 : (Cut.seen ψ).trace = 1) : Cut.entropy (Cut.seen_posSemidef ψ).isHermitian ≤ most E := by
  have h := (Cut.seen_posSemidef ψ).isHermitian
  have hs : ∑ i, h.eigenvalues i = 1 := by
    have := h.trace_eq_sum_eigenvalues
    rw [h1] at this
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact this.symm
  exact MostHeld.entropy_le_most ⟨h.eigenvalues, (Cut.seen_posSemidef ψ).eigenvalues_nonneg, hs⟩

/-- **And some wave reaches it**: each level seen goes with a direction of its own that is not seen. -/
theorem most_reached {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : ℝ} (hE : 0 ≤ E) {e : states E → H}
    (he : Orthonormal ℂ e) : ∃ ψ : states E → H, (Cut.seen ψ).trace = 1 ∧
      Cut.entropy (Cut.seen_posSemidef ψ).isHermitian = most E := by
  have hN : ((states E).card : ℝ) ≠ 0 := by
    rw [card_states]
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (one_le_floor hE))).ne'
  set c : ℝ := ((states E).card : ℝ)⁻¹
  have hs : Cut.seen (Cut.paired e fun _ => c) = (c : ℂ) • 1 := by
    rw [Cut.seen_paired he fun _ => by positivity, smul_one_eq_diagonal]
  refine ⟨Cut.paired e fun _ => c, ?_, ?_⟩
  · rw [hs, trace_smul, trace_one, Fintype.card_coe, smul_eq_mul]
    simp only [c]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hN)
  · have h := (Cut.seen_posSemidef (Cut.paired e fun _ => c)).isHermitian
    have ev : ∀ i, h.eigenvalues i = c := fun i => by
      have h2 := h.mulVec_eigenvectorBasis i
      have h4 := congrArg (· *ᵥ (⇑(h.eigenvectorBasis i) : states E → ℂ)) hs
      simp only [smul_mulVec, one_mulVec] at h4
      have hv : (⇑(h.eigenvectorBasis i) : states E → ℂ) ≠ 0 := fun hv =>
        h.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun hv j)
      have h3 : ((c : ℝ) : ℂ) • (⇑(h.eigenvectorBasis i) : states E → ℂ) = ((h.eigenvalues i : ℝ) : ℂ) • ⇑(h.eigenvectorBasis i) := by
        rw [← h4]
        simpa using h2
      exact_mod_cast (smul_left_injective ℂ hv h3).symm
    rw [Cut.entropy]
    simp only [ev, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, c, Real.log_inv, most]
    field_simp

end

end DimensionalUnification.Levels

#print axioms DimensionalUnification.Levels.level_flow
#print axioms DimensionalUnification.Levels.level_orthonormal
#print axioms DimensionalUnification.Levels.entropy_le_most
#print axioms DimensionalUnification.Levels.most_reached
