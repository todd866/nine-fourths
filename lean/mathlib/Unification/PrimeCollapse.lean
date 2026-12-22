import Unification.PrimeDuality
import Unification.DephasingChannel
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Collapse is averaging, not restriction

A finite cut `s` of the whole (a finite set of primes) keeps the phases on `s` and discards the
rest. There are two ways to send an observable of the whole to an observable of the cut.

* `collapse s f x = ∫ f (merge s x z) dz`: keep `x` on `s` and average the discarded phases over
  the Haar measure of the whole. This is the dimensional collapse.
* `restrict s f x = f (merge s x 0)`: keep `x` on `s` and set the discarded phases to `0`.

**THEOREMS.**
* `collapse_primeChar` (the main theorem): `collapse s χ_k = χ_k` when the support of `k` lies in
  `s`, and `= 0` otherwise. A collapse keeps exactly the arithmetic supported on the cut and
  annihilates the rest. The Haar measure is on the whole infinite torus, so no finite truncation
  is needed; the finite case `s ⊆ S` is `collapse_tower`.
* `restrict_primeChar`: `restrict s χ_k = χ_{k|s}`. Restriction never annihilates a character; it
  replaces `n` by its `s`-part (`restrict_ratChar_natExponent`).
* `collapse_ne_restrict`: whenever `k` reaches outside `s` the two maps differ at every point.
* `collapse_tower`: for `s ⊆ S`, collapsing to `S` and then to `s` is collapsing to `s`.
* `collapse_dephases` (join to the quantum side): couple a qubit to the whole through the phase
  unitary `diag(1, χ_k(x))`. Collapsing the phases of `k` gives the pinching channel
  `Physlib.qubitDephasing`, i.e. `DephasingChannel.dephase 0`; if `k` lies in the cut the
  collapse leaves the coupled state as it is (`collapse_keeps_coherence`).
* `realChar_classify`: every continuous character of the label line is `t ↦ exp(iωt)` for exactly
  one real `ω`. `pullback_frequency_iff`: a character of the whole read along the flow has
  frequency `ω` exactly when `ω = log q` for a positive rational `q`; those frequencies are
  countable (`pullback_frequencies_countable`), so most characters of the line are not readings
  of characters of the whole.

**READING.** A measurement of the whole on a cut is the averaging over what it cannot register;
what survives is the arithmetic built from the registered primes. Restriction is a choice of
values for the discarded phases, not a collapse: it keeps every character, only relabelled.
-/

namespace Unification.PrimeDuality

open TimeInfiniteD MeasureTheory Filter Set Matrix
open scoped BigOperators Topology

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## Collapse and restriction -/

/-- Keep the phases of `x` on `s` and those of `z` off `s`. -/
def merge (s : Finset Nat.Primes) (x z : PrimeTorus) : PrimeTorus :=
  fun p => if p ∈ s then x p else z p

/-- The collapse onto the cut `s`: the Haar average over the discarded phases. -/
def collapse (s : Finset Nat.Primes) (f : PrimeTorus → ℂ) (x : PrimeTorus) : ℂ :=
  ∫ z, f (merge s x z) ∂primeHaar

/-- Restriction to the cut `s`: the discarded phases are set to `0`. -/
def restrict (s : Finset Nat.Primes) (f : PrimeTorus → ℂ) (x : PrimeTorus) : ℂ :=
  f (merge s x 0)

/-- The part of an exponent vector on the cut. -/
def keepPart (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) : Nat.Primes →₀ ℤ :=
  k.filter (· ∈ s)

/-- The part of an exponent vector off the cut. -/
def dropPart (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) : Nat.Primes →₀ ℤ :=
  k.filter (· ∉ s)

theorem keepPart_add_dropPart (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) :
    keepPart s k + dropPart s k = k :=
  Finsupp.filter_add_filter_not k (· ∈ s)

theorem dropPart_eq_zero_iff (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) :
    dropPart s k = 0 ↔ (k.support : Set Nat.Primes) ⊆ s := by
  rw [dropPart, Finsupp.filter_eq_zero_iff]
  constructor
  · intro h p hp
    by_contra hps
    exact (Finsupp.mem_support_iff.mp hp) (h p hps)
  · intro h p hps
    by_contra h0
    exact hps (h (Finsupp.mem_support_iff.mpr h0))

theorem keepPart_eq_self_iff (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) :
    keepPart s k = k ↔ (k.support : Set Nat.Primes) ⊆ s := by
  rw [← dropPart_eq_zero_iff]
  constructor
  · intro h
    have := keepPart_add_dropPart s k
    rw [h] at this
    exact left_eq_add.mp this.symm
  · intro h
    have := keepPart_add_dropPart s k
    rwa [h, add_zero] at this

theorem combinationPhase_zero_right (k : Nat.Primes →₀ ℤ) : combinationPhase k 0 = 0 := by
  simp [combinationPhase]

/-- A character splits over the cut: `χ_k(merge x z) = χ_{k|s}(x) · χ_{k|sᶜ}(z)`. -/
theorem primeChar_merge (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) (x z : PrimeTorus) :
    primeChar k (merge s x z) = primeChar (keepPart s k) x * primeChar (dropPart s k) z := by
  conv_lhs => rw [← keepPart_add_dropPart s k]
  rw [primeChar_add, Pi.mul_apply]
  congr 1
  · unfold primeChar
    congr 1
    apply combinationPhase_congr
    intro p hp
    have : p ∈ s := by
      rw [keepPart, Finsupp.support_filter, Finset.mem_filter] at hp; exact hp.2
    simp [merge, this]
  · unfold primeChar
    congr 1
    apply combinationPhase_congr
    intro p hp
    have : p ∉ s := by
      rw [dropPart, Finsupp.support_filter, Finset.mem_filter] at hp; exact hp.2
    simp [merge, this]

/-- The Haar mean of a character: `1` for the trivial one, `0` otherwise. -/
theorem integral_primeChar (k : Nat.Primes →₀ ℤ) :
    ∫ x, (primeChar k x : ℂ) ∂primeHaar = if k = 0 then 1 else 0 := by
  have h := haar_orthonormal k 0
  simp only [primeChar_zero, Pi.one_apply, Circle.coe_one, map_one, mul_one] at h
  exact h

theorem collapse_const_mul (s : Finset Nat.Primes) (c : ℂ) (f : PrimeTorus → ℂ) (x : PrimeTorus) :
    collapse s (fun y => c * f y) x = c * collapse s f x :=
  integral_const_mul c _

/-- **THEOREM** (collapse is averaging). Collapsing onto the cut `s` keeps the character `χ_k`
when every prime of `k` lies in `s` and annihilates it otherwise. -/
theorem collapse_primeChar (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    collapse s (fun y => (primeChar k y : ℂ)) x =
      if (k.support : Set Nat.Primes) ⊆ s then (primeChar k x : ℂ) else 0 := by
  simp only [collapse, primeChar_merge, Circle.coe_mul]
  rw [integral_const_mul, integral_primeChar]
  by_cases h : (k.support : Set Nat.Primes) ⊆ s
  · simp only [(dropPart_eq_zero_iff s k).mpr h, h, (keepPart_eq_self_iff s k).mpr h,
      ↓reduceIte, mul_one]
  · have h0 : dropPart s k ≠ 0 := fun h0 => h ((dropPart_eq_zero_iff s k).mp h0)
    simp only [h0, h, ↓reduceIte, mul_zero]

/-- **THEOREM** (restriction relabels). Setting the discarded phases to `0` sends `χ_k` to the
character of the part of `k` on the cut. -/
theorem restrict_primeChar (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    restrict s (fun y => (primeChar k y : ℂ)) x = primeChar (keepPart s k) x := by
  simp only [restrict, primeChar_merge, Circle.coe_mul]
  simp [primeChar, combinationPhase_zero_right]

/-- **THEOREM** (the two maps differ). If `k` reaches outside the cut, collapse gives `0` and
restriction gives a value on the unit circle, at every point. -/
theorem collapse_ne_restrict (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ)
    (hk : ¬ (k.support : Set Nat.Primes) ⊆ s) (x : PrimeTorus) :
    collapse s (fun y => (primeChar k y : ℂ)) x = 0 ∧
      ‖restrict s (fun y => (primeChar k y : ℂ)) x‖ = 1 := by
  rw [collapse_primeChar, restrict_primeChar]
  exact ⟨by simp only [hk, ↓reduceIte], Circle.norm_coe _⟩

/-- For a natural number `n`, restriction of `ratChar n` to the cut is the character of the
`s`-part of the factorisation of `n`. -/
theorem restrict_ratChar_natExponent (s : Finset Nat.Primes) (n : ℕ) (x : PrimeTorus) :
    restrict s (fun y => (primeChar (natExponent n) y : ℂ)) x =
      primeChar (keepPart s (natExponent n)) x :=
  restrict_primeChar s _ x

/-- **THEOREM** (collapses compose). For cuts `s ⊆ S`, collapsing to `S` and then to `s` is the
collapse to `s`, on every character. -/
theorem collapse_tower {s S : Finset Nat.Primes} (hsS : s ⊆ S) (k : Nat.Primes →₀ ℤ)
    (x : PrimeTorus) :
    collapse s (collapse S fun y => (primeChar k y : ℂ)) x =
      collapse s (fun y => (primeChar k y : ℂ)) x := by
  have hS : collapse S (fun y => (primeChar k y : ℂ)) =
      fun y => if (k.support : Set Nat.Primes) ⊆ S then (primeChar k y : ℂ) else 0 :=
    funext (collapse_primeChar S k)
  rw [hS]
  by_cases h : (k.support : Set Nat.Primes) ⊆ S
  · simp only [h, ite_true]
  · have hs : ¬ (k.support : Set Nat.Primes) ⊆ s := fun h' => h (h'.trans (by exact_mod_cast hsS))
    rw [collapse_primeChar]
    simp only [hs, ↓reduceIte]
    simp [h, collapse]

/-! ## Join to the quantum side: collapse of the whole dephases a coupled qubit -/

/-- The phase of the basis state `i` of a qubit coupled to the whole through `k`: `χ_{i k}(x)`. -/
def qubitPhase (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) (i : Fin 2) : ℂ :=
  primeChar (((i : ℕ) : ℤ) • k) x

/-- The coupled state `U(x) ρ U(x)†`, `U(x) = diag(1, χ_k(x))`. -/
def coupled (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) (ρ : DephasingChannel.QubitMatrix) :
    DephasingChannel.QubitMatrix :=
  diagonal (qubitPhase k x) * ρ * star (diagonal (qubitPhase k x))

theorem coupled_apply (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) (ρ : DephasingChannel.QubitMatrix)
    (i j : Fin 2) :
    coupled k x ρ i j = ρ i j * primeChar ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) • k) x := by
  simp only [coupled, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, Pi.star_apply, RCLike.star_def, qubitPhase]
  rw [mul_comm (primeChar _ x : ℂ), mul_assoc, primeChar_mul_conj, sub_smul]

theorem support_smul_ne_zero {m : ℤ} (hm : m ≠ 0) (k : Nat.Primes →₀ ℤ) :
    (m • k).support = k.support :=
  Finsupp.support_smul_eq hm

/-- **THEOREM** (the collapse of the whole is the pinching channel). Couple a qubit to the
whole through `k`. If `k` reaches outside the cut `s`, collapsing onto `s` sends the coupled
state to `Physlib.qubitDephasing ρ` (diagonal kept, coherences removed), the zero-factor
dephasing channel `DephasingChannel.dephase 0`. -/
theorem collapse_dephases (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ)
    (hk : ¬ (k.support : Set Nat.Primes) ⊆ s) (ρ : DephasingChannel.QubitMatrix) (x : PrimeTorus) :
    Matrix.of (fun i j => collapse s (fun y => coupled k y ρ i j) x) =
        Physlib.qubitDephasing ρ ∧
      Physlib.qubitDephasing ρ = DephasingChannel.dephase 0 ρ := by
  refine ⟨?_, (DephasingChannel.zero_is_pinching ρ).symm⟩
  ext i j
  simp only [Matrix.of_apply, coupled_apply]
  rw [collapse_const_mul, collapse_primeChar]
  change _ = (diagonal (diag ρ)) i j
  by_cases hij : i = j
  · subst hij
    simp [primeChar_zero]
  · have hm : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ≠ 0 := by
      intro h; apply hij; apply Fin.ext; omega
    simp only [support_smul_ne_zero hm, hk, ↓reduceIte, mul_zero, diagonal_apply_ne _ hij]

/-- If `k` lies inside the cut, the collapse keeps the coupled state, coherences included. -/
theorem collapse_keeps_coherence (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ)
    (hk : (k.support : Set Nat.Primes) ⊆ s) (ρ : DephasingChannel.QubitMatrix) (x : PrimeTorus) :
    Matrix.of (fun i j => collapse s (fun y => coupled k y ρ i j) x) = coupled k x ρ := by
  ext i j
  simp only [Matrix.of_apply, coupled_apply]
  rw [collapse_const_mul, collapse_primeChar]
  by_cases hm : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) = 0
  · simp [hm]
  · simp only [support_smul_ne_zero hm, hk, ↓reduceIte]

/-! ## Characters of the label line, and which of them the whole reads -/

/-- A continuous character of the label line. -/
def IsRealChar (ψ : ℝ → Circle) : Prop :=
  Continuous ψ ∧ ∀ a b, ψ (a + b) = ψ a * ψ b

private theorem freq_unique {ω ω' : ℝ} (h : ∀ t, Circle.exp (ω * t) = Circle.exp (ω' * t)) :
    ω = ω' := by
  by_contra hne
  have hd : ω - ω' ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h (Real.pi / (ω - ω')))
  have h1 : ω * (Real.pi / (ω - ω')) - ω' * (Real.pi / (ω - ω')) = Real.pi := by
    field_simp
  have hpi := Real.pi_pos
  have h2 : Real.pi = m * (2 * Real.pi) := by linarith
  have h3 : (1 : ℝ) = (m * 2 : ℤ) := by
    push_cast
    exact mul_right_cancel₀ hpi.ne' (by linarith : (1 : ℝ) * Real.pi = (m * 2) * Real.pi)
  have h4 : (m * 2 : ℤ) = 1 := by exact_mod_cast h3.symm
  omega

/-- **THEOREM** (characters of the label line). Every continuous character of `ℝ` is
`t ↦ exp(iωt)` for exactly one real `ω`. Proof: lift `ψ` through the covering `Circle.exp`
(`IsCoveringMap.existsUnique_continuousMap_lifts`, `ℝ` simply connected); uniqueness of lifts
makes the lift additive, and a continuous additive map `ℝ → ℝ` is linear. -/
theorem realChar_classify (ψ : ℝ → Circle) :
    IsRealChar ψ ↔ ∃! ω : ℝ, ∀ t, ψ t = Circle.exp (ω * t) := by
  constructor
  · rintro ⟨hc, hadd⟩
    refine existsUnique_of_exists_of_unique ?_ fun ω ω' h h' =>
      freq_unique fun t => (h t).symm.trans (h' t)
    have h0 : ψ 0 = 1 := by
      have := hadd 0 0
      rw [add_zero] at this
      exact mul_eq_left.mp this.symm
    let f : C(ℝ, Circle) := ⟨ψ, hc⟩
    obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      f 0 0 (by simp [f, h0])
    have hFt : ∀ t, Circle.exp (F t) = ψ t := fun t => congrFun hF t
    have hFadd : ∀ a t, F (a + t) = F a + F t := by
      intro a
      let G : C(ℝ, ℝ) := ⟨fun t => F (a + t) - F a, by fun_prop⟩
      have hG := huniq G ⟨by simp [G], by
        funext t
        simp only [Function.comp, G, ContinuousMap.coe_mk, f]
        rw [Circle.exp_sub, hFt, hFt, hadd, mul_div_cancel_left]⟩
      intro t
      have := congrArg (fun H : C(ℝ, ℝ) => H t) hG
      simp only [G, ContinuousMap.coe_mk] at this
      linarith
    let A : ℝ →+ ℝ := ⟨⟨F, hF0⟩, fun a b => hFadd a b⟩
    let L := A.toRealLinearMap F.continuous
    refine ⟨F 1, fun t => ?_⟩
    have : F t = t * F 1 := by
      have := L.map_smul t 1
      simpa [L, A, smul_eq_mul] using this
    rw [← hFt, this, mul_comm]
  · rintro ⟨ω, hω, -⟩
    refine ⟨?_, fun a b => ?_⟩
    · have : ψ = fun t => Circle.exp (ω * t) := funext hω
      rw [this]; fun_prop
    · rw [hω, hω, hω, mul_add, Circle.exp_add]

theorem ratChar_flow_circle {q : ℚ} (hq : 0 < q) (t : ℝ) :
    ratChar q (primeFlow t) = Circle.exp (Real.log q * t) := by
  apply Circle.coe_inj.mp
  rw [(ratChar_flow hq t).1, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- **THEOREM** (which frequencies the whole reads). A continuous character of the whole, read
along the flow, is the character `exp(iωt)` of the label line exactly when `ω = log q` for a
positive rational `q`. -/
theorem pullback_frequency_iff (ω : ℝ) :
    (∃ χ : PrimeTorus → Circle, IsCharacter χ ∧ ∀ t, χ (primeFlow t) = Circle.exp (ω * t)) ↔
      ∃ q : ℚ, 0 < q ∧ ω = Real.log q := by
  constructor
  · rintro ⟨χ, hχ, hflow⟩
    obtain ⟨⟨q, hq⟩, rfl, -⟩ := (isCharacter_iff_rat χ).mp hχ
    refine ⟨q, hq, freq_unique fun t => ?_⟩
    rw [← hflow t, ratChar_flow_circle hq]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨ratChar q, (isCharacter_iff_rat _).mpr ⟨⟨q, hq⟩, rfl, fun r hr => by
      rcases r with ⟨r, hr0⟩
      exact Subtype.ext (ratChar_injOn hr0 hq hr.symm)⟩, ratChar_flow_circle hq⟩

/-- The frequencies read from the whole are countable; the label line has uncountably many
characters, so most of them are not readings of characters of the whole. -/
theorem pullback_frequencies_countable :
    {ω : ℝ | ∃ χ : PrimeTorus → Circle, IsCharacter χ ∧
      ∀ t, χ (primeFlow t) = Circle.exp (ω * t)}.Countable ∧
    {ω : ℝ | ∃ χ : PrimeTorus → Circle, IsCharacter χ ∧
      ∀ t, χ (primeFlow t) = Circle.exp (ω * t)} ≠ univ := by
  have hc : {ω : ℝ | ∃ χ : PrimeTorus → Circle, IsCharacter χ ∧
      ∀ t, χ (primeFlow t) = Circle.exp (ω * t)}.Countable := by
    refine ((Set.countable_range fun q : ℚ => Real.log q)).mono ?_
    intro ω hω
    obtain ⟨q, -, rfl⟩ := (pullback_frequency_iff ω).mp hω
    exact ⟨q, rfl⟩
  refine ⟨hc, fun h => ?_⟩
  rw [h] at hc
  exact Cardinal.not_countable_real hc

end

end Unification.PrimeDuality

#print axioms Unification.PrimeDuality.collapse_primeChar
#print axioms Unification.PrimeDuality.restrict_primeChar
#print axioms Unification.PrimeDuality.collapse_ne_restrict
#print axioms Unification.PrimeDuality.collapse_tower
#print axioms Unification.PrimeDuality.collapse_dephases
#print axioms Unification.PrimeDuality.collapse_keeps_coherence
#print axioms Unification.PrimeDuality.realChar_classify
#print axioms Unification.PrimeDuality.pullback_frequency_iff
#print axioms Unification.PrimeDuality.pullback_frequencies_countable
