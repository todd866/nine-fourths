import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Unification.RegistrationCore

/-!
# The focusing theorem and the area theorem along a null generator

The library proves Raychaudhuri's equation at one point, at equilibrium (`θ = 0`, no shear):
`dθ/dλ = −R(k, k)` (`Geometry.raychaudhuri_focusing`, `Geometry.raychaudhuri_focusing_chart`).
This module takes the full equation along one generator as a named input and proves what it
forces, completely.

For a hypersurface-orthogonal null congruence in `d` dimensions (twist zero, as for the
generators of a horizon), with affine label `λ`, expansion `θ`, shear squared `σ̂² ≥ 0`:

  `dθ/dλ = −θ²/(d−2) − σ̂² − R(k, k)`          (Raychaudhuri 1955; Sachs 1961)

With Einstein's equation `R(k, k) = (8πG/c⁴) T(k, k)` and the null energy condition
`T(k, k) ≥ 0`, this gives `dθ/dλ ≤ −θ²/(d−2)` (Penrose 1965; Hawking 1971; Hawking and Ellis
1973, §4.4).

**THEOREMS.**
* `riccati_bound` (the comparison lemma, proved in full). If `u' ≤ −u²/n` on `[0, L)`, `n > 0`,
  and `u(0) = u₀ < 0`, then `n + u₀λ > 0` and `u(λ) ≤ n u₀/(n + u₀λ)` on `[0, L)`.
* `caustic_within`: such a `u` exists on `[0, L)` only if `L ≤ n/|u₀|`: the bound tends to `−∞`
  as `λ → n/|u₀|`.
* `focusing`: on a generator obeying Raychaudhuri, Einstein and the null energy condition,
  `θ' ≤ −θ²/(d−2)`; `focusing_caustic`: if `θ(λ₀) < 0`, the generator reaches a caustic within
  affine distance `(d−2)/|θ(λ₀)|`, i.e. its segment ends by then.
* `area_theorem`: the contrapositive in the form available here (Hawking 1971, 1972): a
  generator with no caustic to the future (defined for every `λ ≥ 0`) has `θ ≥ 0` everywhere,
  and an area element `a` with `a' = θ a`, `a > 0` is non-decreasing.

**The programme's side.** A registration count is a `RegistrationCore.TickCount`: monotone,
because a registration is never undone. Let the horizon hold `σ` registered bits per unit area
(the area per registered bit is `1/σ`):
* `tickCount_of_monotone_area`, `monotone_area_of_tickCount`: `σ a` is the count of a
  `TickCount` along the generator exactly when `a` is non-decreasing.
* `area_theorem_count`: under the inputs of the area theorem, `σ a` IS such a count. Hawking's
  theorem is the geometric side of "registrations are never undone"; where the area along a
  generator would shrink (`θ < 0`), `focusing_caustic` says the generator leaves the horizon
  within `(d−2)/|θ|`, so no count held on it is undone.

**NAMED HYPOTHESES.** `CompleteGenerator.raychaudhuri` and `GeneratorSegment.raychaudhuri` (the
full Raychaudhuri equation along the generator; only its value at an equilibrium point is a
theorem in the library); `NullEnergy.einstein` and `NullEnergy.nec` (Einstein's equation
contracted with `k`, and the null energy condition).
-/

namespace Unification.Geometry.Focusing

open Set

/-! ## The comparison lemma -/

/-- **THEOREM** (comparison lemma). If `u` is differentiable on `[0, L)` with
`u' ≤ −u²/n` (`n > 0`) and `u(0) = u₀ < 0`, then for every `λ ∈ [0, L)`: `n + u₀ λ > 0` and
`u(λ) ≤ n u₀/(n + u₀ λ)`. -/
theorem riccati_bound {n L u₀ : ℝ} {u u' : ℝ → ℝ} (hn : 0 < n)
    (hd : ∀ s ∈ Ico 0 L, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Ico 0 L, u' s ≤ -(u s) ^ 2 / n)
    (h0 : u 0 = u₀) (hneg : u₀ < 0) :
    ∀ s ∈ Ico 0 L, 0 < n + u₀ * s ∧ u s ≤ n * u₀ / (n + u₀ * s) := by
  have hcont : ContinuousOn u (Ico 0 L) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  -- `u` is antitone, so it stays below `u₀ < 0`.
  have hanti : AntitoneOn u (Ico 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 L) hcont
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      have h1 := (le_div_iff₀ hn).1 (hineq x hx')
      have h2 : u' x * n ≤ 0 := by nlinarith [sq_nonneg (u x)]
      by_contra hc
      push Not at hc
      nlinarith
  intro s hs
  have h0mem : (0 : ℝ) ∈ Ico 0 L := ⟨le_rfl, lt_of_le_of_lt hs.1 hs.2⟩
  have hneg_all : ∀ x ∈ Ico 0 L, u x < 0 := fun x hx => by
    have := hanti h0mem hx hx.1; rw [h0] at this; linarith
  -- `w = 1/u − λ/n` is monotone.
  have hw : MonotoneOn (fun x => (u x)⁻¹ - x / n) (Ico 0 L) := by
    have hdw : ∀ x ∈ Ico 0 L,
        HasDerivAt (fun x => (u x)⁻¹ - x / n) (-(u' x) / (u x) ^ 2 - 1 / n) x := fun x hx => by
      have h1 := (hd x hx).inv (hneg_all x hx).ne
      have h2 : HasDerivAt (fun x : ℝ => x / n) (1 / n) x := by
        simpa using (hasDerivAt_id x).div_const n
      exact h1.sub h2
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 L)
    · exact fun x hx => (hdw x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hdw x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hdw x hx').deriv]
      have hux := hneg_all x hx'
      have hsq : 0 < (u x) ^ 2 := by nlinarith
      have hi := (le_div_iff₀ hn).1 (hineq x hx')
      rw [sub_nonneg, le_div_iff₀ hsq, one_div_mul_eq_div, div_le_iff₀ hn]
      nlinarith
  have hws := hw h0mem hs hs.1
  simp only [h0, zero_div, sub_zero] at hws
  set x := u s with hx
  have hxneg : x < 0 := hneg_all s hs
  have hP : 0 < n * x * u₀ := by
    have : 0 < x * u₀ := mul_pos_of_neg_of_neg hxneg hneg
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hws hP.le
  have hu0 : u₀ ≠ 0 := hneg.ne
  have hx0 : x ≠ 0 := hxneg.ne
  have hn0 : n ≠ 0 := hn.ne'
  have e1 : u₀⁻¹ * (n * x * u₀) = n * x := by field_simp
  have e2 : (x⁻¹ - s / n) * (n * x * u₀) = n * u₀ - s * x * u₀ := by
    field_simp
  rw [e1, e2] at hm
  have key : x * (n + u₀ * s) ≤ n * u₀ := by nlinarith
  have hk : 0 < n + u₀ * s := by
    by_contra hk
    push Not at hk
    have : 0 ≤ x * (n + u₀ * s) := mul_nonneg_of_nonpos_of_nonpos hxneg.le hk
    have : n * u₀ < 0 := mul_neg_of_pos_of_neg hn hneg
    linarith
  exact ⟨hk, by rw [le_div_iff₀ hk]; exact key⟩

/-- **THEOREM** (caustic). Under the hypotheses of `riccati_bound`, the interval of existence
has length at most `n/|u₀|`. -/
theorem caustic_within {n L u₀ : ℝ} {u u' : ℝ → ℝ} (hn : 0 < n)
    (hd : ∀ s ∈ Ico 0 L, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Ico 0 L, u' s ≤ -(u s) ^ 2 / n)
    (h0 : u 0 = u₀) (hneg : u₀ < 0) :
    L ≤ n / (-u₀) := by
  by_contra hL
  push Not at hL
  have hpos : 0 < -u₀ := neg_pos.2 hneg
  have hmem : n / (-u₀) ∈ Ico 0 L := ⟨div_nonneg hn.le hpos.le, hL⟩
  have := (riccati_bound hn hd hineq h0 hneg _ hmem).1
  have hu0 : u₀ ≠ 0 := hneg.ne
  have e : n + u₀ * (n / (-u₀)) = 0 := by field_simp; ring
  linarith

/-! ## Raychaudhuri along a generator -/

/-- Einstein's equation contracted with the generator's tangent and the null energy condition,
along the generator. `G`, `c` are Newton's constant and the speed of light. -/
structure NullEnergy (G c : ℝ) (Rkk Tkk : ℝ → ℝ) : Prop where
  G_pos : 0 < G
  c_pos : 0 < c
  /-- **NAMED HYPOTHESIS** (Einstein's equation, null contraction): `R(k,k) = (8πG/c⁴) T(k,k)`. -/
  einstein : ∀ s, Rkk s = 8 * Real.pi * G / c ^ 4 * Tkk s
  /-- **NAMED HYPOTHESIS** (null energy condition): `T(k,k) ≥ 0`. -/
  nec : ∀ s, 0 ≤ Tkk s

theorem NullEnergy.Rkk_nonneg {G c : ℝ} {Rkk Tkk : ℝ → ℝ} (h : NullEnergy G c Rkk Tkk) (s : ℝ) :
    0 ≤ Rkk s := by
  rw [h.einstein]; have := h.G_pos; have := h.c_pos
  exact mul_nonneg (by positivity) (h.nec s)

/-- A segment `λ ∈ [0, L)` of a twist-free null generator in dimension `d = n + 2`. -/
structure GeneratorSegment (n L : ℝ) where
  θ : ℝ → ℝ
  shear2 : ℝ → ℝ
  Rkk : ℝ → ℝ
  shear2_nonneg : ∀ s, 0 ≤ shear2 s
  /-- **NAMED HYPOTHESIS** (Raychaudhuri along the generator):
  `dθ/dλ = −θ²/n − σ̂² − R(k,k)`. -/
  raychaudhuri : ∀ s ∈ Ico 0 L, HasDerivAt θ (-(θ s) ^ 2 / n - shear2 s - Rkk s) s

/-- **THEOREM** (focusing). With `R(k,k) ≥ 0` (from Einstein and the NEC), `θ' ≤ −θ²/n`. -/
theorem focusing {n L : ℝ} (g : GeneratorSegment n L) (hR : ∀ s, 0 ≤ g.Rkk s) (s : ℝ) :
    -(g.θ s) ^ 2 / n - g.shear2 s - g.Rkk s ≤ -(g.θ s) ^ 2 / n := by
  linarith [g.shear2_nonneg s, hR s]

/-- **THEOREM** (focusing to a caustic). On a segment `[0, L)` of a generator obeying
Raychaudhuri, Einstein and the NEC, in dimension `n + 2 ≥ 3`: if `θ(0) < 0` then
`L ≤ n/|θ(0)|`, and `θ(λ) ≤ n θ(0)/(n + θ(0) λ)` on the segment. -/
theorem focusing_caustic {n L G c : ℝ} {Tkk : ℝ → ℝ} (hn : 0 < n) (g : GeneratorSegment n L)
    (hE : NullEnergy G c g.Rkk Tkk) (hneg : g.θ 0 < 0) :
    L ≤ n / (-g.θ 0) ∧ ∀ s ∈ Ico 0 L, g.θ s ≤ n * g.θ 0 / (n + g.θ 0 * s) :=
  ⟨caustic_within hn g.raychaudhuri (fun s _ => focusing g hE.Rkk_nonneg s) rfl hneg,
    fun s hs => (riccati_bound hn g.raychaudhuri (fun s _ => focusing g hE.Rkk_nonneg s) rfl
      hneg s hs).2⟩

/-- A twist-free null generator with no caustic to the future: defined for every `λ ≥ 0`. -/
structure CompleteGenerator (n : ℝ) where
  θ : ℝ → ℝ
  shear2 : ℝ → ℝ
  Rkk : ℝ → ℝ
  shear2_nonneg : ∀ s, 0 ≤ shear2 s
  /-- **NAMED HYPOTHESIS** (Raychaudhuri along the generator, for every `λ ≥ 0`). -/
  raychaudhuri : ∀ s, 0 ≤ s → HasDerivAt θ (-(θ s) ^ 2 / n - shear2 s - Rkk s) s

/-- The segment of a complete generator starting at `λ₀`, relabelled to start at `0`. -/
def CompleteGenerator.segmentFrom {n : ℝ} (g : CompleteGenerator n) {s₀ : ℝ} (h₀ : 0 ≤ s₀)
    (L : ℝ) : GeneratorSegment n L where
  θ u := g.θ (s₀ + u)
  shear2 u := g.shear2 (s₀ + u)
  Rkk u := g.Rkk (s₀ + u)
  shear2_nonneg u := g.shear2_nonneg _
  raychaudhuri u hu := (g.raychaudhuri (s₀ + u) (by linarith [hu.1])).comp_const_add s₀ u

/-- **THEOREM** (area theorem, Hawking 1971). A generator with no caustic to the future that
obeys Raychaudhuri, Einstein and the NEC has `θ ≥ 0` at every `λ ≥ 0`. -/
theorem area_theorem_expansion {n G c : ℝ} {Tkk : ℝ → ℝ} (hn : 0 < n) (g : CompleteGenerator n)
    (hE : NullEnergy G c g.Rkk Tkk) : ∀ s, 0 ≤ s → 0 ≤ g.θ s := by
  intro s₀ h₀
  by_contra hneg
  push Not at hneg
  set L := n / (-g.θ s₀) + 1 with hLdef
  have hE' : NullEnergy G c (g.segmentFrom h₀ L).Rkk (fun u => Tkk (s₀ + u)) :=
    { G_pos := hE.G_pos, c_pos := hE.c_pos, einstein := fun u => hE.einstein _,
      nec := fun u => hE.nec _ }
  have h0 : (g.segmentFrom h₀ L).θ 0 = g.θ s₀ := by simp [CompleteGenerator.segmentFrom]
  have := (focusing_caustic hn (g.segmentFrom h₀ L) hE' (by rw [h0]; exact hneg)).1
  rw [h0, hLdef] at this
  linarith

/-- **THEOREM** (area theorem, area form). If the area element `a > 0` of the generator obeys
`a' = θ a` for `λ ≥ 0`, it is non-decreasing on `λ ≥ 0`. -/
theorem area_theorem {n G c : ℝ} {Tkk : ℝ → ℝ} (hn : 0 < n) (g : CompleteGenerator n)
    (hE : NullEnergy G c g.Rkk Tkk) {a : ℝ → ℝ} (hpos : ∀ s, 0 ≤ s → 0 < a s)
    (ha : ∀ s, 0 ≤ s → HasDerivAt a (g.θ s * a s) s) : MonotoneOn a (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun x hx => (ha x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (ha x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(ha x (le_of_lt hx)).deriv]
    exact mul_nonneg (area_theorem_expansion hn g hE x (le_of_lt hx)) (hpos x (le_of_lt hx)).le

/-! ## The programme's side: a count held on the horizon is a `TickCount` -/

/-- Labels `λ ≥ 0` along a generator. -/
abbrev Label := {s : ℝ // 0 ≤ s}

/-- **CONSTRUCTION**. A non-decreasing area element, at `σ > 0` registered bits per unit area,
is the count of a `TickCount` along the generator. -/
def tickCount_of_monotone_area {σ : ℝ} (hσ : 0 < σ) {a : ℝ → ℝ} (ha : MonotoneOn a (Ici 0)) :
    RegistrationCore.TickCount Label where
  count s := σ * a s
  mono p q hpq := mul_le_mul_of_nonneg_left (ha p.2 q.2 hpq) hσ.le

/-- **THEOREM**. Conversely, if `σ a` is the count of a `TickCount` along the generator,
`a` is non-decreasing: a count held on the horizon at a fixed area per registered bit can be
a registration count only where the area does not shrink. -/
theorem monotone_area_of_tickCount {σ : ℝ} (hσ : 0 < σ) {a : ℝ → ℝ}
    (A : RegistrationCore.TickCount Label) (hA : ∀ s : Label, A.count s = σ * a s) :
    MonotoneOn a (Ici 0) := by
  intro p hp q hq hpq
  have := A.mono (show (⟨p, hp⟩ : Label) ≤ ⟨q, hq⟩ from hpq)
  rw [hA, hA] at this
  exact le_of_mul_le_mul_left this hσ

/-- **THEOREM** (the area theorem as a registration count). Under the inputs of the area
theorem, `σ a` is the count of a `TickCount` along the generator, for every `σ > 0`. -/
theorem area_theorem_count {n G c σ : ℝ} {Tkk : ℝ → ℝ} (hn : 0 < n) (hσ : 0 < σ)
    (g : CompleteGenerator n) (hE : NullEnergy G c g.Rkk Tkk) {a : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < a s) (ha : ∀ s, 0 ≤ s → HasDerivAt a (g.θ s * a s) s) :
    ∃ A : RegistrationCore.TickCount Label, ∀ s : Label, A.count s = σ * a s :=
  ⟨tickCount_of_monotone_area hσ (area_theorem hn g hE hpos ha), fun _ => rfl⟩

end Unification.Geometry.Focusing

#print axioms Unification.Geometry.Focusing.riccati_bound
#print axioms Unification.Geometry.Focusing.caustic_within
#print axioms Unification.Geometry.Focusing.NullEnergy.Rkk_nonneg
#print axioms Unification.Geometry.Focusing.focusing
#print axioms Unification.Geometry.Focusing.focusing_caustic
#print axioms Unification.Geometry.Focusing.area_theorem_expansion
#print axioms Unification.Geometry.Focusing.area_theorem
#print axioms Unification.Geometry.Focusing.tickCount_of_monotone_area
#print axioms Unification.Geometry.Focusing.monotone_area_of_tickCount
#print axioms Unification.Geometry.Focusing.area_theorem_count
