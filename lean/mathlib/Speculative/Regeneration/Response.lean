import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Selection and reset risk in a model of regenerative memory

A risk bound for selection with unchanged susceptibility, a two-mode obstruction,
and the storage cost of an injective response model. The numerical constants are
the rounded margins in Durant et al. (2017), Figs. 1C, 4F and 5, and accompanying
text. See docs/REGENERATION.md for the assumptions and the missing comparison.

In context A the event is a double-headed outcome. In B the event is failure to
reach stable wild type. Population comparability, sampling models and the
biological interpretation are outside these proofs.
-/
namespace Speculative.Regeneration
noncomputable section

def UnitRate (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

/-- p is the mass of an A-selected stratum. b is direct B risk. r and s
are the direct B risks in that stratum and its complement. Existence of
this decomposition is a substantive comparability assumption. -/
def Compatible (p b r : ℝ) : Prop :=
  UnitRate r ∧ ∃ s, UnitRate s ∧ b = p*r + (1-p)*s

/-- The exact feasible interval, including arbitrary dependence between
selection and direct risk. No independence assumption is needed. -/
theorem exact_interval {p b r : ℝ} (hp : p < 1) :
    Compatible p b r ↔ UnitRate r ∧ b + p - 1 ≤ p*r ∧ p*r ≤ b := by
  constructor
  · rintro ⟨hr, s, ⟨hs,hs'⟩, e⟩
    exact ⟨hr, by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hs')],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) hs]⟩
  · rintro ⟨hr,lo,hi⟩
    have d : 0 < 1-p := sub_pos.mpr hp
    refine ⟨hr, (b-p*r)/(1-p), ⟨div_nonneg (sub_nonneg.mpr hi) d.le,
      (div_le_iff₀ d).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ d.ne']
    ring

theorem selection_bound {p b r : ℝ} (hp : 0 < p) (hi : p ≤ 1)
    (h : Compatible p b r) : r ≤ b/p := by
  obtain ⟨_, s, ⟨hs,_⟩, e⟩ := h
  apply (le_div_iff₀ hp).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hs]

/-- If direct risk is rare, concentrating every failure in the selected
stratum is both feasible and optimal. -/
theorem attains {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) (h : b ≤ p) :
    Compatible p b (b/p) := by
  refine ⟨⟨div_nonneg hb hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩,
    0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [mul_div_cancel₀ _ hp.ne']
  ring

/-- q is the unknown B risk after selection. d is the risk in a separate
reference population. The two signed discrepancies telescope. -/
theorem tradeoff {p b r : ℝ} (hp : 0 < p) (hi : p ≤ 1)
    (h : Compatible p b r) (q d : ℝ) :
    d - b/p ≤ (q-r) + (d-q) := by
  linarith [selection_bound hp hi h]

/-- Even if the direct-risk budget for a matched source is larger by
epsilon and the reference is lower by eta, the combined discrepancy
must account for the residual. Assumptions are one sided. -/
theorem robust_gap {p b r q d eps eta write route upper : ℝ}
    (hp : 0 < p) (hi : p ≤ 1) (h : Compatible p b r)
    (budget : b ≤ upper + eps) (change : q-r ≤ write) (path : d-q-eta ≤ route) :
    d - eta - (upper+eps)/p ≤ write + route := by
  have e : r ≤ (upper+eps)/p := (selection_bound hp hi h).trans
    (div_le_div_of_nonneg_right budget hp.le)
  linarith

/-- Numerical illustration at the reported rates. -/
theorem displayed {r : ℝ} (h : Compatible (23/100) (1/100) r) (q : ℝ) :
    r ≤ 1/23 ∧ 709/1150 ≤ (q-r) + (66/100-q) := by
  have e := selection_bound (by norm_num) (by norm_num) h
  constructor <;> linarith

theorem displayed_sharp : Compatible (23/100) (1/100) (1/23) := by
  apply (exact_interval (by norm_num)).mpr
  norm_num [UnitRate]

/-- Two alternative histories can have identical direct and reference
observations. One keeps the selected risk, the other matches the reference. -/
theorem endpoints :
    ∃ r q₁ q₂ : ℝ, Compatible (23/100) (1/100) r ∧
      UnitRate q₁ ∧ UnitRate q₂ ∧ q₁ = r ∧ q₂ = 66/100 ∧ q₂-q₁ = 709/1150 := by
  exact ⟨1/23, 1/23, 66/100, displayed_sharp, by norm_num [UnitRate],
    by norm_num [UnitRate], rfl, rfl, by norm_num⟩

/-- If the two error allowances are small enough, the two accounts
cannot both hold at the given margins. -/
theorem uniform_gap {p b d r : ℝ} (lo : 0 < p) (hi : p ≤ 1)
    (h : Compatible p b r) (q : ℝ)
    {pl bu dl : ℝ} (hl : 0 < pl) (lp : pl ≤ p) (ub : b ≤ bu) (ld : dl ≤ d) :
    dl - bu/pl ≤ (q-r) + (d-q) := by
  have e := (le_div_iff₀ lo).mp (selection_bound lo hi h)
  have f : r ≤ bu/pl := (le_div_iff₀ hl).mpr
    ((mul_le_mul_of_nonneg_left lp h.1.1).trans (e.trans ub))
  linarith

/-- With unrestricted risk in other routes, even the share of comparable
cryptic-origin lineages in a pooled D group has an upper bound. -/
theorem origin_share {p b q d w v : ℝ} (hp : 0 < p) (hi : p ≤ 1)
    (rare : b < p) (passive : Compatible p b q)
    (mixing : d = w*q + (1-w)*v) (hw : UnitRate w) (hv : v ≤ 1) :
    w ≤ (1-d)/(1-b/p) := by
  have e : b/p < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  apply (le_div_iff₀ (sub_pos.mpr e)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (selection_bound hp hi passive) hw.1,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw.2)]

/-- If the reference is above the selection ceiling, the bound on the
route's share of that reference is sharp. The other route is unconstrained
except for having a valid probability. -/
theorem origin_share_iff {p b d w : ℝ} (hp : 0 < p) (hi : p ≤ 1)
    (hb : 0 ≤ b) (rare : b < p) (hw : UnitRate w) (gap : b/p < d) :
    (∃ q v, Compatible p b q ∧ UnitRate v ∧ d = w*q + (1-w)*v) ↔
      w ≤ (1-d)/(1-b/p) := by
  constructor
  · rintro ⟨q, v, h, hv, mixEq⟩
    exact origin_share hp hi rare h mixEq hw hv.2
  · intro h
    have pos : 0 < 1-b/p := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
    have e := (le_div_iff₀ pos).mp h
    have ww : 0 < 1-w := sub_pos.mpr (h.trans_lt ((div_lt_iff₀ pos).mpr (by linarith)))
    have hq := mul_le_of_le_one_left (div_nonneg hb hp.le) hw.2
    refine ⟨b/p, (d-w*(b/p))/(1-w), attains hp hb rare.le, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr (hq.trans gap.le)) ww.le
    · apply (div_le_iff₀ ww).mpr
      linarith
    · rw [mul_div_cancel₀ _ ww.ne']
      ring

theorem displayed_share {q w v : ℝ} (h : Compatible (23/100) (1/100) q)
    (mixing : 66/100 = w*q + (1-w)*v) (hw : UnitRate w) (hv : v ≤ 1) :
    w ≤ 391/1100 := by
  have e := origin_share (by norm_num) (by norm_num) (by norm_num) h mixing hw hv
  linarith

/-- Conditional on the three one-sided bounds computed separately.
The probability that those bounds hold is outside this theorem. -/
theorem conservative {p b d r : ℝ} (hi : p ≤ 1) (h : Compatible p b r)
    (lp : 15788/100000 ≤ p) (ub : b ≤ 5897/100000) (ld : 54795/100000 ≤ d)
    (q : ℝ) : 1744/10000 ≤ (q-r) + (d-q) := by
  have e := uniform_gap (by linarith) hi h q (by norm_num) lp ub ld
  linarith

/-- Repeated selection. Disjoint selected groups draw on the same
baseline risk budget if both histories preserve it. -/
theorem two_rounds {p t b r₁ r₂ s : ℝ}
    (hi : p ≤ 1) (ti : t ≤ 1) (hs : 0 ≤ s)
    (partition : b = p*r₁ + (1-p)*(t*r₂ + (1-t)*s)) :
    p*r₁ + (1-p)*t*r₂ ≤ b := by
  have nn := mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg (sub_nonneg.mpr ti) hs)
  linarith only [partition, nn]

/- Any two common latent modes with context-independent mixture weights
give collinear rows in the two-column response table. -/
structure Row where
  a : ℝ
  b : ℝ

def mix (u v : Row) (t : ℝ) : Row :=
  ⟨(1-t)*u.a+t*v.a, (1-t)*u.b+t*v.b⟩

def TwoMode (w c d : Row) : Prop :=
  ∃ u v : Row, ∃ x y z : ℝ, w = mix u v x ∧ c = mix u v y ∧ d = mix u v z

theorem collinear {w c d : Row} (h : TwoMode w c d) :
    c.b * (d.a-w.a) = w.b * (d.a-c.a) + d.b * (c.a-w.a) := by
  obtain ⟨u,v,x,y,z,rfl,rfl,rfl⟩ := h
  simp only [mix]
  ring

/-- Necessary A-risk for WT even when its B-response was never measured. -/
theorem wild_bound {w c d : Row} (h : TwoMode w c d)
    (wb : 0 ≤ w.b) (cb : 0 ≤ c.b) (ord : c.a ≤ d.a)
    (da : d.a ≤ 1) (gap : c.b < d.b) :
    (c.a*d.b-c.b)/(d.b-c.b) ≤ w.a := by
  apply (div_le_iff₀ (sub_pos.mpr gap)).mpr
  nlinarith [collinear h, mul_nonneg wb (sub_nonneg.mpr ord),
    mul_le_mul_of_nonneg_left da cb]

theorem no_binary {a b : ℝ} (hw : a < 709/3250) (hb : 0 ≤ b) :
    ¬ TwoMode ⟨a,b⟩ ⟨23/100,1/100⟩ ⟨1,66/100⟩ := by
  intro h
  have low := wild_bound h hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at low
  linarith

/-- A single real coordinate with nonlinear readout can realise the rows.
This counterexample separates mode count from physical dimension. -/
def scalar (t : ℝ) : Row :=
  if t ≤ 1 then mix ⟨0,0⟩ ⟨23/100,1/100⟩ t
  else mix ⟨23/100,1/100⟩ ⟨1,66/100⟩ (t-1)

theorem scalar_fits :
    scalar 0 = ⟨0,0⟩ ∧ scalar 1 = ⟨23/100,1/100⟩ ∧ scalar 2 = ⟨1,66/100⟩ := by
  norm_num [scalar, mix]

/- Reversible capacity. Every selected input ending inside a fixed gate
must occupy a distinct (gate position, ancillary label) pair. -/
theorem packing {X Y K : Type} [DecidableEq Y] [DecidableEq K]
    (accepted : Finset X) (gate : Finset Y) (labels : Finset K)
    (f : X → Y × K) (inj : Function.Injective f)
    (lands : ∀ x ∈ accepted, (f x).1 ∈ gate ∧ (f x).2 ∈ labels) :
    accepted.card ≤ gate.card * labels.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_product.mpr (lands x hx))
    inj.injOn

theorem sixteen {X Y K : Type} [DecidableEq Y] [DecidableEq K]
    (accepted : Finset X) (gate : Finset Y) (labels : Finset K)
    (f : X → Y × K) (inj : Function.Injective f)
    (lands : ∀ x ∈ accepted, (f x).1 ∈ gate ∧ (f x).2 ∈ labels)
    (n : accepted.card = 1518) (b : gate.card = 100) :
    16 ≤ labels.card := by
  have h := packing accepted gate labels f inj lands
  rw [n,b] at h
  omega

/-- An involutive swap. Start with the auxiliary coordinate zero.
States outside the rectangles are fixed. -/
def swapWord (z : ℕ × ℕ) : ℕ × ℕ :=
  if z.2 = 0 ∧ z.1 < 1518 then (z.1 % 100,z.1 / 100)
  else if z.1 < 100 ∧ z.1+100*z.2 < 1518 then (z.1+100*z.2,0)
  else z

theorem reversible : Function.Involutive swapWord := by
  rintro ⟨i,j⟩
  unfold swapWord
  simp only
  split_ifs <;> simp_all only [Prod.mk.injEq, and_true, not_true_eq_false] <;> omega

theorem closed {z : ℕ × ℕ} (x : z.1 < 10000) (y : z.2 < 16) :
    (swapWord z).1 < 10000 ∧ (swapWord z).2 < 16 := by
  unfold swapWord
  split_ifs <;> omega

theorem accepted_iff (i : ℕ) :
    (i < 2300 ∧ (swapWord (i,0)).1 < 100) ↔ i < 1518 := by
  unfold swapWord
  split_ifs <;> simp only <;> omega

theorem hit_count :
    ((Finset.range 10000).filter (fun i => i < 2300 ∧ (swapWord (i,0)).1 < 100)).card
      = 1518 := by
  have h : (Finset.range 10000).filter
      (fun i => i < 2300 ∧ (swapWord (i,0)).1 < 100) = Finset.range 1518 := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, accepted_iff, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- For each fixed relational state `i`, the map `x ↦ i - x` is a bijection. **READING**: on a
finite group it carries the uniform distribution to itself, so for a uniform phase `x` the
other phase `i - x` is uniform as well. That reading is not part of the statement. -/
def partner {A : Type} [AddCommGroup A] (i : A) : A ≃ A where
  toFun x := i-x
  invFun y := i-y
  left_inv x := by simp
  right_inv y := by simp

end
/-! ## Which incomplete origin tables can still fit the selection bound?

Counts below are observed integers. Testing the inequality at fixed rates is
an arithmetic compatibility check. It is not a test of a population hypothesis.
-/

/-- Let f and s be the known failures and resets in the route of interest.
Of u failures and v resets with unknown origin, assign x and y to this route.
The target fraction (f+x)/(f+s+x+y) must be at most b/p. The coefficients
a and b encode p-b and b in the same integer units. -/
def CanFit (a b f s u v : ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ u ∧ y ≤ v ∧ 0 < f+s+x+y ∧ a*(f+x) ≤ b*(s+y)

/-- With no fixed route size, the most favourable completion adds every
unknown-origin reset and no unknown-origin failure. The positivity premise
excludes the case where this completion has no route members. -/
theorem canFit_iff (a b f s u v : ℕ) (h : 0 < f+s+v) :
    CanFit a b f s u v ↔ a*f ≤ b*(s+v) := by
  constructor
  · rintro ⟨x,y,_,hy,_,e⟩
    exact (Nat.mul_le_mul_left a (Nat.le_add_right f x)).trans
      (e.trans (Nat.mul_le_mul_left b (Nat.add_le_add_left hy s)))
  · intro e
    exact ⟨0,v,by omega,le_rfl,by omega,by simpa using e⟩

/-- If exactly m of the unknown origins are route members, the interval
of additional route failures is sharp at both ends and has no holes. -/
theorem assigned_iff (u v m x : ℕ) :
    (∃ y : ℕ, x ≤ u ∧ y ≤ v ∧ x+y = m) ↔ m-v ≤ x ∧ x ≤ min u m := by
  constructor
  · rintro ⟨y, hx, hy, he⟩
    omega
  · intro hx
    exact ⟨m-x, by omega⟩

theorem assigned_extrema {u v m : ℕ} (h : m ≤ u+v) :
    (∃ y : ℕ, m-v ≤ u ∧ y ≤ v ∧ m-v+y = m) ∧
    (∃ y : ℕ, min u m ≤ u ∧ y ≤ v ∧ min u m+y = m) := by
  constructor <;> rw [assigned_iff] <;> omega

/-- Fixed-size analogue. The minimum possible failure count suffices
because the final denominator is known. Here p and b are integer rates. -/
theorem fixed_size_iff (p b f s u v m : ℕ) (h : m ≤ u+v) (hn : 0 < f+s+m) :
    (∃ x y : ℕ, x ≤ u ∧ y ≤ v ∧ x+y = m ∧ 0 < f+s+x+y ∧
        p*(f+x) ≤ b*(f+s+x+y)) ↔ p*(f+(m-v)) ≤ b*(f+s+m) := by
  constructor
  · rintro ⟨x,y,_,hy,he,_,e⟩
    rw [Nat.add_assoc (f+s), he] at e
    exact (Nat.mul_le_mul_left p (show f+(m-v) ≤ f+x by omega)).trans e
  · intro e
    obtain ⟨y,hx,hy,he⟩ := (assigned_extrema h).1
    exact ⟨m-v,y,hx,hy,he,by omega,by rwa [Nat.add_assoc (f+s), he]⟩

/-- At the nominal 1/23 ceiling, two known failures and at most 35
possible resets already preclude every completion at those point rates. -/
theorem two_known_failures {f s u v : ℕ} (hf : 2 ≤ f) (hs : s+v ≤ 35) :
    ¬ CanFit 22 1 f s u v := by
  rw [canFit_iff _ _ _ _ _ _ (by omega)]
  omega

/-- Suppose only the number of cryptic-origin animals is known. With the
illustrative 67 failures and 35 resets, the exact nominal cut-off is 36
route members. No individual outcomes need to be linked to the route. -/
theorem route_count_iff {n : ℕ} (hn : 0 < n) (ht : n ≤ 102) :
    (∃ x y : ℕ, x ≤ 67 ∧ y ≤ 35 ∧ x+y = n ∧ 23*x ≤ x+y) ↔ n ≤ 36 := by
  have h := fixed_size_iff 23 1 0 0 67 35 n ht (by omega)
  simp only [Nat.zero_add, one_mul] at h
  have he : (∃ x y : ℕ, x ≤ 67 ∧ y ≤ 35 ∧ x+y = n ∧ 23*x ≤ x+y) ↔
      23*(n-35) ≤ n := by
    rw [← h]
    constructor
    · rintro ⟨x, y, hx, hy, e, le⟩
      exact ⟨x, y, hx, hy, e, by omega, le⟩
    · rintro ⟨x, y, hx, hy, e, _, le⟩
      exact ⟨x, y, hx, hy, e, le⟩
  rw [he]
  omega

end Speculative.Regeneration

#print axioms Speculative.Regeneration.exact_interval
#print axioms Speculative.Regeneration.selection_bound
#print axioms Speculative.Regeneration.attains
#print axioms Speculative.Regeneration.tradeoff
#print axioms Speculative.Regeneration.robust_gap
#print axioms Speculative.Regeneration.displayed
#print axioms Speculative.Regeneration.displayed_sharp
#print axioms Speculative.Regeneration.endpoints
#print axioms Speculative.Regeneration.uniform_gap
#print axioms Speculative.Regeneration.origin_share
#print axioms Speculative.Regeneration.origin_share_iff
#print axioms Speculative.Regeneration.displayed_share
#print axioms Speculative.Regeneration.conservative
#print axioms Speculative.Regeneration.two_rounds
#print axioms Speculative.Regeneration.collinear
#print axioms Speculative.Regeneration.wild_bound
#print axioms Speculative.Regeneration.no_binary
#print axioms Speculative.Regeneration.scalar_fits
#print axioms Speculative.Regeneration.packing
#print axioms Speculative.Regeneration.sixteen
#print axioms Speculative.Regeneration.reversible
#print axioms Speculative.Regeneration.closed
#print axioms Speculative.Regeneration.accepted_iff
#print axioms Speculative.Regeneration.hit_count
#print axioms Speculative.Regeneration.canFit_iff
#print axioms Speculative.Regeneration.assigned_iff
#print axioms Speculative.Regeneration.assigned_extrema
#print axioms Speculative.Regeneration.fixed_size_iff
#print axioms Speculative.Regeneration.two_known_failures
#print axioms Speculative.Regeneration.route_count_iff
