import Unification.RegistrationHeat.CutRecord
import Unification.RegistrationHeat.LinkCrofton
import Unification.RegistrationHeat.HorizonCollapse

/-!
# Does averaging two sector counts preserve metric area?

Run from lean/mathlib with `lake env lean ../../checks/CollectiveArea.lean`
after building Unification.RegistrationHeat.{CutRecord,LinkCrofton,HorizonCollapse}.

Take one isotropic direction law μ with finite, nonzero first absolute moment.
In each sector apply an invertible diagonal map A to the collective direction.
By linkCount_map and linkCount_isotropic, in units of μ's count on the first
axis, the count at bivector x is ‖Aᵀ x‖₂. Each sector separately admits a
metric (linear_image_links_metric). For a centred base law with covariance I,
the squared normalised count also equals the response variance in that sector.

READING: place one response from each sector at two ports. A reversible
swap exposes each response once to the same front port over two labels.
Average the absolute responses over this pair and over the input law.
This gives equal sector weights without a random choice at either label.
The detector rule is still an input. An expected magnitude is not itself
a count of registrations.

Control for a standard Gaussian base: take *both* independent responses
and sum them with coefficients 1/√2 before taking the absolute value.
The sum is Gaussian with the same covariance 25 I as the mixture, hence
has normalised count 5‖x‖₂. The Gaussian law and either receiver rule are
model choices, not consequences of reversible exchange.
-/

namespace CollectiveArea
open Matrix MeasureTheory Unification.RegistrationCore.LinkCrofton
open Unification.RegistrationCore Unification.RegistrationCore.ExchangeSpace

/- The port index and the carried sector tag are distinct. Ω is the internal
state space of a response and may be infinite. The detector has finite output.
The whole permits arbitrary port contents. Both witnesses below start with
one response from each sector. -/
private def swapPorts := Equiv.swap false true

private def inputs {Ω : Type*} (a c : Ω) (i : Bool) : Bool × Ω :=
  (i, if i then c else a)

section
variable {Ω D : Type*} [Fintype D] [Nonempty D]
  (read : Bool × Ω → D) (a b c : Ω) (h : read (false, a) ≠ read (false, b))
  (initial : Bool → D) (k : ℕ) (energy : Bool × Ω → ℝ)

-- The same energy function applies at both ports.
#check energy_conserved swapPorts energy (inputs a c)
#check (swap_involutive false true (inputs a c) :
  exchange swapPorts (exchange swapPorts (inputs a c)) = inputs a c)

-- A cut retaining both readings can undo the swap at every label.
#check
  let both := fun w : Bool → Bool × Ω => read ∘ w
  let W := (exchangeWhole (S := Bool × Ω) swapPorts).toForwardWhole
  (desc_count_zero_of_recoverable W
    (exchangeWhole_surjective swapPorts) (π := both)
    ⟨(exchange swapPorts).symm, fun w => (exchange swapPorts).symm_apply_apply (both w)⟩
    initial k : (cutCount W (descRecord both) initial).count k = 0)

-- The front-only description overwrites distinct readings with the same
-- one. It ticks after the initial fill, even though the swap brings the
-- original response back on the next step. This is not durable loss.
#check
  let front := fun w : Bool → Bool × Ω => read (w false)
  let W := (exchangeWhole (S := Bool × Ω) swapPorts).toForwardWhole
  ((desc_tick_iff_oneWay W
    (exchangeWhole_surjective swapPorts) front (initial false) k).2
    ⟨inputs a c, inputs b c, h, rfl⟩ :
    0 < (cutCount W (descRecord front) (initial false)).elapsed (k + 1) (k + 2))
end

private def gains (sector : Bool) : Fin 3 → ℚ :=
  if sector then ![7, 1, 5] else ![1, 7, 5]

private def coupling (sector : Bool) := diagonal (gains sector)

/- Check that the same coupling used in the arithmetic below acts on the
argument of the existing Crofton count by transpose. -/
section
variable (s : Bool) (μ : Measure (Fin 3 → ℝ)) (hμ : Isotropic μ) (x : Fin 3 → ℝ)
#check
  let A := (coupling s).map (fun r : ℚ => (r : ℝ))
  let y := Aᵀ *ᵥ x
  ((linkCount_map A μ x).trans (linkCount_isotropic hμ y) :
    linkCount (μ.map (A *ᵥ ·)) x = linkCount μ e₀ * Real.sqrt (y ⬝ᵥ y))
end

private def q (sector : Bool) (x : Fin 3 → ℚ) : ℚ :=
  let v := (coupling sector)ᵀ *ᵥ x
  v ⬝ᵥ v

-- For a centred base law with covariance I the pooled covariance is 25 I.
private def cov (s : Bool) := coupling s * (coupling s)ᵀ
#guard cov false + cov true == (50 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)

-- Check r = ((√a + √b)/2)² exactly. Keep the sign before squaring
-- 4r - a - b = 2√(ab), or the difference of the two roots would pass too.
private def isMeanSquared (a b r : ℚ) : Bool :=
  let d := 4 * r - a - b
  decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ d ^ 2 = 4 * a * b)

-- The sector count already averages over the internal law. Only the tag
-- is needed to choose the appropriate q at each of the two labels.
private def mixture (x : Fin 3 → ℚ) :=
  let w := inputs () ()
  isMeanSquared (q (w false).1 x) (q (exchange swapPorts w false).1 x)

private def sumVariance (x : Fin 3 → ℚ) := (q false x + q true x) / 2

private def u : Fin 3 → ℚ := ![1, 0, 0]
private def v : Fin 3 → ℚ := ![0, 1, 0]

-- A binary detector of the projected magnitude meets the distinction
-- hypothesis h above. The two histories agree at the front for one
-- label, then the original distinction is accessible again.
private def detects (p : Bool × (Fin 3 → ℚ)) : Bool :=
  decide (1 ≤ |(coupling p.1 *ᵥ p.2) ⬝ᵥ u|)

#guard
  let a := inputs u u
  let b := inputs v u
  let step := exchange (S := Bool × (Fin 3 → ℚ)) swapPorts
  let front := fun w => detects (w false)
  front a != front b && front (step a) == front (step b) &&
    front (step (step a)) != front (step (step b))

-- The Gaussian sum passes this test. Passing four probes alone does not
-- imply a metric. The matrix equality above covers arbitrary arguments.
#guard sumVariance u == 25 && sumVariance v == 25 &&
  sumVariance (u + v) + sumVariance (u - v) == 2 * sumVariance u + 2 * sumVariance v

-- A single unequal pair of sides rules out every quadratic form by
-- qform_parallelogram. Every probe is a bivector by cross_surj.
#guard
  let axis : ℚ := 16
  let diag : ℚ := 50
  mixture u axis && mixture v axis && mixture (u + v) diag && mixture (u - v) diag &&
    diag + diag != 2 * axis + 2 * axis
#guard !mixture u 9

/-! ## One-way loss on a common exchange

READING: allocate one binary channel per unit of normalised sector count
on probes with integral counts. The allocation is an input. A receiver
keeps the latest bits from both sectors separately. The total is twice
the equal-weight average, a common factor irrelevant to the identity.

Every cut reads layer zero of the same shift. Channels are labelled by
sector and index within that sector. The four probes below need neither
rounding nor a change of dynamics. -/
open HorizonCollapse

private abbrev Channel := Bool × ℕ
private def shift : Equiv.Perm (Channel × ℤ) :=
  Equiv.prodCongr (Equiv.refl Channel) (Equiv.addRight (1 : ℤ)).symm

private def layer (n : Bool → ℕ) : Finset (Channel × ℤ) :=
  let channels := Finset.univ.biUnion fun s : Bool =>
    (Finset.range (n s)).image (fun i => (s, i))
  channels ×ˢ {0}

section
variable (n : Bool → ℕ) (m : layer n → Bool) (k : ℕ)
  (stream : Channel × ℤ → Bool) (j : Channel)

-- Each channel follows the existing inflow. In particular at layer zero
-- it reads the initial layer k. Two streams differing solely at one
-- selected channel at layer zero agree on the entire cut for every k ≥ 1.
#check
  let W := (exchangeWhole (S := Bool) shift).toForwardWhole
  let lane := fun w : Channel × ℤ → Bool => fun r : ℤ => w (j, r)
  let h : Function.Semiconj lane W.T inflowWhole.T := fun _ => rfl
  ((congrFun (h.iterate_right k stream) 0).trans (inflow_iterate k (lane stream) 0) :
    (W.T^[k] stream) (j, 0) = stream (j, 0 + (k : ℤ)))

-- The coefficient tested below is the actual description count per
-- step after filling, in units of log₂ |Bool| = 1 bit.
#check
  (count_exchange shift (layer n) m k :
    (cutCount (exchangeWhole shift).toForwardWhole (descRecord (restrict (layer n))) m).count
      (k + 1) = k * (crossCount shift (layer n) * Real.logb 2 (Fintype.card Bool)))
end

-- Accept a channel allocation only if it gives the sector form exactly.
private def width (r : ℚ) : Option ℕ := do
  let w := Nat.sqrt r.num.toNat
  guard ((w : ℚ)^2 = r)
  return w

private def allocation (x : Fin 3 → ℚ) : Option (Bool → ℕ) := do
  let a ← width (q false x)
  let b ← width (q true x)
  return fun s => if s then b else a

private def bits (x : Fin 3 → ℚ) : Option ℕ := do
  return crossCount shift (layer (← allocation x))

private def x : Fin 3 → ℚ := ![5, 0, 12/5]
private def y : Fin 3 → ℚ := ![5, 0, -12/5]

-- Each sector by itself satisfies the identity, with widths 13,13,10,24
-- and 37,37,70,24 respectively. Compare the actual combined counts.
private def probes : Option (ℕ × ℕ × ℕ × ℕ) := do
  return (← bits x, ← bits y, ← bits (x + y), ← bits (x - y))

#guard bits (u + v) == none  -- √50 cannot be a whole number of channels
#guard probes == some (50, 50, 80, 48)
private def shortfall : Option ℤ := probes.map fun (a, b, plus, minus) =>
  2 * (a : ℤ)^2 + 2 * (b : ℤ)^2 - (plus : ℤ)^2 - (minus : ℤ)^2

#guard shortfall == some 1296

/-! ## Can a sector tag distinguish the probes?

Sample uniformly from the disjoint union of crossings of two cuts.
Each crossing carries its probe and sector. This weights a probe by its
count. It does not posit a distribution of the bits carried by the links.
The determinant of the 2 × 2 count table tests independence without logs.
-/
open Unification.Landauer

private abbrev Sample (n : Bool → Bool → ℕ) :=
  (d : Bool) × Crossing shift (layer (n d))

private def tags {n : Bool → Bool → ℕ} (p : Sample n) : Bool × Bool :=
  let ((sector, _), _) := p.2.val.val
  (p.1, sector)

section
variable (n : Bool → Bool → ℕ) [Nonempty (Sample n)]
#check
  let law := pushDist (tags (n := n)) ProbDist.uniform
  (sub_eq_zero.trans (eq_comm.trans (condEntropy_eq_iff_indep law)) :
    mutualInfo law = 0 ↔ law = (fstDist law).prod (sndDist law))
end

private def entries (n : Bool → Bool → ℕ) (d s : Bool) : ℤ :=
  (Finset.univ.filter fun p : Sample n => tags p = (d, s)).card

-- Columns (a,b), (c,d) are the two sectors' counts on x+y and x-y.
-- Here these probes are orthogonal in both sector forms. With column
-- lengths r,t, the parallelogram shortfall is (r+t)² minus the squared
-- length of the column sum, i.e. 2(rt - ac - bd). Swap the coordinates
-- of the second column in the two-square identity to isolate the same
-- determinant that tests whether the tag reveals the probe.
section
variable (a b c d : ℝ)
#check (sq_add_sq_mul_sq_add_sq :
  (a^2 + b^2) * (d^2 + c^2) = (a*d - b*c)^2 + (a*c + b*d)^2)
end

-- Check the factorisation
-- shortfall · (rt + ac + bd) = 2(ad - bc)² on the actual crossings.
private def diagnostic (n : Bool → Bool → ℕ) : Option (ℤ × ℤ) := do
  let a := entries n false false
  let b := entries n true false
  let c := entries n false true
  let d := entries n true true
  let r : ℤ := ↑(← width (a^2 + b^2 : ℚ))
  let t : ℤ := ↑(← width (c^2 + d^2 : ℚ))
  let gap := (r+t)^2 - ((a+c)^2 + (b+d)^2)
  let det := a*d - b*c
  guard (0 < r*t + a*c + b*d)
  guard (gap * (r*t + a*c + b*d) = 2 * det^2)
  return (det, gap)

#guard
  (do
    let plus ← allocation (x + y)
    let minus ← allocation (x - y)
    diagnostic (fun d => if d then minus else plus)) == shortfall.map (-1440, ·)

-- Scale the first sector by two for the second. Its share is now 2/3
-- on both probes, even though the row totals differ.
#guard diagnostic (fun d s => (if d then 24 else 10) * (if s then 2 else 1)) == some (0, 0)

/-- Raw crossing counts for PhaseArea. Rows are x+y and x-y, columns
are the two sectors. The control replaces sector two by two copies of
sector one. Both cases count the tags of actual crossing channels. -/
def probeCounts (control : Bool) : Option (Matrix (Fin 2) (Fin 2) ℚ) := do
  let plus ← allocation (x + y)
  let minus ← allocation (x - y)
  let n := fun (d s : Bool) =>
    let row := if d then minus else plus
    if control && s then 2 * row false else row s
  return Matrix.of fun i j => (entries n (i == 1) (j == 1) : ℚ)

/-! ## What is forced by the four counts?

Hold the totals on x, y, x+y, x-y fixed at (h,h,p,m). Keep two sectors,
positive integral widths and orthogonality of x+y and x-y in each sector.
Then a sector with widths (a,b) on the latter two probes has width
√(a²+b²)/2 on each of x,y. Enumerate *all* positive splits of p and m.
Remove only the simultaneous exchange of sector names. No proportionality
or independence condition is imposed. These tests concern the probe plane
and say nothing about which admissible split an interaction selects.
-/
private def halfWidth (a b : ℕ) : Option ℕ := do
  let r := Nat.sqrt (a^2 + b^2)
  guard (r^2 = a^2 + b^2 ∧ r % 2 = 0)
  return r / 2

private def splits (h p m : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun a =>
    (List.range m).filterMap fun b => do
      guard (0 < a ∧ 0 < b)
      let c := p - a
      let d := m - b
      guard (a < c ∨ (a = c ∧ b ≤ d))
      let first ← halfWidth a b
      let second ← halfWidth c d
      guard (first + second = h)
      return (a,b)

-- Each pair gives one sector. Subtraction from (p,m) gives the other.
-- The original nonmetric example also has a unique split.
#guard splits 50 80 48 == [(10,24)]
#guard splits 39 30 72 == [(10,24)]
#guard splits 78 60 144 == [(10,24), (20,48), (30,72)]

end CollectiveArea
