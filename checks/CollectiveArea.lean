import Unification.RegistrationHeat.LinkCrofton
import Unification.RegistrationHeat.HorizonCollapse

/-!
# Does averaging two sector counts preserve metric area?

Run from lean/mathlib with `lake env lean ../../checks/CollectiveArea.lean`
after building Unification.RegistrationHeat.{LinkCrofton,HorizonCollapse}.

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

private def bits (x : Fin 3 → ℚ) : Option ℕ := do
  let a ← width (q false x)
  let b ← width (q true x)
  let n := fun s : Bool => if s then b else a
  return crossCount shift (layer n)

-- Each sector by itself satisfies the identity, with widths 13,13,10,24
-- and 37,37,70,24 respectively. Compare the actual combined counts.
private def probes : Option (ℕ × ℕ × ℕ × ℕ) := do
  let x : Fin 3 → ℚ := ![5, 0, 12/5]
  let y : Fin 3 → ℚ := ![5, 0, -12/5]
  return (← bits x, ← bits y, ← bits (x + y), ← bits (x - y))

#guard bits (u + v) == none  -- √50 cannot be a whole number of channels
#guard probes == some (50, 50, 80, 48)
#guard
  match probes with
  | some (a, b, plus, minus) => plus^2 + minus^2 != 2 * a^2 + 2 * b^2
  | none => false

end CollectiveArea
