import Unification.CubeFourier
import Unification.FoldTask
import Unification.OscillatorNavierStokes.RelationalViscosity
import Unification.RegistrationHeat.HorizonCollapse
import Unification.RegistrationHeat.KrausBound
import Unification.TwoOscillatorLock

/-!
# Can one interaction retain inequivalent relative phases?

Run from lean/mathlib with `lake env lean ../../checks/PhaseConvention.lean`
after building the imports.

READING. Two systems have four matched modes. Each relative phase is 0
or π (true or false). A contact proposes a half turn in one mode. The
energy below rewards agreement of pairs and, with strength k, the
product of all four relative signs. The interaction, allowed contacts
and supply of initially empty energy carriers are modelling inputs.

The binary stability test requires a strict minimum against every single flip.
This is stronger than staying put under a tie rule and weaker than
stability against collective perturbations. The common rotation section
below tests the latter on a continuous model. Depth counts contacts.
The reversible whole keeps each outgoing carrier. We follow
the distinction after the phase memories merge and test whether
the carrier energy can account for the heat of a thermal process.
-/

namespace PhaseConvention
open Unification.CubeFourier Unification.TimeFromReversibleWhole
open Unification.RegistrationCore.HorizonCollapse

private abbrev Site := Fin 4
private abbrev Phase := Site → Bool

private def flip (i : Site) (x : Phase) : Phase :=
  reflectMask (fun j => decide (i = j)) x

private def sign (x : Phase) (i : Site) : ℤ := if x i then 1 else -1

private def pairs (x : Phase) : ℤ :=
  ∑ i : Site, ∑ j : Site, if i < j then sign x i * sign x j else 0

private def quartet (x : Phase) : ℤ := ∏ i : Site, sign x i

private def energy (k : ℤ) (x : Phase) : ℤ :=
  -(pairs x) - k * quartet x

private def stable (k : ℤ) (x : Phase) : Bool :=
  decide (∀ i : Site, energy k x < energy k (flip i x))

-- A common permutation of the matched modes can move any set of minus
-- signs to any other of the same size. A global half turn exchanges the
-- two signs. The smaller population therefore indexes these classes.
private def classOf (x : Phase) : ℕ :=
  let m := (Finset.univ.filter fun i => x i).card
  min m (4 - m)

/-! ## Which energy terms do the symmetries leave free?

Check the orbits directly, independently of the choice of energy.
The relabellings are a permutation of the four positions and an optional
simultaneous reversal of every relative sign. -/
private def permutations : Finset (Site → Site) :=
  Finset.univ.filter fun p => ∀ i j, p i = p j → i = j

private def orbit (x : Phase) : Finset Phase :=
  permutations.biUnion fun p => {x ∘ p, fun i => !(x (p i))}

#guard permutations.card == 24
#guard ∀ x : Phase, orbit x = Finset.univ.filter fun y => classOf y = classOf x

-- Each row gives the coefficients of (C,J,K) in C - J·pairs - K·quartet
-- for one orbit. The two products certify an inverse over the rationals
-- and reals without sampling values of the three orbit energies.
private def basis : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, -6, -1; 1, 0, 1; 1, 2, -1]

private def inverseTimesEight : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 4, 3; -1, 0, 1; -1, 4, -3]

private def matchesRow (x : Phase) (i : Fin 3) : Bool :=
  classOf x == i.val && basis i 0 == 1 &&
    basis i 1 == -(pairs x) && basis i 2 == -(quartet x)

#guard ∀ x : Phase, ∃ i : Fin 3, matchesRow x i = true
#guard ∀ i : Fin 3, ∃ x : Phase, classOf x = i.val
#guard basis * inverseTimesEight == (8 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)
#guard inverseTimesEight * basis == (8 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)

-- Under one-site proposals the only neighbouring classes are 0–1–2.
-- Thus the cost to leave class 2 is 2(K-J), and from 0 it is 2(K+3J).
#guard ∀ x : Phase, (Finset.univ.image fun i => classOf (flip i x)) =
  if classOf x = 1 then ({0, 2} : Finset ℕ) else {1}

/-! ## When does the mean response retain the second minimum?

Extra assumption for this check only. Each relative sign is reported
independently, correctly with probability (1+ρ)/2. Average the reported
energy before comparing neighbours. This changes the receiver's energy
table, not the physical gate below. No independence of the phases is
assumed. This is not a transition rate for random flips.
-/
section
variable (ρ : ℝ) (x : Phase) (S : Finset Site)
#check (T_chi ρ S x : T ρ (chi S) x = ρ ^ S.card * chi S x)
end

-- Evaluate the full CubeFourier kernel on rational inputs. Compare
-- against the two terms attenuated by their respective orders.
private def meanEnergy (ρ : ℚ) (x : Phase) : ℚ :=
  ∑ y : Phase, (∏ i : Site, if x i = y i then (1+ρ)/2 else (1-ρ)/2) * energy 2 y

private def meanLocks (ρ : ℚ) :=
  let e := meanEnergy ρ
  (Finset.univ.filter fun x : Phase => ∀ i, e x < e (flip i x)).image classOf

-- J = 1, K = 2. At ρ > 0 the balanced minimum requires 2ρ² > 1.
#guard ([0, 7/10, 3/4, 1] : List ℚ).all fun ρ =>
  decide (∀ x : Phase, meanEnergy ρ x =
    -(ρ^2 * (pairs x : ℚ)) - 2 * ρ^4 * (quartet x : ℚ))
#guard meanLocks 0 == ∅ && meanLocks (7/10) == {0}
#guard meanLocks (3/4) == {0, 2} && meanLocks 1 == {0, 2}

-- A common reversal with the same marginal error probability leaves
-- every energy unchanged. Marginal accuracy alone gives no threshold.
#guard ∀ x : Phase, energy 2 (reflectMask (fun _ => true) x) = energy 2 x

/-! ## Contacts with J = 1 and C = 0 -/
private def locks (k : ℤ) := Finset.univ.filter fun x : Phase => stable k x = true
private def classes (k : ℤ) := (locks k).image classOf

#guard (locks 0).card == 2 && classes 0 == {0}
#guard (locks 1).card == 2 && classes 1 == {0}
#guard (locks 2).card == 8 && classes 2 == {0, 2}
#guard ∀ x : Phase, stable 2 x → energy 2 x = (if classOf x = 0 then -8 else 0)

-- A carrier can take the largest single flip cost for k = 0, 1, 2.
-- Permit a nonzero transfer only within the carrier's capacity. Keeping the
-- outgoing carrier makes the very same gate undo the contact.
private abbrev Carrier := Fin 11
private def transfer (E : Phase → ℤ) (i : Site) (p : Phase × Carrier) : Phase × Carrier :=
  let y := flip i p.1
  let next := (p.2.val : ℤ) + E p.1 - E y
  if next ≠ (p.2.val : ℤ) ∧ 0 ≤ next ∧ next ≤ 10 then
    (y, Fin.ofNat 11 next.toNat)
  else p

private def gate (k : ℤ) := transfer (energy k)

private def conserved (k : ℤ) (i : Site) (p : Phase × Carrier) : Bool :=
  let q := gate k i p
  decide (gate k i q = p ∧ energy k q.1 + q.2.val = energy k p.1 + p.2.val)

#guard [0, 1, 2].all fun k => decide (∀ i p, conserved k i p = true)

/-! ## Does the binary contact determine a continuous phase law?

Hold the three other signs fixed. Let θ be the relative phase at
the proposed site, with true at 0 and false at π. Replacing the
site's sign by cos θ gives an energy slice C − H cos θ. C is constant
on the slice. The local field H is the sum of the three other signs
plus k times their product.

Consider also an extra energy L sin² θ. This term vanishes on every
binary input, and is invariant under reflection and a half turn. Use
negative gradient motion with unit mobility for this comparison only.
The reversible gate above takes a discrete proposal. It does not
assume a gradient flow or supply a perturbation away from rest.
-/
private def field (k : ℤ) (x : Phase) (i : Site) : ℤ :=
  let others := Finset.univ.erase i
  (∑ j ∈ others, sign x j) + k * ∏ j ∈ others, sign x j

private noncomputable def potential (H L θ : ℝ) : ℝ :=
  -H * Real.cos θ + L * Real.sin θ ^ 2

private noncomputable def rate (H L θ : ℝ) : ℝ :=
  -(H + 2 * L * Real.cos θ) * Real.sin θ

section
variable (H L θ : ℝ) (hne : H ≠ 0) (hbin : Real.sin θ = 0)

#check (show HasDerivAt (potential H L) (-rate H L θ) θ from by
  unfold potential rate
  convert ((Real.hasDerivAt_cos θ).const_mul (-H)).add
    (((Real.hasDerivAt_sin θ).pow 2).const_mul L) using 1
  ring)

-- The cost of the proposed half turn is independent of L.
#check (show potential H L (θ + Real.pi) - potential H L θ = 2 * H * Real.cos θ from by
  simp only [potential, Real.cos_add_pi, Real.sin_add_pi]
  ring)

-- Without the extra term this is the zero-detuning Adler rate.
-- Nonzero H forces a stationary phase to have cosine ±1.
#check (show rate H 0 θ = Unification.WeakEntrainment.adlerRate 0 H θ from by
  simp [rate, Unification.WeakEntrainment.adlerRate])
#check (show rate H 0 θ = 0 ↔ Real.cos θ = 1 ∨ Real.cos θ = -1 from by
  simp [rate, hne, Real.sin_eq_zero_iff_cos_eq])

-- Every binary point has zero instantaneous velocity for either law.
-- Its linearised rate changes by −2L even though its energy is unchanged.
#check (show potential H L θ = potential H 0 θ ∧ rate H L θ = 0 from by
  simp [potential, rate, hbin])
#check (show HasDerivAt (rate H L) (-(H * Real.cos θ + 2 * L)) θ from by
  have hc : Real.cos θ ^ 2 = 1 := by
    simpa [hbin] using Real.sin_sq_add_cos_sq θ
  unfold rate
  convert ((((Real.hasDerivAt_cos θ).const_mul (2 * L)).const_add H).neg).mul
    (Real.hasDerivAt_sin θ) using 1
  simp only [hbin, Pi.neg_apply]
  linear_combination 2 * L * hc)

-- An extra reading at a quarter turn identifies the missing term.
-- Subtracting the endpoint mean cancels the slice constant C.
#check (show potential H L (Real.pi / 2) -
    (potential H L 0 + potential H L Real.pi) / 2 = L from by
  simp [potential])

-- Detuning can allow a stationary phase without a binary reading.
-- At either binary endpoint the detuned rate is exactly the detuning.
variable (Δ K : ℝ)
#check (Unification.TwoOscillatorLock.adler_fixed_point_iff Δ K :
  (∃ φ, Unification.WeakEntrainment.adlerRate Δ (2*K) φ = 0) ↔ |Δ| ≤ 2 * |K|)
#check (show Unification.WeakEntrainment.adlerRate Δ (2*K) θ = Δ from by
  simp [Unification.WeakEntrainment.adlerRate, hbin])
end

-- Match each integer sign to the continuous slice.
section
variable (x : Phase) (i : Site)
#check
  let θ := if x i then (0 : ℝ) else Real.pi
  (show Real.sin θ = 0 ∧ Real.cos θ = (sign x i : ℝ) from by
    by_cases h : x i <;> simp [θ, sign, h])
end

-- Positive restoring coefficient means a negative linearised rate.
private def restoring (k L : ℤ) (x : Phase) (i : Site) : ℤ :=
  field k x i * sign x i + 2 * L

#guard [0, 1, 2].all fun k => decide (∀ x i,
  energy k (flip i x) - energy k x = 2 * restoring k 0 x i)

-- At k = 2 the field has magnitude 1 or 5. The local energy drop
-- on accepting a flip is the transfer to the fresh carrier.
#guard ∀ x i, (field 2 x i).natAbs ∈ ([1, 5] : List ℕ)
#guard ∀ x i, (gate 2 i (x, 0)).2.val = (-2 * restoring 2 0 x i).toNat

private def restoringAtAllSites (L : ℤ) :=
  Finset.univ.filter fun x : Phase => ∀ i, 0 < restoring 2 L x i

#guard restoringAtAllSites 0 == locks 2
#guard (restoringAtAllSites 0).card == 8
#guard (restoringAtAllSites 3).card == 16
#guard (restoringAtAllSites (-3)).card == 0

-- A concrete disagreement. For a lone minus sign, proposing that site
-- releases ten units in the binary gate. An infinitesimal displacement
-- there has linearised growth rate +5 at L = 0 and −1 at L = 3.
#guard
  let x : Phase := ![false, true, true, true]
  (gate 2 0 (x, 0)).2.val == 10 && -restoring 2 0 x 0 == 5 && -restoring 2 3 x 0 == -1

-- At L = 3 a point between the endpoints lies above the starting
-- energy, despite the lower energy at the other end. This is a
-- stationary point of the same continuous rate.
#check
  let b := Real.arccos (-5/6)
  (show 0 < b ∧ b < Real.pi ∧ rate 5 3 b = 0 ∧
      potential 5 3 b - potential 5 3 Real.pi = 1/12 from by
    have hc : Real.cos b = -5/6 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs := Real.sin_sq_add_cos_sq b
    rw [hc] at hs
    refine ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num), ?_, ?_⟩
    · norm_num [rate, hc]
    · simp only [potential, hc, Real.cos_pi, Real.sin_pi]
      linarith)

/-! ## A common rotation and a collective displacement

Ask for a continuous energy unchanged by adding one angle to all
four relative phases. Restrict its terms to cosines with coefficients
−1, 0, 1 on each mode. A common shift cancels when the coefficients
sum to zero. Apart from a constant there are six pair differences
and three ways to compare the sums of two pairs, up to overall sign.
Equal weights within each family impose permutation symmetry.

Use coordinates x = (a+b-c-d)/2, y = (a+c-b-d)/2, z = (a+d-b-c)/2
for the phases a, b, c, d modulo common shifts of the real lifts.
The axes compare pairs of pairs. These are three relative coordinates
for this example. No identification with physical space is assumed.
-/
section
open Unification.OscillatorNavierStokes

private def directions : Fin 9 → Fin 3 → ℤ :=
  ![![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1], ![0,1,1], ![0,1,-1],
    ![2,0,0], ![0,2,0], ![0,0,2]]

-- Twice the coefficients of a, b, c, d in the channel argument.
private def twiceCoeffs (i : Fin 9) : Site → ℤ :=
  let r := directions i
  ![r 0 + r 1 + r 2, r 0 - r 1 - r 2, r 1 - r 0 - r 2, r 2 - r 0 - r 1]

private def harmonics : Finset (Site → ℤ) :=
  let choices := Finset.univ.image fun f : Site → Fin 3 => fun j => 2 * ((f j).val : ℤ) - 2
  choices.filter fun w => w ≠ 0 ∧ ∑ j, w j = 0

#guard harmonics.card == 18
#guard harmonics = Finset.univ.biUnion fun i => {twiceCoeffs i, -twiceCoeffs i}

-- At binary phases the cosine is the product of participating signs.
-- For each family, remove the constant from 1 − cos and check that
-- the remaining terms reproduce exactly the earlier energy basis.
private def atCorner (x : Phase) (i : Fin 9) : ℤ :=
  ∏ j : Site, if twiceCoeffs i j = 0 then 1 else sign x j

#guard ∀ x : Phase,
  (∑ i : Fin 9, if i.val < 6 then atCorner x i else 0) = pairs x ∧
  (∀ i : Fin 9, 6 ≤ i.val → atCorner x i = quartet x)

/-- The six pair and three quartet terms in relative coordinates.
Use f(t) = 1 − cos(t) for the energy and other kernels for its scaling limits. -/
noncomputable def stencil (k : ℝ) (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f (x+y) + f (x-y) + f (x+z) + f (x-z) + f (y+z) + f (y-z) +
  k/3 * (f (2*x) + f (2*y) + f (2*z))

/-- Relative energy measured from alignment for unit pair strength.
The parameter k is the ratio of quartet strength to pair strength. -/
noncomputable def relativeEnergy (k : ℝ) := stencil k (fun t => 1 - Real.cos t)
private noncomputable def disp (i : Fin 9) : Disp := fun j => (directions i j : ℝ)
private noncomputable def weight (k : ℝ) (i : Fin 9) : ℝ := if i.val < 6 then 1 else k/3

-- Same amplitude formula as the relative-motion channels. Here the
-- sum is a phase energy with additive offset 6+k. Units, wavevector
-- and dynamics of a fluid are not supplied by this identity.
variable (k x y z u : ℝ) (hk : 0 ≤ k)
#guard_msgs (drop info) in
#check (show (∑ i : Fin 9, Complex.normSq
    (channelAmp (fun _ => weight k i) ![x,y,z] (disp i))) = relativeEnergy k x y z from by
  have hw (i : Fin 9) : 0 ≤ weight k i := by unfold weight; split <;> positivity
  have he (i : Fin 9) := normSq_channelAmp (c := fun _ => weight k i)
    (r := disp i) (hw i) ![x,y,z]
  simp only [he]
  simp [Fin.sum_univ_succ, weight, phase, disp, directions, relativeEnergy, stencil, sub_eq_add_neg]
  ring)

-- The quadratic term at alignment is isotropic. The existing channel
-- bounds control the remainder for each of the nine arguments.
#guard_msgs (drop info) in
#check (show stencil k (fun t => t^2/2) x y z =
    (2 + 2*k/3) * (x^2 + y^2 + z^2) from by unfold stencil; ring)
#check And.intro (quartic_le_one_sub_cos u) (one_sub_cos_le u)

-- Check the coordinates against the original four phases.
variable (a b c d : ℝ)
#guard_msgs (drop info) in
#check
  let X := (a+b-c-d)/2
  let Y := (a+c-b-d)/2
  let Z := (a+d-b-c)/2
  (show (X+Y, X-Y, X+Z, X-Z, Y+Z, Y-Z, 2*X, 2*Y, 2*Z) =
    (a-d, b-c, a-c, b-d, a-b, c-d, a+b-c-d, a+c-b-d, a+d-b-c) from by
    dsimp [X, Y, Z]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)

-- Balanced start (π,π,0,0). Move one of the first pair by 2u,
-- then compare a different trial moving the pair together by u.
#guard_msgs (drop info) in
#check (show relativeEnergy k (Real.pi+u) u u - relativeEnergy k Real.pi 0 0 =
    (k-1) * (1-Real.cos (2*u)) from by
  simp [relativeEnergy, stencil, two_mul, Real.cos_add, Real.sin_add]
  ring)

#guard_msgs (drop info) in
#check (show relativeEnergy k (Real.pi+u) 0 0 - relativeEnergy k Real.pi 0 0 =
    2/3 * (1-Real.cos u) * (k * (1+Real.cos u) - 6) from by
  simp [relativeEnergy, stencil, two_mul, Real.cos_add, Real.sin_add]
  linear_combination (k/3) * (Real.sin_sq_add_cos_sq u))

-- For 0 ≤ k ≤ 3 every nontrivial displacement along this path lowers the energy.
-- At k = 3 the change is −2(1−cos u)². Curvature alone would miss this.
variable (hsmall : k ≤ 3) (hu : Real.cos u < 1)
#guard_msgs (drop info) in
#check (show 2/3 * (1-Real.cos u) * (k * (1+Real.cos u) - 6) < 0 from by
  have he : k * (1+Real.cos u) < 6 := calc
    _ ≤ 3 * (1+Real.cos u) := mul_le_mul_of_nonneg_right hsmall (by linarith [Real.neg_one_le_cos u])
    _ < 6 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hu)) (sub_neg.mpr he))

-- For k > 3 test all directions using the following factorisation.
-- A, B and C stand for 1−cos of the three coordinate displacements.
private noncomputable def excess (k A B C : ℝ) : ℝ :=
  (2/3) * A * (k*(2-A)-6) + 2*A*(B+C) +
  B * (2*k/3*(2-B)-C) + C * (2*k/3*(2-C)-B)

#guard_msgs (drop info) in
#check (show relativeEnergy k (Real.pi+x) y z - relativeEnergy k Real.pi 0 0 =
    excess k (1-Real.cos x) (1-Real.cos y) (1-Real.cos z) from by
  simp [relativeEnergy, stencil, excess, two_mul, Real.cos_add, Real.cos_sub, Real.sin_add]
  linear_combination (k/3) * (Real.sin_sq_add_cos_sq x) +
    (k/3) * (Real.sin_sq_add_cos_sq y) + (k/3) * (Real.sin_sq_add_cos_sq z))

-- When k > 3 these strict coefficient conditions hold at the origin
-- and persist nearby by continuity. Any nonzero small displacement
-- modulo the common rotation makes at least one of A, B, C positive.
variable (A B C : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
  (h1 : 6 < k * (2-A)) (h2 : C < 2*k/3*(2-B)) (h3 : B < 2*k/3*(2-C))
  (moved : 0 < A ∨ 0 < B ∨ 0 < C)
#guard_msgs (drop info) in
#check (show 0 < excess k A B C from by
  have _hp := sub_pos.mpr h1
  have _hq := sub_pos.mpr h2
  have _hr := sub_pos.mpr h3
  unfold excess
  rcases moved with h | h | h <;> positivity)

end

-- The earlier routing experiment defines locks by single flips at
-- k = 2. That balanced outcome fails the collective test above.
-- Raising k alone to 4 would require fourteen units for one proposal.
-- Use pair strength 1/2 and quartet strength 2 instead. Scaling the
-- k = 4 energy by 1/2 leaves every strict minimum in place.
private def scaledEnergy (x : Phase) : ℤ := energy 4 x / 2

#guard
  let x : Phase := ![false, true, true, true]
  energy 4 x - energy 4 (flip 0 x) == 14 && decide (gate 4 0 (x, 0) = (x, 0))

#guard ∀ x, 2 * scaledEnergy x = energy 4 x ∧ stable 4 x = stable 2 x
#guard ∀ i p, let q := transfer scaledEnergy i p
  transfer scaledEnergy i q = p ∧ scaledEnergy q.1 + q.2.val = scaledEnergy p.1 + p.2.val

-- At a fresh contact all phase outputs, hence both classes and the
-- PhaseArea routing tables, agree with k = 2. Transfer sizes change.
#guard ∀ i x, let out := transfer scaledEnergy i (x, 0)
  out.1 = (gate 2 i (x, 0)).1 ∧ out.2.val =
    if classOf x = 1 then (if classOf out.1 = 0 then 7 else 3) else 0

-- PhaseScaling compares two laws at the same quadratic coefficient.
-- Use (pair strength, quartet strength) = (1,2) and (1/2,7/2).
-- Adding 13 before division makes the aligned energy zero and all
-- readings integral. The offset cancels in each energy transfer.
private def matchedEnergy (x : Phase) : ℤ := (energy 7 x + 13) / 2

#guard ∀ x, 2 * matchedEnergy x = energy 7 x + 13 ∧ stable 7 x = stable 2 x
#guard ∀ i p, let q := transfer matchedEnergy i p
  transfer matchedEnergy i q = p ∧ matchedEnergy q.1 + q.2.val = matchedEnergy p.1 + p.2.val

#guard ∀ i x,
  let first := gate 2 i (x, 0)
  let second := transfer matchedEnergy i (x, 0)
  first.1 = second.1 ∧ (first.2.val, second.2.val) =
    if classOf x ≠ 1 then (0, 0) else
    if classOf first.1 = 0 then (10, 10) else (2, 6)

-- Contact order comes from a reversible shift. The cut keeps only the
-- phase pattern. Each incoming carrier starts empty and is used once.
private def receiver (k : ℤ) : FiniteCut (ℤ → Site) Site Phase :=
  ⟨fun w => w 0, fun x i => (gate k i (x, 0)).1⟩

private def stays (k : ℤ) (x : Phase) : Bool :=
  decide (∀ i, (receiver k).u x i = x)

#guard ∀ x : Phase, stable 2 x = stays 2 x
#guard ∀ x : Phase, stable 0 x = stays 0 x

-- At the boundary, a balanced pattern stays put but a flip costs zero.
private def balanced : Phase := ![false, false, true, true]
#guard stays 1 balanced && !stable 1 balanced

-- Same rule, same seed. The first proposed site selects between stable
-- classes with different energies, so a change of names cannot identify them.
private def seed : Phase := ![false, true, true, true]
private def afterContact (i : Site) :=
  recordAtF inflowWhole (receiver 2) seed 1 (fun _ => i)

#guard !stable 2 seed && (Finset.univ.image afterContact).image classOf == {0, 2}
#guard ∀ i : Site, stable 2 (afterContact i)
#guard afterContact 0 = (fun _ => true) ∧ afterContact 1 = balanced

/-- All relabellings of the one-against-three seed for PhaseArea. -/
def phaseSeeds : Finset (Fin 4 → Bool) := orbit seed

/-- Report the stable class after the first contact at k = 2.
An unsettled pattern or an unrecognised class gets no tag. -/
def firstLock (x : Fin 4 → Bool) (i : Fin 4) : Option (Fin 2) := do
  let y := (receiver 2).u x i
  guard (stable 2 y)
  match classOf y with
  | 0 => return 0
  | 2 => return 1
  | _ => none

/-! ## Which direction comparisons can prepare for a later contact?

Use two signs for directions along a fold. A shared convention allows
simultaneous exchange of their names. Retaining the first sign with
the comparison is reversible. Reading only the comparison identifies
exactly the pairs related by a common exchange of names.

This models two samples of a distinction. It does not stipulate that
the next fold must use this operation or that comparison is a lock.
-/
private def relative (p : Bool × Bool) : Bool × Bool := (p.1, p.1 ^^ p.2)

#guard ∀ p, relative (relative p) = p
#guard ∀ p q, (relative p).2 = (relative q).2 ↔ q = p ∨ q = (!p.1, !p.2)

-- If each sample may be renamed separately, every pair can be
-- carried into every other. No nonconstant comparison survives.
#guard ∀ p q : Bool × Bool, ∃ a b : Bool, (p.1 ^^ a, p.2 ^^ b) = q

/-! ## One source, different physical descriptions

As a model of *available* distinctions, allow countably many matched
modes with relative phases 0 or π. These can be specified independently.
The mode indices and binary sampling are modelling inputs. We do not
derive this representation of the substrate from an absence of rules.

Compare mode zero with n others. Even with the sign at zero fixed
to false, all 2^n records occur. The empty record has one possible
value and carries zero bits. This is a count of distinctions available
at a cut, separate from the number of modes or any durable storage.
-/
private abbrev Modes := ℕ → Bool
private def relations (s : Modes) : ℕ → Bool := fun i => s 0 ^^ s (i+1)
private def sample (n : ℕ) (s : Modes) : Fin n → Bool := s ∘ Fin.val

section
variable (n : ℕ)
#check
  let anchor := fun r : Modes => fun i : ℕ => Nat.casesOn i false r
  let sectionAtZero : Function.RightInverse anchor relations :=
    fun r => funext fun i => by simp [relations, anchor]
  ((Fin.val_injective (n := n)).surjective_comp_right.comp sectionAtZero.surjective :
    Function.Surjective (sample n ∘ relations))
#check (show Fintype.card (Fin n → Bool) = 2^n from by simp)
end

-- Two descriptions of the first four signs. A reads 01 and 02,
-- B reads 02 and 03. Their common comparison must agree. Only pairs
-- satisfying this condition can be passed to the combined update.
private abbrev View := Bool × Bool
private def viewA (x : Phase) : View := (x 0 ^^ x 1, x 0 ^^ x 2)
private def viewB (x : Phase) : View := (x 0 ^^ x 2, x 0 ^^ x 3)
private abbrev Joined := {p : View × View // p.1.2 = p.2.1}
private def joinViews (x : Phase) : Joined := ⟨(viewA x, viewB x), rfl⟩
private def representative (z : Joined) : Phase :=
  ![false, z.val.1.1, z.val.1.2, z.val.2.2]

-- The count of modes does not change when a description gains
-- a distinction. Reading 12 after 01 and 02 is redundant.
#guard ∀ z : Joined, joinViews (representative z) = z
#guard Fintype.card (View × View) == 16 && Fintype.card Joined == 8
#guard (Finset.univ.image viewA).card == 4 && (Finset.univ.image viewB).card == 4
#guard (Finset.univ.image fun x : Phase => (viewA x, x 1 ^^ x 2)).card == 4
#guard ∀ x y, joinViews x = joinViews y ↔ y = x ∨ y = fun i => !(x i)

-- Direct translation in either direction fails. Moreover a proposal
-- at site zero can give two different next A readings from the same
-- A reading. The corresponding obstruction holds for B.
private def ambiguous (a b : Phase → View) : Bool :=
  let x : Phase := fun _ => false
  let next := fun y => a ((receiver 2).u y 0)
  decide (∃ y, a x = a y ∧ b x ≠ b y ∧ next x ≠ next y)

#guard ambiguous viewA viewB && ambiguous viewB viewA

-- Even knowing the proposed site, neither local reading settles
-- whether any energy will leave. Both outcomes occur at every reading.
private def canTransfer (view : Phase → View) (i : Site) :=
  Finset.univ.image fun x : Phase => (view x, (gate 2 i (x, 0)).2 != 0)

#guard ∀ i, canTransfer viewA i = Finset.univ ∧ canTransfer viewB i = Finset.univ

-- With the two views combined we can choose either global orientation.
-- The resulting update agrees with observing the actual contact,
-- including the outgoing carrier. The four-mode contact reads only
-- this finite sample of the source. It assumes a fresh empty carrier.
private def observe (p : Phase × Carrier) := (joinViews p.1, p.2)
private def predict (z : Joined) (i : Site) : Joined × Carrier :=
  observe (gate 2 i (representative z, 0))

#guard ∀ x i, predict (joinViews x) i = observe (gate 2 i (x, 0))

section
variable (s : Modes)
#check (show (joinViews (sample 4 s)).val =
    ((relations s 0, relations s 1), (relations s 1, relations s 2)) from rfl)
end

/-! ## How much information does a particular prediction require?

Allow any subset of the six pair comparisons on the four signs.
The receiver observes once, then must predict the stable class after
a single k = 2 contact at any site revealed later. It need not recover
an absolute orientation or predict later site proposals.

The FoldTask contract allows an arbitrary decoder on the record.
For these deterministic answers, a shared record works exactly when
all inputs that produce it have the same four answers.
-/
private abbrev Edge := Fin 6
private def endpoints : Edge → Site × Site :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

private def comparisons (x : Phase) : Finset Edge :=
  Finset.univ.filter fun e => (relative (x (endpoints e).1, x (endpoints e).2)).2

private def profile (x : Phase) := firstLock x

section
variable (xs : Finset Phase) (links : Finset Edge) (C : Type)
#check FoldTask.shared (fun x : ↥xs => comparisons x.val ∩ links)
  (fun x i a => a = profile x.val i)
#check FoldTask.capacity (fun (x : ↥xs) i a => a = profile x.val i) C
end

-- The prediction at a known site has two possible results. A profile
-- answers all four possible questions before the site is known.
#guard ∀ i : Site, (Finset.univ.image fun x : Phase => profile x i).card = 2

-- In the full domain all contacts settle. All six comparisons recover
-- a phase up to a global reversal. The task only needs six profiles.
#guard ∀ x : Phase, ∀ i : Site, (profile x i).isSome
#guard ∀ x y, comparisons x = comparisons y ↔ y = x ∨ y = fun i => !(x i)
#guard (Finset.univ.image comparisons).card == 8
#guard (Finset.univ.image profile).card == 6
#guard (phaseSeeds.image profile).card == 4

-- Collect the sets of edges that could distinguish conflicting answers.
-- A receiver succeeds exactly when its chosen links hit each such set.
private def conflicts (xs : Finset Phase) : Finset (Finset Edge) :=
  let rows := xs.image fun x => (comparisons x, profile x)
  ((rows ×ˢ rows).filter fun r => r.1.2 ≠ r.2.2).image fun r =>
    (r.1.1 \ r.2.1) ∪ (r.2.1 \ r.1.1)

private def sufficient (xs : Finset Phase) : Finset (Finset Edge) :=
  let cuts := conflicts xs
  Finset.univ.filter fun links => ∀ cut ∈ cuts, (links ∩ cut).Nonempty

private def bySize (xs : Finset Phase) : List ℕ :=
  let good := sufficient xs
  (List.range 7).map fun n => (good.filter fun links => links.card = n).card

-- Count sufficient subsets of each size 0 through 6. A prior restriction
-- to one-against-three seeds lowers the minimum from three links to two.
-- At that minimum the choice still matters. For example, 01 and 02
-- work on those seeds, while 01 and 23 leave an ambiguity.
#guard
  let good := sufficient phaseSeeds
  decide ({0, 1} ∈ good ∧ {0, 5} ∉ good)
#guard bySize phaseSeeds == [0, 0, 12, 20, 15, 6, 1]
#guard bySize Finset.univ == [0, 0, 0, 16, 15, 6, 1]

-- Two different inputs to the local gate give the same visible output.
-- This alone does not establish a tick from a fixed starting memory.
#guard (receiver 2).u seed 1 = (receiver 2).u balanced 1
#guard (gate 2 1 (seed, 0)).2 == 2 && (gate 2 1 (balanced, 0)).2 == 0

-- A reachable merge under pair interactions alone. The same balanced
-- start locks on contact two or three according to the incoming order.
-- Both streams present site zero on the third contact.
private def early (r : ℤ) : Site := if r = 0 then 1 else 0
private def late (r : ℤ) : Site := if r = 0 ∨ r = 1 then 1 else 0
private def memory := recordAtF inflowWhole (receiver 0) balanced

#guard !stable 0 balanced && !stable 0 (memory 1 early) && !stable 0 (memory 1 late)
#guard stable 0 (memory 2 early) && !stable 0 (memory 2 late) && stable 0 (memory 3 late)
#guard memory 2 early ≠ memory 2 late ∧ memory 3 early = memory 3 late
#guard (gate 0 0 (memory 2 early, 0)).2 == 0 && (gate 0 0 (memory 2 late, 0)).2 == 6

open Unification.RegistrationCore
#check
  let compat := fun w : ℤ → Site =>
    mem_compatibleMem inflowWhole (receiver 0) balanced 2 0 (memory 2 w)
  let ha := (compat early).2 ⟨early, rfl, rfl⟩
  let hb := (compat late).2 ⟨late, rfl, rfl⟩
  let ne : memory 2 early ≠ memory 2 late := by decide
  let eq : (receiver 0).u (memory 2 early) 0 = (receiver 0).u (memory 2 late) 0 := by decide
  ((tick_iff_collapse inflowWhole (receiver 0) balanced 2).2
    ⟨0, ⟨early, rfl⟩, fun inj => ne (inj ha hb eq)⟩ :
    0 < (cutCount inflowWhole (receiver 0) balanced).elapsed 2 3)

/-! ## Keep the outgoing carriers in the whole

For each contact, swap each empty-carrier input with its gate output.
A nontrivial output has positive carrier energy. This defines a permutation
on the entire local state type. Only its action on empty inputs must agree
with the receiver. Other inputs need not implement the original gate.
-/
private def contact (k : ℤ) (i : Site) : Equiv.Perm (Phase × Carrier) :=
  (List.ofFn fun n : Fin 16 =>
    let x := fun j : Site => n.val.testBit j.val
    Equiv.swap (x, (0 : Carrier)) (gate k i (x, 0))).prod

#guard [0, 1, 2].all fun k => decide (∀ i x, contact k i (x, 0) = gate k i (x, 0))
#guard [0, 1, 2].all fun k => decide (∀ i p, let q := contact k i p
  energy k p.1 + p.2.val = energy k q.1 + q.2.val)

private abbrev Bank := ℤ → Carrier
private abbrev Whole := (ℤ → Site) × Phase × Bank

-- Expose layer zero, perform one reversible contact, put the layer
-- back and shift. Every outgoing carrier continues toward negative layers.
private def onBank (k : ℤ) (i : Site) : Equiv.Perm (Phase × Bank) :=
  let split := (Equiv.prodCongr (Equiv.refl Phase)
    (Equiv.piSplitAt (0 : ℤ) (fun _ => Carrier))).trans (Equiv.prodAssoc _ _ _).symm
  split.trans <| (Equiv.prodCongr (contact k i) (Equiv.refl _)).trans <|
    split.symm.trans (Equiv.prodCongr (Equiv.refl Phase) inflow)

private def coupled (k : ℤ) : ReversibleWhole Whole :=
  ⟨Equiv.prodShear inflow fun w => onBank k (w 0)⟩

private def start (w : ℤ → Site) : Whole := (w, balanced, fun _ => 0)
private def run (w : ℤ → Site) (t : ℕ) : Whole :=
  (coupled 0).T^[t] (start w)

-- A difference in the incoming site at layer one suffices to tell
-- the two whole histories apart at every label.
section
variable (t : ℕ)
#check
  let different : start early ≠ start late :=
    fun h => (show early 1 ≠ late 1 by decide) (congrArg (fun z : Whole => z.1 1) h)
  (erased_history_distinguished_in_whole_inj (coupled 0).toInjectiveWhole t different :
    run early t ≠ run late t)
end

#guard [early, late].all fun w => [0,1,2,3].all fun t => decide ((run w t).2.1 = memory t w)

-- After the reachable merge, the last two transfers are in opposite
-- order. Reading their total energy alone cannot reconstruct the order.
private def outgoing (w : ℤ → Site) : List Carrier :=
  [-1, -2, -3].map (run w 3).2.2
#guard outgoing early == [0, 6, 2] && outgoing late == [6, 0, 2]

-- Follow the outgoing streams under free transport from the merge.
-- At this point both phases are all true. Further contacts with empty
-- carriers leave that pattern and the carriers unchanged.
private abbrev Packet := Site × Carrier
private def contents (z : Whole) : ℤ → Packet :=
  fun r => (z.1 r, z.2.2 r)

private def packets (w : ℤ → Site) := contents (run w 3)

#guard ∀ i, contact 0 i ((fun _ => true), 0) = ((fun _ => true), 0)

section
variable (w : ℤ → Site) (n : ℕ) (r : ℤ)
#check (inflow_iterate n (packets w) r :
  (inflowWhole.T^[n] (packets w)) r = packets w (r + n))
end

-- A receiver retains the common phase and reads the current contents
-- of F. It does not archive earlier samples. Compare the two histories,
-- not the ability to invert an arbitrary phase transformation.
private def distinguishes (F : Finset ℤ) (n : ℕ) : Bool :=
  let read := fun w =>
    let z := run w (3 + n)
    (z.2.1, fun r : F => contents z r)
  decide (read early ≠ read late)

-- At release only layers -1 and -2 differ. A receiver reaching down
-- to -d (d positive) sees the last difference at n=d-1. A gap in F
-- can hide the difference before then. n is the shift label since
-- the merge, not a count of the receiver's registrations.
private def traceFor (F : Finset ℤ) := (List.range 5).map (distinguishes F)
#guard traceFor {0} == [false, false, false, false, false]
#guard traceFor {0, -1} == [true, false, false, false, false]
#guard traceFor {0, -3} == [false, true, true, false, false]
#guard traceFor {0, -1, -2, -3} == [true, true, true, false, false]

/-! ## What does the carrier have to remember?

Fix the proposed site. For any prior on phases, the entropy lost at
the phase cut is the entropy of the outgoing carrier conditional on
the new phase. This follows from injectivity and the chain rule.

A thermal implementation on phases would have to satisfy the bound
below. No bath is assumed for the reversible carrier model itself.
-/
open Unification.Landauer

private def pack (k : ℤ) (i : Site) (x : Phase) := contact k i (x, 0)

section
variable (k : ℤ) (i : Site) (bath : ThermalBath)
  (proc : ThermodynamicProcess (Ω := Phase) bath)
  (hout : proc.final = fstDist (pushDist (pack k i) proc.initial))

#check
  let inj : Function.Injective (pack k i) :=
    fun _ _ he => congrArg Prod.fst ((contact k i).injective he)
  let joint := fun p => pushDist (pack k i) p
  let law := fun p : ProbDist Phase =>
    ((shannonEntropy_push_of_injective inj p).symm.trans (shannonEntropy_eq_add_condEntropy (joint p)) :
      shannonEntropy p = shannonEntropy (fstDist (joint p)) + condEntropy (joint p))
  (show bath.kT * condEntropy (joint proc.initial) ≤ proc.heat from by
    have h := heat_ge_of_second_law proc
    rw [hout, law proc.initial, add_sub_cancel_left] at h
    exact h)
end

/-! ## Six compatible memories, two priors

Extra assumption for the history weights only. Sites are proposed
independently and uniformly, starting at balanced with k = 0. Index a
waiting phase by its single minority site. Each of the four first
proposals reaches a different waiting phase. Each aligned phase can
be reached from two waiting phases.
-/
private def aligned (i : Site) : Phase := fun _ => !(balanced i)
private def waiting (i : Site) : Phase := flip i (aligned i)

#guard (Finset.univ.image waiting).card == 4
#guard (Finset.univ.image (fun i => (receiver 0).u balanced i)) = Finset.univ.image waiting
#guard ∀ i, classOf (waiting i) = 1 ∧ classOf (aligned i) = 0
#guard (Finset.univ.image aligned).card == 2
#guard ∀ i, (Finset.univ.filter fun j => aligned j = aligned i).card = 2

-- Each fixed site merges exactly one pair. One input exports six
-- units and the other exports zero. Every other compatible phase stays put.
#guard ∀ i j, gate 0 i (aligned j, 0) = (aligned j, 0)
#guard ∀ i j, gate 0 i (waiting j, 0) =
  if i = j then (aligned i, 6) else (waiting j, 0)

-- Uniform compatible memories give each input weight 1. This gives
-- a drop of 1/3 bit and a mean transfer of 1 energy unit for every
-- t ≥ 2. Uniform histories instead weight each aligned phase by a
-- and each waiting phase by b.
-- Each aligned phase keeps all four proposals and gains two inflows.
-- Each waiting phase keeps three proposals. Start just after contact one.
private def weightsAfterFirst (further : ℕ) : ℕ × ℕ :=
  (List.range further).foldl (fun (a, b) _ => (4*a + 2*b, 3*b)) (0, 1)

#guard weightsAfterFirst 1 == (2, 3)

-- Condition on the next site. For N = 2a + 4b equally likely histories
-- the phase entropy drop in bits is
-- (a log₂((a+b)/a) + b log₂((a+b)/b)) / N. Mean carrier energy is 6b/N.
-- At k_B T ln 2 = 1 energy unit the b term alone exceeds the export
-- when a+b > 64b. Test the integer inequality after fourteen proposals.
#guard
  let (a, b) := weightsAfterFirst 13
  (a, b) == (131029082, 1594323) && 2*a + 4*b == 4^14 && decide (64*b < a+b)

-- Fourteen is a convenient witness. The comparison already changes
-- between nine and ten prior contacts. For r = a/b > 0 the drop per
-- unit b/N is F(r) = (r+1) log₂(r+1) - r log₂ r. Its derivative
-- log₂(1+1/r) is positive. Bound r by small integers and check the
-- resulting powers for F(18) < 6 < F(24). Only the integer inequalities
-- are checked here. The entropy formula and calculus are the reading.
#guard
  let (a, b) := weightsAfterFirst 8
  decide (a < 18*b ∧ 19^19 < 64*18^18)
#guard
  let (a, b) := weightsAfterFirst 9
  decide (24*b < a ∧ 64*24^24 < 25^25)

-- The price per bit was chosen for this comparison. The reversible
-- contact supplies a fresh empty carrier and keeps its output. Energy
-- conservation gives no licence to treat that transfer as the entire
-- heat delivered to a bath by a process on phases alone.

end PhaseConvention
