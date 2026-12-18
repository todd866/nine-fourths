import Unification.Clocks
import Unification.ThresholdRecord

/-!
# Neighbour-assisted registration of a loop phase

Two directed triangles carry a relative phase each. A port responds to the real part
of both loop products. Independent changes of clock origin leave every firing decision
unchanged. For independent fair loop signs, we derive the full information curve in the
coupling gain from the threshold channel. A firing reverses one receiver edge. The
resulting one-step alignment is compared to a gate independent of the input pair.

The binary phase ensemble, threshold, polarity, and update rule are model inputs.
The gain window is a threshold resonance in detection, with no assumption of an
oscillator frequency or of quantum entanglement.
-/

namespace Unification.LoopResonance

open Clocks ThresholdRecord Landauer

-- Reduce the shared two-level map when evaluating the signed triangles below.
attribute [local simp] WriteFluctuation.latchEnergy

abbrev TriangleData := PairData (Fin 3) ℂ

/-- Negative real loop phase has score one, positive real loop phase has score zero
on the binary ensemble. The score can be applied to arbitrary complex pair data. -/
noncomputable def phaseScore (X : TriangleData) : ℝ :=
  (1 - (triangle X 0 1 2).re) / 2

theorem phaseScore_shift (u : ClockShift (Fin 3) ℂ) (X : TriangleData) :
    phaseScore (shiftAction u X) = phaseScore X := by
  simp only [phaseScore, triangle_shiftAction]

/-- The neighbour excites the opposite polarity. At unit gain an oppositely signed
pair in the responsive orientation reaches threshold. -/
noncomputable def fires (g : ℝ) (X Y : TriangleData) : Bool :=
  threshold 2 (phaseScore X + g * (1 - phaseScore Y))

theorem fires_shift (g : ℝ) (X Y : TriangleData) (u v : ClockShift (Fin 3) ℂ) :
    fires g (shiftAction u X) (shiftAction v Y) = fires g X Y := by
  simp only [fires, phaseScore_shift]

/-- A probe leaves vertex zero, traverses the three directed transports, and
returns there. Rightmost transport acts first (0 → 2 → 1 → 0). -/
def returnedProbe (X : TriangleData) (q : ℂ) : ℂ :=
  X 0 1 * (X 1 2 * (X 2 0 * q))

theorem returnedProbe_eq (X : TriangleData) (q : ℂ) :
    returnedProbe X q = triangle X 0 1 2 * q := by
  simp [returnedProbe, triangle, mul_assoc]

/-- A comparison at the starting vertex. The reference is the probe kept there. -/
noncomputable def returnIntensity (X : TriangleData) (q : ℂ) : ℝ :=
  Complex.normSq (q - returnedProbe X q) / (4 * Complex.normSq q)

theorem returnIntensity_eq_score (X : TriangleData) {q : ℂ} (hq : q ≠ 0)
    (unitLoop : Complex.normSq (triangle X 0 1 2) = 1) :
    returnIntensity X q = phaseScore X := by
  have positive := Complex.normSq_pos.mpr hq
  have factor : q - triangle X 0 1 2 * q = (1 - triangle X 0 1 2) * q := by ring
  rw [returnIntensity, returnedProbe_eq, factor, Complex.normSq_mul]
  rw [Complex.normSq_sub, unitLoop]
  simp only [map_one, one_mul, Complex.conj_re, phaseScore]
  field_simp [positive.ne']
  ring

/-- On unit loops the same port can be driven by two local return intensities,
with independently chosen, nonzero reference probes. -/
theorem fires_from_returns (g : ℝ) (X Y : TriangleData) {q r : ℂ} (hq : q ≠ 0) (hr : r ≠ 0)
    (hX : Complex.normSq (triangle X 0 1 2) = 1) (hY : Complex.normSq (triangle Y 0 1 2) = 1) :
    threshold 2 (returnIntensity X q + g * (1 - returnIntensity Y r)) = fires g X Y := by
  rw [returnIntensity_eq_score X hq hX, returnIntensity_eq_score Y hr hY]
  rfl

/-- An explicit representative of either loop sign; all entries have modulus one. -/
def signedTriangle (b : Bool) : TriangleData := fun i j =>
  if i = 2 ∧ j = 0 ∧ b = true then -1 else 1

theorem phaseScore_signed (b : Bool) : phaseScore (signedTriangle b) = twoPoint 1 b := by
  cases b <;> norm_num [phaseScore, signedTriangle, triangle, twoPoint]

/-- The hidden neighbour label selects the positive phase when it is true. -/
private theorem gates_on_signs (g : ℝ) (i j : Bool) :
    fires g (signedTriangle i) (signedTriangle (!j)) =
      threshold 2 (twoPoint 1 i + twoPoint g j) := by
  simp only [fires, phaseScore_signed]
  cases j <;> simp [twoPoint]

/-- Conditional distribution of the actual port event for a freshly sampled fair
neighbour. The clock origins may even depend on the respective hidden labels. -/
noncomputable def loopChannel (g : ℝ) (u v : Bool → ClockShift (Fin 3) ℂ)
    (i : Bool) : ProbDist Bool :=
  recordGiven 2 ProbDist.uniformBit (fun j =>
    g * (1 - phaseScore (shiftAction (v j) (signedTriangle (!j)))))
    (phaseScore (shiftAction (u i) (signedTriangle i)))

theorem loopChannel_eq (g : ℝ) (u v : Bool → ClockShift (Fin 3) ℂ) (i : Bool) :
    loopChannel g u v i = recordGiven 2 ProbDist.uniformBit (twoPoint g) (twoPoint 1 i) := by
  simp only [loopChannel, phaseScore_shift, phaseScore_signed]
  congr 1
  funext j
  cases j <;> simp [twoPoint]

/-- The gain window follows from all four input pairs, including both thresholds. -/
private theorem gate_pattern (g : ℝ) (i j : Bool) :
    threshold 2 (twoPoint 1 i + twoPoint g j) =
      if g < 1 then false else if g < 2 then i && j else j := by
  by_cases h₁ : g < 1
  · have h₂ : g < 2 := by linarith
    have h₃ : 1 + g < 2 := by linarith
    cases i <;> cases j <;> simp [twoPoint, threshold, h₁, h₂.not_ge, h₃.not_ge]
  · by_cases h₂ : g < 2
    · have h₃ : 2 ≤ 1 + g := by linarith
      cases i <;> cases j <;> simp [twoPoint, threshold, h₁, h₂, h₂.not_ge, h₃]
    · have h₃ : 2 ≤ 1 + g := by linarith
      cases i <;> cases j <;> simp [twoPoint, threshold, h₁, h₂, le_of_not_gt h₂, h₃]

private theorem information_congr {g h : ℝ}
    (same : ∀ i j, threshold 2 (twoPoint 1 i + twoPoint g j) =
      threshold 2 (twoPoint 1 i + twoPoint h j)) :
    twoPointInformation g = twoPointInformation h := by
  unfold twoPointInformation
  congr 1
  funext i
  ext b
  simp only [recordGiven, same]

/-- Exact mutual information in nats for all real gains. The intermediate band is
a plateau, and its value is approximately 0.311 bits under the stated fair prior. -/
theorem loop_information_curve (g : ℝ) (u v : Bool → ClockShift (Fin 3) ℂ) :
    mutualInformation ProbDist.uniformBit (loopChannel g u v) =
      if 1 ≤ g ∧ g < 2 then (3 / 4 : ℝ) * Real.log (4 / 3) else 0 := by
  simp only [funext (loopChannel_eq g u v)]
  change twoPointInformation g = _
  by_cases h₁ : g < 1
  · have h : twoPointInformation g = twoPointInformation 0 := by
      apply information_congr
      intro i j
      simp only [gate_pattern]
      simp [h₁]
    simpa [h₁.not_ge] using h.trans twoPoint_endpoints.1
  · by_cases h₂ : g < 2
    · have h : twoPointInformation g = twoPointInformation 1 := by
        apply information_congr
        intro i j
        simp only [gate_pattern]
        norm_num [h₁, h₂]
      simpa [le_of_not_gt h₁, h₂] using h.trans variation_enables_record.1
    · simpa [h₂] using twoPoint_endpoints.2 g (le_of_not_gt h₂)

/-- The gated interaction reverses a specified physical edge on the receiver. -/
def reverseEdge (X : TriangleData) : TriangleData := fun i j =>
  if i = 2 ∧ j = 0 then -X i j else X i j

theorem reverseEdge_shift (u : ClockShift (Fin 3) ℂ) (X : TriangleData) :
    reverseEdge (shiftAction u X) = shiftAction u (reverseEdge X) := by
  funext i j
  by_cases edge : i = 2 ∧ j = 0 <;> simp [reverseEdge, shiftAction, edge]

theorem reverseEdge_signed (b : Bool) : reverseEdge (signedTriangle b) = signedTriangle (!b) := by
  funext i j
  by_cases edge : i = 2 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := edge
    cases b <;> norm_num [reverseEdge, signedTriangle]
  · have off (c : Bool) : ¬(i = 2 ∧ j = 0 ∧ c = true) := fun h => edge ⟨h.1, h.2.1⟩
    unfold reverseEdge signedTriangle
    rw [ite_eq_right edge, ite_eq_right (off b), ite_eq_right (off (!b))]

noncomputable def nextReceiver (g : ℝ) (X Y : TriangleData) : TriangleData :=
  if fires g X Y then reverseEdge X else X

theorem nextReceiver_shift (g : ℝ) (X Y : TriangleData) (u v : ClockShift (Fin 3) ℂ) :
    nextReceiver g (shiftAction u X) (shiftAction v Y) = shiftAction u (nextReceiver g X Y) := by
  simp only [nextReceiver, fires_shift]
  split <;> simp [reverseEdge_shift]

/-- Number of true outcomes in the four equally likely pairs. -/
def countPairs (event : Bool → Bool → Bool) : ℕ :=
  [event false false, event false true, event true false, event true true].count true

/-- Decode a sign disagreement from the two loop products after applying the contact. -/
noncomputable def mismatch (g : ℝ) (i j : Bool) : Bool :=
  decide (phaseScore (nextReceiver g (signedTriangle i) (signedTriangle j)) ≠
    phaseScore (signedTriangle j))

private theorem mismatch_signs (g : ℝ) (i j : Bool) :
    mismatch g i j =
      ((if (if g < 1 then false else if g < 2 then i && !j else !j) then !i else i) != j) := by
  have gj := gates_on_signs g i (!j)
  simp only [Bool.not_not] at gj
  rw [gate_pattern] at gj
  unfold mismatch nextReceiver
  rw [gj]
  generalize (if g < 1 then false else if g < 2 then i && !j else !j) = contact
  cases contact <;> cases i <;> cases j <;> norm_num [reverseEdge_signed, phaseScore_signed, twoPoint]

/-- Exactly one pair in four disagrees after the intermediate-gain contact. Both
outside regimes leave two pairs in four mismatched. -/
theorem feedback_mismatch_curve (g : ℝ) :
    countPairs (mismatch g) = if 1 ≤ g ∧ g < 2 then 1 else 2 := by
  by_cases h₁ : g < 1
  · simp [countPairs, mismatch_signs, h₁, h₁.not_ge]
  · by_cases h₂ : g < 2 <;> simp [countPairs, mismatch_signs, h₁, le_of_not_gt h₁, h₂]

/-- At intermediate gain exactly one of the four fair pairs makes contact. -/
theorem responsive_contact_count {g : ℝ} (lo : 1 ≤ g) (hi : g < 2) :
    countPairs (fun i j => fires g (signedTriangle i) (signedTriangle j)) = 1 := by
  have pair (i j : Bool) : fires g (signedTriangle i) (signedTriangle j) = (i && !j) := by
    simpa [gate_pattern, not_lt.mpr lo, hi] using gates_on_signs g i (!j)
  simp [countPairs, pair]

/-- For either fixed intervention, exactly two fair input pairs disagree. Hence
any mixture of interventions independent of the pair has mismatch probability 1/2,
including a schedule matched to the responsive port's contact rate of 1/4. -/
theorem independent_gate_count (contact : Bool) :
    countPairs (fun i j => (if contact then !i else i) != j) = 2 := by
  cases contact <;> decide

/-- Exactly the gains that make the record informative improve one-step alignment
over a gate scheduled independently of the pair. -/
theorem informative_iff_alignment_improves (g : ℝ) (u v : Bool → ClockShift (Fin 3) ℂ)
    (contact : Bool) :
    0 < mutualInformation ProbDist.uniformBit (loopChannel g u v) ↔
      countPairs (mismatch g) < countPairs (fun i j => (if contact then !i else i) != j) := by
  rw [loop_information_curve, feedback_mismatch_curve, independent_gate_count]
  by_cases window : 1 ≤ g ∧ g < 2
  · have pos : 0 < (3 / 4 : ℝ) * Real.log (4 / 3) :=
      mul_pos (by norm_num) (Real.log_pos (by norm_num))
    simp [window, pos]
  · simp [window]

/-! ## What an observer of two edges can learn

Fix one vertex origin and independently choose the other two origins from ±1.
Each ordered pattern on any two directed edges occurs once for either loop sign.
Together with the information curve, this exhibits a register that reads information
about a relation which is statistically invisible in each two-edge projection.
-/

private def signUnit (b : Bool) : ℂˣ := if b then -1 else 1

/-- Independent sign choices at vertices one and two, with vertex zero fixed. -/
def signGauge (s t : Bool) : ClockShift (Fin 3) ℂ := fun i =>
  if i = 1 then signUnit s else if i = 2 then signUnit t else 1

/-- Edge signs after changing the two free vertex origins, in cyclic order. -/
def edgeBit (b s t : Bool) (e : Fin 3) : Bool :=
  if e = 0 then s else if e = 1 then xor s t else xor t b

theorem shifted_edge_value (b s t : Bool) (e : Fin 3) :
    shiftAction (signGauge s t) (signedTriangle b) e (e + 1) =
      if edgeBit b s t e then (-1 : ℂ) else 1 := by
  fin_cases e <;> cases b <;> cases s <;> cases t <;>
    norm_num [shiftAction, signGauge, signUnit, signedTriangle, edgeBit, Fin.reduceAdd]

/-- Conditional on either loop sign, each two-edge pattern has probability one
quarter under the fair changes of origin. The starting edge is arbitrary. -/
theorem two_edges_blind (b p q : Bool) (e : Fin 3) :
    countPairs (fun s t => (edgeBit b s t e == p) && (edgeBit b s t (e + 1) == q)) = 1 := by
  fin_cases e <;> cases b <;> cases p <;> cases q <;> decide

end Unification.LoopResonance
