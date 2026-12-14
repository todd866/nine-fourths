import Unification.FeedbackBound
import Unification.Landauer
import Unification.Registration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Measured information-to-work conversion against the feedback bound

A published run of a feedback-controlled colloidal particle enters as explicit
rational values. The excess is the size of an assumed ceiling and the occupancy
is the input of a definition. Data are never asserted as theorems.

S. Toyabe, T. Sagawa, M. Ueda, E. Muneyuki and M. Sano, *Experimental
demonstration of information-to-energy conversion and validation of the
generalized Jarzynski equality*, Nature Physics **6**, 988–992 (2010), doi
`10.1038/nphys1821` (Crossref: title, authors, volume and pages as quoted).
The arXiv abstract (`1009.5287`) states that the particle obtains free energy
larger than the amount of work performed on it, and quotes no numeric
interval. The arXiv version of that paper prints, for the shortest
feedback delay `1.1 ms`:

* the occupancy `p = 0.059` of the switching region;
* the excess `⟨ΔF − W⟩ = 0.062 kT`, in the paragraph that cites its Fig. S9.

The same paragraph prints `I = 0.22` and an efficiency of `28%`. Those two are
the authors' rounding and are not hypotheses here. It states that the
angular-position estimation error is negligible and prints no numeric error
rate, so none enters. No error is printed on `0.059` or `0.062`.

Here `occupancy = 59/1000` and `excess = 62/1000` in units of `kT`. In the
source `W` is the work done on the particle. In the hub, `meanWorkExt` is the
work extracted by the controller and `deltaF` is the equilibrium free-energy
increase. The identification `meanWorkExt + deltaF = ⟨ΔF − W⟩` is not a
theorem, and no theorem below assumes it as an equality. The CONDITIONAL
theorem assumes the ceiling `meanWorkExt + deltaF ≤ 0.062 kT` together with
the identification of the joint law as the error-free identity readout
`codeReadoutJoint regionLaw id`. The source prints `0.062` with no error
bound and does not state the inequality.

The hubs are `Unification.FeedbackBound` (`feedback_work_bound`, the finite
Sagawa–Ueda bound `W_ext ≤ −ΔF + kT · I`, and `mutualInfo`) and
`Unification.Registration` (`Registrar.landauer`).

**One CONDITIONAL theorem.** `measured_excess_below_feedback_bound` assumes
two premises. `hceil` is the assumed ceiling `meanWorkExt + deltaF ≤ 0.062 kT`
just described. `hjoint` says that the process's joint is the error-free
readout of the two-event law built from the printed occupancy. No hub theorem
consumes either. `feedback_work_bound F` holds for every `F`, and it is the
first conjunct on its own. The second conjunct, that the excess lies strictly
below the information term, uses both premises with the hub identity
`mutualInfo_codeReadoutJoint` evaluated at `regionLaw`.

**The rest is ILLUSTRATION.** `regionReadout_mutualInfo` evaluates a hub
identity at a law built from the printed occupancy.
`excess_lt_binaryEntropy` and `excess_below_one_cell_registration` compare the
printed excess with a binary entropy and with the registration floor `kT · ln 2`.
None of those three takes a measured value as a hypothesis, of a hub theorem
or of its own.

**What this anchor does not show.** It does not show that the colloidal engine
is a structure of the library, that the controller's heat was measured, or that
information is turned into work in every record. It does not identify the
source's `⟨ΔF − W⟩` with the hub's `meanWorkExt + deltaF`. It is not a test of
any ontology, and it fixes no number that standard physics leaves free.
-/

namespace Unification.Anchors.SzilardEngine

open Unification.FeedbackBound
open Unification.Landauer
open Unification.Registration

noncomputable section

/-- Printed occupancy of the switching region at feedback delay `1.1 ms`. -/
def occupancy : ℚ := 59 / 1000

/-- Printed excess `⟨ΔF − W⟩ / kT` at that delay. -/
def excess : ℚ := 62 / 1000

/-- Two-event law whose `true` atom is the printed `occupancy`. -/
def regionLaw : ProbDist Bool where
  prob b := if b then (occupancy : ℝ) else 1 - (occupancy : ℝ)
  nonneg b := by cases b <;> norm_num [occupancy]
  sum_eq_one := by
    rw [Fintype.sum_bool]
    norm_num [occupancy]

/-- The code marginal of the identity readout is the occupancy law. -/
theorem sndMarginal_regionReadout :
    sndMarginal (codeReadoutJoint regionLaw id) = regionLaw := by
  ext b
  simp only [sndMarginal, codeReadoutJoint, channelJoint, ProbDist.pointMass]
  rw [Fintype.sum_bool]
  cases b <;> simp [regionLaw]

/-- Shannon entropy of the occupancy law is the binary entropy of `occupancy`. -/
theorem regionEntropy_eq_binary :
    shannonEntropy regionLaw =
      -(occupancy : ℝ) * Real.log (occupancy : ℝ) -
        (1 - (occupancy : ℝ)) * Real.log (1 - (occupancy : ℝ)) := by
  rw [shannonEntropy_eq_neg_sum, Fintype.sum_bool]
  simp [regionLaw]
  ring

/-- ILLUSTRATION. An error-free readout of the two-event law built from the
printed occupancy has mutual information equal to the binary entropy of that
occupancy. The printed value enters through `regionLaw`, not through a
hypothesis. Hub theorem: `mutualInfo_codeReadoutJoint`. -/
theorem regionReadout_mutualInfo :
    mutualInfo (codeReadoutJoint regionLaw id) =
      -(occupancy : ℝ) * Real.log (occupancy : ℝ) -
        (1 - (occupancy : ℝ)) * Real.log (1 - (occupancy : ℝ)) := by
  rw [mutualInfo_codeReadoutJoint, sndMarginal_regionReadout, regionEntropy_eq_binary]

/-- ILLUSTRATION. The printed excess `0.062` is strictly below the binary
entropy of the printed occupancy `0.059`. No hub theorem is applied. -/
theorem excess_lt_binaryEntropy :
    (excess : ℝ) <
      -(occupancy : ℝ) * Real.log (occupancy : ℝ) -
        (1 - (occupancy : ℝ)) * Real.log (1 - (occupancy : ℝ)) := by
  have hp : (occupancy : ℝ) = 59 / 1000 := by norm_num [occupancy]
  have hq : (1 : ℝ) - (occupancy : ℝ) = 941 / 1000 := by rw [hp]; norm_num
  have hEx : (excess : ℝ) = 62 / 1000 := by norm_num [excess]
  have hlogp : -Real.log (occupancy : ℝ) = Real.log ((1000 : ℝ) / 59) := by
    rw [hp, ← Real.log_inv]
    congr 1
    norm_num
  have hlogq : -Real.log (1 - (occupancy : ℝ)) = Real.log ((1000 : ℝ) / 941) := by
    rw [hq, ← Real.log_inv]
    congr 1
    norm_num
  have hent :
      -(occupancy : ℝ) * Real.log (occupancy : ℝ) -
          (1 - (occupancy : ℝ)) * Real.log (1 - (occupancy : ℝ)) =
        (occupancy : ℝ) * Real.log ((1000 : ℝ) / 59) +
          (1 - (occupancy : ℝ)) * Real.log ((1000 : ℝ) / 941) := by
    rw [← hlogp, ← hlogq]
    ring
  rw [hent, hEx, hq, hp]
  have hsplit : Real.log ((1000 : ℝ) / 59) =
      4 * Real.log 2 + Real.log ((125 : ℝ) / 118) := by
    have hfac : (1000 : ℝ) / 59 = (2 : ℝ) ^ 4 * (125 / 118) := by norm_num
    rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  rw [hsplit]
  have hsmall : (7 : ℝ) / 125 < Real.log ((125 : ℝ) / 118) := by
    have hlt :=
      Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 118 / 125) (by norm_num)
    have hinv : Real.log ((118 : ℝ) / 125) = -Real.log ((125 : ℝ) / 118) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    rw [hinv] at hlt
    have hdiff : (1 : ℝ) - 118 / 125 = 7 / 125 := by norm_num
    linarith
  have htail : (59 : ℝ) / 1000 < Real.log ((1000 : ℝ) / 941) := by
    have hlt :=
      Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 941 / 1000) (by norm_num)
    have hinv : Real.log ((941 : ℝ) / 1000) = -Real.log ((1000 : ℝ) / 941) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    rw [hinv] at hlt
    have hdiff : (1 : ℝ) - 941 / 1000 = 59 / 1000 := by norm_num
    linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hfloor : (62 : ℝ) / 1000 <
      (59 / 1000) * (4 * 0.6931471803 + 7 / 125) + (941 / 1000) * (59 / 1000) := by
    norm_num
  nlinarith

/-- CONDITIONAL. `hceil` is an assumed ceiling on the hub's excess
`meanWorkExt + deltaF`, sized by the printed `0.062 kT`, which the source
prints without an error bound. `hjoint` is the error-free readout of the
two-event law built from the printed occupancy. No hub theorem consumes either
premise. Hub theorem: `feedback_work_bound`, which takes only `F` and is the
first conjunct. The second conjunct uses `hjoint`, `hceil` and the hub identity
`mutualInfo_codeReadoutJoint`. -/
theorem measured_excess_below_feedback_bound {bath : ThermalBath}
    (F : FeedbackProcess (X := Bool) (M := Bool) bath)
    (hjoint : F.joint = codeReadoutJoint regionLaw id)
    (hceil : F.meanWorkExt + F.deltaF ≤ (excess : ℝ) * bath.kT) :
    F.meanWorkExt ≤ -F.deltaF + bath.kT * mutualInfo F.joint ∧
      F.meanWorkExt + F.deltaF < bath.kT * mutualInfo F.joint := by
  refine ⟨feedback_work_bound F, ?_⟩
  have hI : (excess : ℝ) < mutualInfo F.joint := by
    rw [hjoint, regionReadout_mutualInfo]
    exact excess_lt_binaryEntropy
  have hkT := bath.kT_pos
  nlinarith [hceil, hI, hkT]

/-- ILLUSTRATION. The printed excess times `kT` lies strictly below the heat
of any one registered cell. Hub field: `Registrar.landauer`. The printed value
is a constant here, not a hypothesis, of a hub theorem or of this one. This
says nothing about the controller's
heat, which the source does not measure. -/
theorem excess_below_one_cell_registration {Cell : Type*}
    (reg : Registrar Cell) (c : Cell) :
    (excess : ℝ) * reg.kT < reg.cellHeat c := by
  have hlt : (excess : ℝ) < Real.log 2 := by
    calc
      (excess : ℝ) = 62 / 1000 := by norm_num [excess]
      _ < 0.6931471803 := by norm_num
      _ < Real.log 2 := Real.log_two_gt_d9
  have hk := reg.hkT
  have hfloor := reg.landauer c
  nlinarith

end

end Unification.Anchors.SzilardEngine

#print axioms Unification.Anchors.SzilardEngine.regionReadout_mutualInfo
#print axioms Unification.Anchors.SzilardEngine.excess_lt_binaryEntropy
#print axioms Unification.Anchors.SzilardEngine.measured_excess_below_feedback_bound
#print axioms Unification.Anchors.SzilardEngine.excess_below_one_cell_registration
