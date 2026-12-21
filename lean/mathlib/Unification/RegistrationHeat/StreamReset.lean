import Unification.RegistrationHeat.ThermalClock
import Unification.RegistrationHeat.RecordRecovery

/-!
# Reusing the two quadrature records

Each local witness appends a random label to a zero-entropy memory.
We charge for clearing the two labels together, allowing any joint
law with the prescribed marginals. A retained function of the pair
can reduce the charge. The sufficiency direction uses the abstract
second-law process model. No apparatus for implementing it is assumed.
-/

namespace Unification.RegistrationCore.ThermalDigits.Conformal.StreamReset

open Landauer HorizonPencil PhaseOrbit RecordRecovery QuadratureStreams
open Response Geometry Geometry.ConformalTime Jacobson

noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Retaining a function of the two labels moves exactly its entropy
from the heat budget to the memory budget. -/
theorem budget (B : ThermalBath) (J : ProbDist X) (keep : X → Y) (blank : X) (Q : ℝ) :
    ClearGiven B J id keep blank Q ↔
      B.kT * shannonEntropy J ≤ Q + B.kT * shannonEntropy (pushDist keep J) := by
  have inj : Function.Injective (fun x : X => (id x,keep x)) :=
    fun _ _ e => congrArg Prod.fst e
  rw [clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ J).mpr inj.injOn,
    mul_sub,sub_le_iff_le_add]

def Clear (B : ThermalBath) (J : ProbDist X) (blank : X) (Q : ℝ) :=
  ClearGiven B J id (fun _ => ()) blank Q

theorem clear_iff (B : ThermalBath) (J : ProbDist X) (blank : X) (Q : ℝ) :
    Clear B J blank Q ↔ B.kT * shannonEntropy J ≤ Q := by
  rw [Clear,budget,pushDist_const,shannonEntropy_pointMass,mul_zero,add_zero]

/-- Use the actual finite label types of the two horizon append histories. -/
abbrev Label (W : WitnessData) (k : Vec 4) := Fin (entN (W.h₁_nonneg k) + 1)

variable {n : ℕ} (D : ArrayData 4 n) (r : ℝ) (f : Profile)
  {η c : ℝ} (he : 0 < η) (hc : 0 < c) (active : 0 < strength D)
  (x k : Vec 4)

abbrev value (b : Bool) := produced (channel D r f he hc active b x).quantum k
abbrev outFlux := (channel D r f he hc active true x).geom.deltaQ k
abbrev inFlux := (channel D r f he hc active false x).geom.deltaQ k

abbrev Pair := Label (data D r f he hc active true x) k × Label (data D r f he hc active false x) k

def Marginals (J : ProbDist (Pair D r f he hc active x k)) :=
  fstDist J = (data D r f he hc active true x).ν k ∧ sndDist J = (data D r f he hc active false x).ν k

def independent : ProbDist (Pair D r f he hc active x k) :=
  ((data D r f he hc active true x).ν k).prod ((data D r f he hc active false x).ν k)

theorem product_law : Marginals D r f he hc active x k (independent D r f he hc active x k) :=
  ⟨fstDist_prod _ _,sndDist_prod _ _⟩

theorem label_entropy (b : Bool) (hk : IsNull k) :
    shannonEntropy ((data D r f he hc active b x).ν k) =
      produced (channel D r f he hc active b x).quantum k := by
  let W := data D r f he hc active b x
  exact (W.ν_entropy k).trans (PhaseOrbit.witness W hk).2.2.1.symm

theorem common_bath :
    (data D r f he hc active true x).bath.kT = D.temperature ∧
    (data D r f he hc active false x).bath.kT = D.temperature := by
  simp [WitnessData.bath,ThermalBath.kT,WitnessData.TU,data,ArrayData.temperature]

variable {J : ProbDist (Pair D r f he hc active x k)} (law : Marginals D r f he hc active x k J)

include law in
theorem interval (hk : IsNull k) :
    max (value D r f he hc active x k true) (value D r f he hc active x k false) ≤ shannonEntropy J ∧
    shannonEntropy J ≤ (value D r f he hc active x k true) + (value D r f he hc active x k false) := by
  unfold value
  rw [← label_entropy D r f he hc active x k true hk,
      ← label_entropy D r f he hc active x k false hk,← law.1,← law.2]
  exact ⟨max_le (shannonEntropy_push_le Prod.fst J) (shannonEntropy_push_le Prod.snd J),
    shannonEntropy_le_add_marginals J⟩

include law in
theorem necessary (hk : IsNull k) (keep : Pair D r f he hc active x k → Y)
    (blank : Pair D r f he hc active x k) {Q : ℝ}
    (paid : ClearGiven (data D r f he hc active true x).bath J id keep blank Q) :
    D.temperature * max (value D r f he hc active x k true) (value D r f he hc active x k false) ≤
      Q + D.temperature * shannonEntropy (pushDist keep J) := by
  rw [budget,(common_bath D r f he hc active x).1] at paid
  exact le_trans (mul_le_mul_of_nonneg_left (interval D r f he hc active x k law hk).1
    (Collective.temperature_pos D).le) paid

theorem independent_iff (hk : IsNull k) (blank : Pair D r f he hc active x k) (Q : ℝ) :
    Clear (data D r f he hc active true x).bath (independent D r f he hc active x k) blank Q ↔
      D.temperature * ((value D r f he hc active x k true) + (value D r f he hc active x k false)) ≤ Q := by
  unfold value
  rw [clear_iff,(common_bath D r f he hc active x).1,independent,shannonEntropy_prod,
    label_entropy D r f he hc active x k true hk,
    label_entropy D r f he hc active x k false hk]

theorem flux_difference (hk : IsNull k) :
    (outFlux D r f he hc active x k - inFlux D r f he hc active x k) =
      D.temperature * ((value D r f he hc active x k true) - (value D r f he hc active x k false)) := by
  unfold outFlux inFlux value
  rw [HorizonTest.flux _ hk,HorizonTest.flux _ hk,temperature,temperature,mul_sub]

theorem positive_both (hk : IsNull k) :
    0 < (value D r f he hc active x k true) ∧ 0 < (value D r f he hc active x k false) := by
  have pos := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
  have s : 0 < (signal D f x * k 0 ^ 2) := by unfold signal; positivity
  unfold value
  rw [QuadratureStreams.response D r f he hc active x true hk,
      QuadratureStreams.response D r f he hc active x false hk]
  exact ⟨mul_pos (QuadratureStreams.positive _ _ _) s,mul_pos (QuadratureStreams.positive _ _ _) s⟩

include law in
theorem exceeds_net (hk : IsNull k) (keep : Pair D r f he hc active x k → Y)
    (blank : Pair D r f he hc active x k) {Q : ℝ}
    (paid : ClearGiven (data D r f he hc active true x).bath J id keep blank Q) :
    |(outFlux D r f he hc active x k - inFlux D r f he hc active x k)| <
      Q + D.temperature * shannonEntropy (pushDist keep J) := by
  apply lt_of_lt_of_le _ (necessary D r f he hc active x k law hk keep blank paid)
  have t := Collective.temperature_pos D
  obtain ⟨a,b⟩ := positive_both D r f he hc active x k hk
  rw [flux_difference D r f he hc active x k hk,abs_mul,abs_of_pos t]
  apply mul_lt_mul_of_pos_left _ t
  exact abs_sub_lt_iff.mpr ⟨(sub_lt_self _ b).trans_le (le_max_left _ _),
    (sub_lt_self _ a).trans_le (le_max_right _ _)⟩

include law in
theorem half_bound (hk : IsNull k) (hr : 0 < r) (hx : x 0 = HorizonTest.sampleTime r)
    (blank : Pair D r f he hc active x k) {Q : ℝ} (paid : Clear (data D r f he hc active true x).bath J blank Q) :
    0 < |(outFlux D r f he hc active x k - inFlux D r f he hc active x k)| ∧
    27/23 * |(outFlux D r f he hc active x k - inFlux D r f he hc active x k)| ≤ Q := by
  obtain ⟨pos,a,b⟩ := crossing D r f he hc active x hr hx hk
  have t := Collective.temperature_pos D
  have e := (interval D r f he hc active x k law hk).1
  have u := (le_max_right _ _).trans e
  rw [clear_iff,(common_bath D r f he hc active x).1] at paid
  rw [flux_difference D r f he hc active x k hk,value,value,a,b,abs_mul,abs_of_pos t,
    abs_of_neg (by linarith only [pos] : (signal D f x * k 0 ^ 2)/4 - 27*(signal D f x * k 0 ^ 2)/16 < 0)]
  unfold value at u
  rw [b] at u
  constructor
  · exact mul_pos t (by linarith only [pos])
  · exact le_trans (by linarith only : 27/23 * (D.temperature *
      -((signal D f x * k 0 ^ 2)/4 - 27*(signal D f x * k 0 ^ 2)/16)) ≤
      D.temperature * (27*(signal D f x * k 0 ^ 2)/16)) ((mul_le_mul_of_nonneg_left u t.le).trans paid)

theorem half_independent (hk : IsNull k) (hr : 0 < r) (hx : x 0 = HorizonTest.sampleTime r)
    (blank : Pair D r f he hc active x k) (Q : ℝ) :
    Clear (data D r f he hc active true x).bath (independent D r f he hc active x k) blank Q ↔
      31/23 * |(outFlux D r f he hc active x k - inFlux D r f he hc active x k)| ≤ Q := by
  obtain ⟨pos,a,b⟩ := crossing D r f he hc active x hr hx hk
  have t := Collective.temperature_pos D
  rw [independent_iff D r f he hc active x k hk,flux_difference D r f he hc active x k hk,
    value,value,a,b,abs_mul,abs_of_pos t,
    abs_of_neg (by linarith only [pos] : (signal D f x * k 0 ^ 2)/4 - 27*(signal D f x * k 0 ^ 2)/16 < 0)]
  ring_nf

include law in
/-- The lower endpoint for a given coupling is reached exactly when
the inward label determines the pair on the support. -/
theorem inward_exact (hk : IsNull k) (blank : Pair D r f he hc active x k) :
    Clear (data D r f he hc active true x).bath J blank (inFlux D r f he hc active x k) ↔
      Set.InjOn Prod.snd {z | 0 < J.prob z} := by
  have flux : inFlux D r f he hc active x k =
      D.temperature * shannonEntropy (pushDist Prod.snd J) := by
    change inFlux D r f he hc active x k = D.temperature * shannonEntropy (sndDist J)
    unfold inFlux
    rw [HorizonTest.flux _ hk,temperature,law.2,label_entropy D r f he hc active x k false hk]
  rw [clear_iff,(common_bath D r f he hc active x).1,flux,
    mul_le_mul_iff_right₀ (Collective.temperature_pos D),
    (shannonEntropy_push_le Prod.snd J).ge_iff_eq,shannonEntropy_push_eq_iff_injOn]

include law in
theorem area_cost {θ : ℝ → ℝ} {y : Fin n → ℝ → ℝ} {g : ℝ}
    (ev : PhaseGate.Coupled D r g θ f y)
    (freq : r^2 = g * D.temperature * strength D) (cal : r = rate D η c)
    (init : f.1 0 = 0) (rest : ∀ i, y i 0 = 0) (hk : IsNull k)
    (blank : Pair D r f he hc active x k) {Q : ℝ}
    (paid : Clear (data D r f he hc active true x).bath J blank Q) :
    |D.temperature * (η * area c f x k)| < Q := by
  have e := exceeds_net D r f he hc active x k law hk (fun _ => ()) blank paid
  rw [pushDist_const,shannonEntropy_pointMass,mul_zero,add_zero,outFlux,inFlux,
    QuadratureStreams.heat_law D r f he hc active x ev freq cal init rest hk] at e
  exact e

include law in
/-- At the neutral phase the horizon fluxes cancel. Even perfectly
correlated labels cannot be cleared for free without another record. -/
theorem neutral (hk : IsNull k) (zero : x 0 = 0)
    (blank : Pair D r f he hc active x k) {Q : ℝ}
    (paid : Clear (data D r f he hc active true x).bath J blank Q) :
    outFlux D r f he hc active x k = inFlux D r f he hc active x k ∧
    0 < D.temperature * (signal D f x * k 0 ^ 2) ∧
    D.temperature * (signal D f x * k 0 ^ 2) ≤ Q := by
  have e (b : Bool) : value D r f he hc active x k b = signal D f x * k 0 ^ 2 := by
    rw [value,QuadratureStreams.response D r f he hc active x b hk]
    have m : PhaseGate.memory r (x 0) = 0 := by simp [zero,PhaseGate.memory]
    cases b <;> simp [m,QuadratureStreams.weight]
  have t := Collective.temperature_pos D
  have pos := sq_pos_of_ne_zero (HorizonPencil.null_time_ne_zero hk)
  refine ⟨sub_eq_zero.mp ?_,by unfold signal; positivity,?_⟩
  · rw [flux_difference D r f he hc active x k hk,e,e,sub_self,mul_zero]
  · have l := (interval D r f he hc active x k law hk).1
    rw [e,e,max_self] at l
    rw [clear_iff,(common_bath D r f he hc active x).1] at paid
    exact (mul_le_mul_of_nonneg_left l t.le).trans paid

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Repeated use at a fixed probe setting. Each pair arrives independent
of the current finite memory. The two components can be correlated and
the pair law may vary between trials. -/
theorem reuse (hk : IsNull k)
    (H : CorrRecordHistory (data D r f he hc active true x).bath M (Pair D r f he hc active x k))
    (pairs : ℕ → ProbDist (Pair D r f he hc active x k))
    (marg : ∀ j, Marginals D r f he hc active x k (pairs j))
    (fresh : ∀ j, H.joint j = (H.record j).prod (pairs j)) (N : ℕ) :
    D.temperature * (N * max (value D r f he hc active x k true)
      (value D r f he hc active x k false) - Real.log (Fintype.card M : ℝ)) ≤ H.heat 0 N := by
  have e := H.heat_ge_sub_capacity (Nat.zero_le N)
  rw [(common_bath D r f he hc active x).1] at e
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl)
    (Collective.temperature_pos D).le) e
  simp only [CorrRecordHistory.condInfo,Nat.Ico_zero_eq_range,fresh,condEntropy_prod]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range N)
      (fun j _ => (interval D r f he hc active x k (marg j) hk).1))

/-- Correlation with the existing memory offsets the incoming entropy.
Count this information explicitly when freshness is unavailable. -/
theorem reuse_correlated (hk : IsNull k)
    (H : CorrRecordHistory (data D r f he hc active true x).bath M (Pair D r f he hc active x k))
    (marg : ∀ j, Marginals D r f he hc active x k (H.label j)) (N : ℕ) :
    D.temperature * (N * max (value D r f he hc active x k true)
      (value D r f he hc active x k false) - Real.log (Fintype.card M : ℝ)) ≤
    H.heat 0 N + D.temperature * ∑ j ∈ Finset.range N, mutualInfo (H.joint j) := by
  have e := H.heat_ge_sub_capacity (Nat.zero_le N)
  rw [(common_bath D r f he hc active x).1] at e
  have l := Finset.sum_le_sum (s := Finset.range N)
    (fun j _ => (interval D r f he hc active x k (marg j) hk).1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,CorrRecordHistory.label] at l
  simp only [CorrRecordHistory.condInfo,Nat.Ico_zero_eq_range] at e
  simp only [mutualInfo,Finset.sum_sub_distrib]
  linarith only [e,mul_le_mul_of_nonneg_left l (Collective.temperature_pos D).le]

open Filter

theorem unbounded_heat (hk : IsNull k)
    (H : CorrRecordHistory (data D r f he hc active true x).bath M (Pair D r f he hc active x k))
    (pairs : ℕ → ProbDist (Pair D r f he hc active x k))
    (marg : ∀ j, Marginals D r f he hc active x k (pairs j))
    (fresh : ∀ j, H.joint j = (H.record j).prod (pairs j)) :
    Tendsto (fun N => H.heat 0 N) atTop atTop := by
  have pos := (positive_both D r f he hc active x k hk).1
  have gain := pos.trans_le (le_max_left _ (value D r f he hc active x k false))
  apply tendsto_atTop_mono _ ((tendsto_atTop_add_const_right _
    (-Real.log (Fintype.card M : ℝ)) (tendsto_natCast_atTop_atTop.atTop_mul_const gain)
    ).const_mul_atTop (Collective.temperature_pos D))
  intro N
  rw [← sub_eq_add_neg]
  exact reuse D r f he hc active x k hk H pairs marg fresh N

#print axioms StreamReset.budget
#print axioms StreamReset.clear_iff
#print axioms StreamReset.product_law
#print axioms StreamReset.label_entropy
#print axioms StreamReset.common_bath
#print axioms StreamReset.interval
#print axioms StreamReset.necessary
#print axioms StreamReset.independent_iff
#print axioms StreamReset.flux_difference
#print axioms StreamReset.positive_both
#print axioms StreamReset.exceeds_net
#print axioms StreamReset.half_bound
#print axioms StreamReset.half_independent
#print axioms StreamReset.inward_exact
#print axioms StreamReset.area_cost
#print axioms StreamReset.neutral
#print axioms StreamReset.reuse
#print axioms StreamReset.reuse_correlated
#print axioms StreamReset.unbounded_heat

end
end Unification.RegistrationCore.ThermalDigits.Conformal.StreamReset
