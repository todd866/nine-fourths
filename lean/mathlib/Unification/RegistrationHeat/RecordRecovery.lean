import Unification.RegistrationHeat.Saturation
import Unification.RegistrationHeat.ExchangeSpace

/-!
# Recovering an earlier record from a later one

A finite source supplies two records, possibly of different types.
Clearing the first while keeping the second costs their conditional
entropy times kT in the second-law model. Zero heat is feasible exactly
when the second determines the first on the support of the source law.

For a fixed description before and after an onto update, a full-support
law identifies this criterion with the existing description clock.
Only the zero criterion is shared. The clock counts distinguishability
and the thermodynamic cost depends on the source probabilities.

For a horizon record the final state decodes every locally supported
history exactly when each absorption preserves its input information.
With saturation at both endpoints this gives a history criterion for
the existing conditional Einstein balance theorem.
-/

namespace Unification.RegistrationCore.RecordRecovery

open Unification.Landauer Unification.TimeFromReversibleWhole ExchangeSpace

noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The later record is kept. The earlier label is reset to a fixed value. -/
def ClearGiven (bath : ThermalBath) (p : ProbDist X) (first : X → A) (later : X → B)
    (blank : A) (Q : ℝ) :=
  ∃ proc : ThermodynamicProcess (Ω := A × B) bath,
    proc.initial = pushDist (fun x => (first x,later x)) p ∧
    proc.final = pushDist (fun x => (blank,later x)) p ∧ proc.heat ≤ Q

theorem clear_given_iff (bath : ThermalBath) (p : ProbDist X)
    (first : X → A) (later : X → B) (blank : A) (Q : ℝ) :
    ClearGiven bath p first later blank Q ↔
      bath.kT * (shannonEntropy (pushDist (fun x => (first x,later x)) p) -
        shannonEntropy (pushDist later p)) ≤ Q := by
  let f := fun y : B => (blank,y)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have eq : shannonEntropy (pushDist (fun x => (blank,later x)) p) =
      shannonEntropy (pushDist later p) := by
    rw [← (shannonEntropy_push_eq_iff_injOn f (pushDist later p)).mpr inj.injOn,pushDist_pushDist]
    rfl
  rw [← eq]
  constructor
  · rintro ⟨proc,h,k,paid⟩
    rw [← h,← k]
    exact (heat_ge_of_second_law proc).trans paid
  · intro h
    exact ⟨⟨_,_,_,second_law_of_heat_ge_entropy_drop _ _ h⟩,rfl,rfl,le_rfl⟩

variable (p : ProbDist X) (first : X → A) (later : X → B)

/-- A later record determines the earlier one on all possible histories. -/
def Predicts := ∀ x y, 0 < p.prob x → 0 < p.prob y → later x = later y → first x = first y

private theorem lift_positive {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    (f : U → V) (μ : ProbDist U) (v : V) (hv : 0 < (pushDist f μ).prob v) :
    ∃ u, 0 < μ.prob u ∧ f u = v := by
  rw [pushDist_prob] at hv
  obtain ⟨u,hu,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv.ne'
  exact ⟨u,lt_of_le_of_ne (μ.nonneg u) (Ne.symm ne),(Finset.mem_filter.mp hu).2⟩

theorem entropy_iff :
    shannonEntropy (pushDist (fun x => (first x,later x)) p) ≤
      shannonEntropy (pushDist later p) ↔ Predicts p first later := by
  let pair := fun x => (first x,later x)
  let law := pushDist pair p
  have proj : pushDist Prod.snd law = pushDist later p := by
    unfold law
    rw [pushDist_pushDist]
    rfl
  rw [← proj]
  change shannonEntropy law ≤ shannonEntropy (pushDist Prod.snd law) ↔ _
  rw [(shannonEntropy_push_le Prod.snd law).ge_iff_eq,shannonEntropy_push_eq_iff_injOn]
  constructor
  · intro inj x y hx hy eq
    have pos (z) (hz : 0 < p.prob z) : 0 < law.prob (pair z) :=
      hz.trans_le (le_pushDist_prob pair p z)
    exact congrArg Prod.fst (inj (pos x hx) (pos y hy) eq)
  · intro dep u hu v hv eq
    obtain ⟨x,hx,rfl⟩ := lift_positive pair p u hu
    obtain ⟨y,hy,rfl⟩ := lift_positive pair p v hv
    exact Prod.ext (dep x y hx hy eq) eq

theorem predict_iff (bath : ThermalBath) (blank : A) :
    ClearGiven bath p first later blank 0 ↔ Predicts p first later := by
  rw [clear_given_iff,← le_div_iff₀' bath.kT_pos,zero_div,sub_nonpos,entropy_iff]

omit [Fintype A] [DecidableEq A] in
theorem predicts_recoverable (full : ∀ x, 0 < p.prob x) [Nonempty A] (T : X → X) :
    Predicts p first (first ∘ T) ↔ Recoverable T first := by
  rw [recoverable_iff_not_oneWay]
  constructor
  · rintro dep ⟨x,y,ne,eq⟩
    exact ne (dep x y (full x) (full y) eq)
  · intro no x y _ _ eq
    exact by_contra fun ne => no ⟨x,y,ne,eq⟩

theorem recoverable_iff (bath : ThermalBath) (blank : A) (full : ∀ x, 0 < p.prob x)
    (T : X → X) :
    ClearGiven bath p first (first ∘ T) blank 0 ↔ Recoverable T first := by
  let : Nonempty A := ⟨blank⟩
  rw [predict_iff,predicts_recoverable p first full]

theorem clock_zero_iff (bath : ThermalBath) (blank : A) (full : ∀ x, 0 < p.prob x)
    (W : ForwardWhole X) (onto : Function.Surjective W.T) :
    ClearGiven bath p first (first ∘ W.T) blank 0 ↔
      ∀ t, (cutCount W (descRecord first) blank).count t = 0 := by
  let : Nonempty A := ⟨blank⟩
  rw [recoverable_iff p first bath blank full,recoverable_iff_not_oneWay,
    desc_count_zero_iff W onto]

/-- After initialisation, each description-clock step is positive
exactly when retaining the new description leaves positive conditional
entropy in the old one. -/
theorem tick_iff_loss (full : ∀ x, 0 < p.prob x) (W : ForwardWhole X)
    (onto : Function.Surjective W.T) (blank : A) (k : ℕ) :
    0 < (cutCount W (descRecord first) blank).elapsed (k+1) (k+1+1) ↔
      shannonEntropy (pushDist (first ∘ W.T) p) <
        shannonEntropy (pushDist (fun x => (first x,first (W.T x))) p) := by
  let : Nonempty A := ⟨blank⟩
  rw [desc_tick_iff_oneWay W onto,← not_le]
  change OneWay W.T first ↔ ¬ (shannonEntropy (pushDist
    (fun x => (first x,(first ∘ W.T) x)) p) ≤ shannonEntropy (pushDist (first ∘ W.T) p))
  rw [entropy_iff,predicts_recoverable p first full,recoverable_iff_not_oneWay,not_not]

#print axioms entropy_iff
#print axioms predicts_recoverable
#print axioms tick_iff_loss
#print axioms clear_given_iff
#print axioms predict_iff
#print axioms recoverable_iff
#print axioms clock_zero_iff

section History

variable {R L : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
  {bath : ThermalBath} (H : HorizonRecord bath R L)

/-- A path uses the support of each local joint law. A separate joint
law on complete histories could impose further restrictions.
The list stores the most recent record and label first. -/
inductive Path (p : ℕ) : ℕ → List (R × L) → R → Prop
  | start (r) : Path p 0 [] r
  | step {m xs} (z : R × L) (past : Path p m xs z.1)
      (pos : 0 < (H.joint (p+m)).prob z) :
      Path p (m+1) (z :: xs) (H.absorb (p+m) z)

def UniquePast (p m : ℕ) :=
  ∀ r xs ys, Path H p m xs r → Path H p m ys r → xs = ys

theorem path_exists (p m : ℕ) (r : R) (pos : 0 < (H.record (p+m)).prob r) :
    ∃ xs, Path H p m xs r := by
  induction m generalizing r with
  | zero => exact ⟨[],.start r⟩
  | succ m ih =>
    rw [← Nat.add_assoc,H.record_succ] at pos
    obtain ⟨z,hz,rfl⟩ := lift_positive _ _ _ pos
    obtain ⟨xs,hxs⟩ := ih z.1 (hz.trans_le (le_pushDist_prob Prod.fst _ z))
    exact ⟨_,.step z hxs hz⟩

theorem past_step (p m : ℕ) :
    UniquePast H p (m+1) ↔ UniquePast H p m ∧
      Predicts (H.joint (p+m)) id (H.absorb (p+m)) := by
  constructor
  · intro h
    constructor
    · intro r xs ys hx hy
      by_cases hm : m = 0
      · subst m
        cases hx
        cases hy
        rfl
      have pos : 0 < (H.record (p+m)).prob r := by
        cases hx with
        | start => contradiction
        | step z _ hz =>
          rw [← Nat.add_assoc,H.record_succ]
          exact hz.trans_le (le_pushDist_prob _ _ _)
      obtain ⟨z,hz,eq⟩ := lift_positive Prod.fst (H.joint (p+m)) r pos
      change z.1 = r at eq
      subst r
      exact (List.cons.inj (h _ _ _ (.step z hx hz) (.step z hy hz))).2
    · intro x y hx hy eq
      obtain ⟨xs,px⟩ := path_exists H p m x.1 (hx.trans_le (le_pushDist_prob Prod.fst _ x))
      obtain ⟨ys,py⟩ := path_exists H p m y.1 (hy.trans_le (le_pushDist_prob Prod.fst _ y))
      exact (List.cons.inj (h _ _ _ (.step x px hx) (eq.symm ▸ Path.step y py hy))).1
  · rintro ⟨past,dep⟩ r xs ys hx hy
    cases hx with
    | step x px hx =>
      generalize eq : H.absorb (p+m) x = r at hy
      cases hy with
      | step y py hy =>
        have same : x = y := dep x y hx hy eq
        subst y
        rw [past _ _ _ px py]

private theorem step_inj (k : ℕ) :
    Predicts (H.joint k) id (H.absorb k) ↔
      Set.InjOn (H.absorb k) {x | 0 < (H.joint k).prob x} :=
  ⟨fun h x hx y hy => h x y hx hy, fun h _ _ hx hy => h hx hy⟩

theorem unique_iff (p q : ℕ) (hpq : p ≤ q) :
    UniquePast H p (q-p) ↔ H.MergeFree p q := by
  induction q, hpq using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self,HorizonRecord.MergeFree,Finset.Ico_self,Finset.notMem_empty,
      IsEmpty.forall_iff,implies_true,iff_true]
    intro r xs ys hx hy
    cases hx
    cases hy
    rfl
  | succ q le ih =>
    rw [Nat.succ_sub le,past_step,Nat.add_sub_of_le le,ih,step_inj,
      ← H.merged_eq_zero_iff_injOn,H.mergeFree_iff,H.mergeFree_iff]
    unfold HorizonRecord.mergedInfo
    rw [Finset.sum_Ico_succ_top le]
    exact (add_eq_zero_iff_of_nonneg (H.mergedInfo_nonneg p q) (H.merged_nonneg q)).symm

def Decodes (p q : ℕ) :=
  ∃ read : R → List (R × L), ∀ r xs, Path H p (q-p) xs r → read r = xs

theorem decodes_iff_unique (p q : ℕ) :
    Decodes H p q ↔ UniquePast H p (q-p) := by
  classical
  constructor
  · rintro ⟨read,ok⟩ r xs ys hx hy
    exact (ok r xs hx).symm.trans (ok r ys hy)
  · intro h
    refine ⟨fun r => if a : ∃ xs, Path H p (q-p) xs r then a.choose else [],?_⟩
    intro r xs hx
    have a : ∃ ys, Path H p (q-p) ys r := ⟨xs,hx⟩
    simp only [dite_eq_left a]
    exact h _ _ _ a.choose_spec hx

/-- At fixed endpoints, a single decoder can recover every supported
path exactly when each absorption can clear its input at zero budget
given the output. The blank is arbitrary and fixed across steps. -/
theorem decode_iff (p q : ℕ) (hpq : p ≤ q) (blank : R × L) :
    Decodes H p q ↔
      ∀ k ∈ Finset.Ico p q, ClearGiven bath (H.joint k) id (H.absorb k) blank 0 := by
  rw [decodes_iff_unique,unique_iff H p q hpq,H.mergeFree_iff_injOn]
  simp only [predict_iff,step_inj]

theorem heat_of_ambiguity (p q : ℕ) (hpq : p ≤ q) (ambiguous : ¬ Decodes H p q) :
    0 < H.heat p q := by
  rw [decodes_iff_unique,unique_iff H p q hpq,H.mergeFree_iff] at ambiguous
  exact lt_of_lt_of_le (mul_pos bath.kT_pos
    (lt_of_le_of_ne (H.mergedInfo_nonneg p q) (Ne.symm ambiguous))) (H.heat_ge_merged p q)

/-- Each update clears a copy of the input pair while retaining its
absorbed output. The budget sums the separate step costs. It need
not equal the heat of the original implementation. -/
def Budgets (p q : ℕ) : Set ℝ :=
  {B | ∃ (blank : R × L) (Q : ℕ → ℝ),
    (∀ k ∈ Finset.Ico p q, ClearGiven bath (H.joint k) id (H.absorb k) blank (Q k)) ∧
    ∑ k ∈ Finset.Ico p q, Q k ≤ B}

theorem clear_step (k : ℕ) (blank : R × L) (Q : ℝ) :
    ClearGiven bath (H.joint k) id (H.absorb k) blank Q ↔ bath.kT * H.merged k ≤ Q := by
  have inj : Function.Injective (fun x => (id x,H.absorb k x)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [clear_given_iff,(shannonEntropy_push_eq_iff_injOn _ _).mpr inj.injOn,
    HorizonRecord.merged,H.record_succ]

theorem minimum_budget (p q : ℕ) : IsLeast (Budgets H p q) (bath.kT * H.mergedInfo p q) := by
  unfold HorizonRecord.mergedInfo
  rw [Finset.mul_sum]
  constructor
  · obtain ⟨blank,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((H.joint p).sum_eq_one.trans_ne one_ne_zero)
    exact ⟨blank,fun k => bath.kT * H.merged k,fun k _ => (clear_step H k blank _).mpr le_rfl,
      le_rfl⟩
  · rintro B ⟨blank,Q,h,le⟩
    exact (Finset.sum_le_sum fun k hk => (clear_step H k blank _).mp (h k hk)).trans le

/-- No saturation assumption. The change in unused capacity is
measured in nats. Its thermal value is the optimal budget exactly
when capacity growth matches incoming conditional information. -/
theorem growth_iff_minimum {p q : ℕ} (le : p ≤ q) :
    H.cap q - H.cap p = H.condInfo p q ↔
      IsLeast (Budgets H p q) (bath.kT * (H.deficit q - H.deficit p)) := by
  have ledger := H.growth_sub_info_eq le
  constructor
  · intro eq
    rw [show H.deficit q - H.deficit p = H.mergedInfo p q by linarith]
    exact minimum_budget H p q
  · intro h
    have eq := mul_left_cancel₀ bath.kT_pos.ne' (h.unique (minimum_budget H p q))
    linarith

theorem balanced_decodes {p q : ℕ} (le : p ≤ q)
    (balance : H.cap q - H.cap p = H.condInfo p q) :
    Decodes H p q ↔ H.deficit q = H.deficit p := by
  rw [decodes_iff_unique,unique_iff H p q le,H.mergeFree_iff]
  have ledger := H.growth_sub_info_eq le
  constructor <;> intro h <;> linarith

/-- Reuse the same input laws, absorption maps, blank slot and capacity.
Only the second-law processes change. The construction specifies all
steps at once, independently of which interval will be inspected. -/
def efficient : HorizonRecord bath R L :=
  { H with
    proc := fun k => tightProcess bath (H.joint k)
      ((H.record (k+1)).prod (ProbDist.pointMass H.slot))
    initial_eq := fun _ => rfl
    final_eq := fun _ => rfl }

def SameRecord (G : HorizonRecord bath R L) :=
  G.joint = H.joint ∧ G.absorb = H.absorb ∧ G.slot = H.slot ∧ G.cap = H.cap

theorem efficient_same : SameRecord H (efficient H) := ⟨rfl,rfl,rfl,rfl⟩

theorem efficient_heat (p q : ℕ) :
    (efficient H).heat p q = bath.kT * H.mergedInfo p q := by
  unfold CorrRecordHistory.heat HorizonRecord.mergedInfo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change bath.kT * (shannonEntropy (H.joint k) -
    shannonEntropy ((H.record (k+1)).prod (ProbDist.pointMass H.slot))) = _
  rw [shannonEntropy_prod,shannonEntropy_pointMass,add_zero,HorizonRecord.merged]

theorem least_heat (p q : ℕ) :
    IsLeast {Q | ∃ G, SameRecord H G ∧ G.heat p q = Q} ((efficient H).heat p q) := by
  refine ⟨⟨efficient H,efficient_same H,rfl⟩,?_⟩
  rintro Q ⟨G,⟨laws,_,_,_⟩,rfl⟩
  rw [efficient_heat]
  have eq : G.mergedInfo p q = H.mergedInfo p q := by
    simp only [HorizonRecord.mergedInfo,HorizonRecord.merged,CorrRecordHistory.record,laws]
  rw [← eq]
  exact G.heat_ge_merged p q

/-- Clearing copies and implementing the actual absorption have the
same upper budgets, including equality. -/
theorem budget_iff_implementation (p q : ℕ) (Q : ℝ) :
    Q ∈ Budgets H p q ↔ ∃ G, SameRecord H G ∧ G.heat p q ≤ Q := by
  have same : IsLeast (Budgets H p q) ((efficient H).heat p q) := by
    rw [efficient_heat]
    exact minimum_budget H p q
  constructor
  · intro h
    exact ⟨efficient H,efficient_same H,same.2 h⟩
  · rintro ⟨G,spec,le⟩
    obtain ⟨blank,c,steps,total⟩ := same.1
    exact ⟨blank,c,steps,total.trans (((least_heat H p q).2 ⟨G,spec,rfl⟩).trans le)⟩

#print axioms efficient_same
#print axioms efficient_heat
#print axioms least_heat
#print axioms budget_iff_implementation

open HorizonPencil Jacobson Matrix

def PencilBudget (P : PencilRecord) :=
  IsLeast (Budgets P.hist P.p P.q) (P.bath.kT * (P.hist.deficit P.q - P.hist.deficit P.p))

theorem pencil_decodes (P : PencilRecord) (h : PencilBudget P) :
    Decodes P.hist P.p P.q ↔ P.hist.deficit P.q = P.hist.deficit P.p :=
  balanced_decodes P.hist P.hpq ((growth_iff_minimum P.hist P.hpq).mpr h)

/-- The existing geometric and matter hypotheses remain. Neither
endpoint needs to saturate its capacity. -/
theorem einstein_iff_minimum {d : ℕ} {M ι : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (loss : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (loss x).Reversible)
    (cut : ∀ x, HorizonCut (loss x) (C x)) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → PencilBudget ((cut x).pencil k) := by
  rw [← balance_iff_einstein hd F loss C hσ hCσ hR]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun hk => ?_
  exact ((cut x).balance_at_iff hk).trans (growth_iff_minimum _ ((cut x).pencil k).hpq)

section Implementation

variable {d : ℕ} {ι : Type*} {G : HorizonGeometry d} {lost : LostRegistrars G ι}
  {sectionData : CrossSection G} (cut : HorizonCut lost sectionData)

/-- Use the same pencils and endpoints with the efficient process on
each record. Both capacity identifications and the flux label law
are inherited definitionally. -/
def efficientCut : HorizonCut lost sectionData where
  pencil k := { cut.pencil k with hist := efficient (cut.pencil k).hist }
  capacity_start := cut.capacity_start
  capacity_stop := cut.capacity_stop
  labels_are_lost := cut.labels_are_lost

theorem efficientCut_heat (k : Fin d → ℝ) :
    (efficientCut cut).heat k = (cut.pencil k).bath.kT * cut.merged k :=
  efficient_heat _ _ _

theorem efficientCut_le (k : Fin d → ℝ) : (efficientCut cut).heat k ≤ cut.heat k := by
  rw [efficientCut_heat]
  exact (cut.pencil k).hist.heat_ge_merged _ _

theorem pencil_iff_heat (k : Fin d → ℝ) :
    PencilBudget (cut.pencil k) ↔
      (efficientCut cut).heat k = (cut.pencil k).bath.kT *
        (cut.deficitStop k - (cut.pencil k).hist.deficit (cut.pencil k).p) := by
  let P := cut.pencil k
  have least : IsLeast (Budgets P.hist P.p P.q) ((efficientCut cut).heat k) := by
    rw [efficientCut_heat]
    exact minimum_budget _ _ _
  constructor
  · exact fun h => least.unique h
  · intro eq
    rw [eq] at least
    exact least

end Implementation

/-- Under the same field and matter hypotheses, use the heat of
one specified implementation on every pencil. No saturation or
efficiency of the originally supplied processes is assumed. -/
theorem einstein_iff_heat {d : ℕ} {M ι : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (loss : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (loss x).Reversible)
    (cut : ∀ x, HorizonCut (loss x) (C x)) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k →
        let P := (cut x).pencil k
        (efficientCut (cut x)).heat k = P.bath.kT * (P.hist.deficit P.q - P.hist.deficit P.p) := by
  rw [einstein_iff_minimum hd F loss C hσ hCσ hR cut]
  exact forall_congr' fun x => forall_congr' fun k =>
    forall_congr' fun _ => pencil_iff_heat (cut x) k

#print axioms efficientCut_heat
#print axioms efficientCut_le
#print axioms pencil_iff_heat
#print axioms einstein_iff_heat

#print axioms pencil_decodes
#print axioms clear_step
#print axioms minimum_budget
#print axioms growth_iff_minimum
#print axioms balanced_decodes
#print axioms einstein_iff_minimum

/-- Under the existing field, flux, common density, reversible emitter,
capacity and label assumptions, with saturation at both endpoints,
Einstein's equation is equivalent to terminal recovery on each null
pencil. Each decoder may depend on the point and the pencil. -/
theorem einstein_iff_decodes {d : ℕ} {M ι : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (loss : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (loss x).Reversible)
    (cut : ∀ x, HorizonCut (loss x) (C x))
    (hs : ∀ x k, IsNull k → (cut x).SaturatedStart k)
    (hq : ∀ x k, IsNull k → (cut x).SaturatedStop k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → Decodes ((cut x).pencil k).hist ((cut x).pencil k).p
        ((cut x).pencil k).q := by
  rw [← balance_iff_einstein hd F loss C hσ hCσ hR]
  refine forall_congr' fun x => ((cut x).balance_iff_mergeFree_of_saturated (hs x) (hq x)).trans ?_
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  let P := (cut x).pencil k
  exact ((decodes_iff_unique P.hist P.p P.q).trans (unique_iff P.hist P.p P.q P.hpq)).symm

#print axioms lift_positive
#print axioms path_exists
#print axioms past_step
#print axioms step_inj
#print axioms unique_iff
#print axioms decodes_iff_unique
#print axioms decode_iff
#print axioms heat_of_ambiguity
#print axioms einstein_iff_decodes

end History

end
end Unification.RegistrationCore.RecordRecovery
