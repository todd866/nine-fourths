import Games.Replicator
import Unification.Anthro.Price
import Unification.CodeLayerGeometry
import Unification.FeedbackBound
import Unification.Spine
import Unification.StatAudit.Basic

/-!
# Which code forms?

At the same capacity, different records answer different queries. A reliable cue
improves accuracy, and a strictly fitter code spreads from any positive share.

**THESIS.** A code forms at a finite cut. Selection among the groups that share
a code settles which code forms. Coordination makes initial shares matter, and
between-group selection can outweigh losses within every group. Thus history
and group structure can affect the outcome even when payoffs are held fixed.

The oscillator, collision and history counts come from the imported modules.
The accuracy comparisons, takeover and coordination limits are proved here.
The group decomposition and sign criterion come from Anthro.Price.
-/

noncomputable section
namespace Unification.CodeSelection

open Finset Filter Topology Landauer FeedbackBound Games.Core Games.Replicator Anthro.Price

abbrev Bits := Bool × Bool

/-- The two possible queries, also used as the two projection records. -/
def bit (q : Bool) (s : Bits) := if q then s.1 else s.2

/-- A decoder lists its two answers for each possible message. -/
def hits (s t : Bits) : ℕ :=
  (if s.1 = t.1 then 1 else 0) + (if s.2 = t.2 then 1 else 0)

def fixedScore (r : Bits → Bool) (d : Bool → Bits) : ℝ :=
  ((hits (false,false) (d (r (false,false))) + hits (false,true) (d (r (false,true))) +
    hits (true,false) (d (r (true,false))) + hits (true,true) (d (r (true,true))) : ℕ) : ℝ) / 8

/-- Proved. The four states and two queries give at most six correct answers. -/
theorem fixed_bound (r : Bits → Bool) (d : Bool → Bits) : fixedScore r d ≤ 3 / 4 := by
  have count : ∀ (a b c e : Bool) (u v : Bits),
      hits (false,false) (if a then u else v) + hits (false,true) (if b then u else v) +
      hits (true,false) (if c then u else v) + hits (true,true) (if e then u else v) ≤ 6 := by
    decide +kernel
  have h := count (r (false,false)) (r (false,true)) (r (true,false)) (r (true,true))
    (d true) (d false)
  have hd (i : Bool) : (if i then d true else d false) = d i := by cases i <;> rfl
  simp only [hd] at h
  unfold fixedScore
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  norm_num
  exact_mod_cast h

/-- Proved. Keeping the first bit attains the bound. -/
theorem fixed_attained : fixedScore (bit true) (fun b => (b,b)) = 3 / 4 := by
  norm_num [fixedScore, hits, bit]

/-- Proved. Either projection leaves a blind spot for the other query. -/
theorem missed_query (c : Bool) :
    StatAudit.BlindSpot (bit c) (fun s => bit (!c) s = true) := by
  cases c
  · exact StatAudit.BlindSpot.ofPair (true,false) (false,false) rfl rfl (by decide)
  · exact StatAudit.BlindSpot.ofPair (false,true) (false,false) rfl rfl (by decide)

/-- Following the named projection and returning its bit. The cue is correct
with probability p for each query, independently of the state. -/
def cueScore (p : ℝ) : ℝ :=
  let accuracy (q c : Bool) := (∑ s : Bits, if bit c s = bit q s then (1 : ℝ) else 0) / 4
  (p * (accuracy true true + accuracy false false) +
    (1 - p) * (accuracy true false + accuracy false true)) / 2

/-- Proved. A wrong projection still answers correctly half the time. -/
theorem cue_score (p : ℝ) : cueScore p = (1 + p) / 2 := by
  simp only [cueScore, Bits, Fintype.sum_prod_type, Fintype.sum_bool, bit]
  norm_num
  ring

/-- Proved. Following the cue beats all fixed strategies precisely above chance. -/
theorem cue_threshold (p : ℝ) :
    ((∀ r d, fixedScore r d < cueScore p) ↔ 1 / 2 < p) ∧
    (cueScore p = 3 / 4 ↔ p = 1 / 2) ∧ (cueScore p < 3 / 4 ↔ p < 1 / 2) := by
  rw [cue_score]
  refine ⟨⟨fun h => ?_, fun hp r d => ?_⟩, ?_, ?_⟩
  · linarith [h (bit true) (fun b => (b,b)), fixed_attained]
  · linarith [fixed_bound r d]
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

section Finite
variable {S Q C A : Type*} [Fintype S] [Fintype Q] [Fintype C] [Fintype A]
  [DecidableEq S] [DecidableEq C] [DecidableEq A] [Nonempty A] {k : ℕ} [NeZero k]

/-- Maximum over a finite nonempty set of choices. -/
def best {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :=
  univ.sup' univ_nonempty f

/-- Proved. Every available choice is bounded by the maximum. -/
theorem le_best {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (i : I) :
    f i ≤ best f := le_sup' f (mem_univ i)

/-- Proved. A uniform bound applies to the maximum. -/
theorem best_le {I : Type*} [Fintype I] [Nonempty I] {f : I → ℝ} {b : ℝ}
    (h : ∀ i, f i ≤ b) : best f ≤ b := sup'_le _ _ fun i _ => h i

variable (μ : ProbDist S) (query : Q → S → A)

/-- The decoder knows the query and the chosen record. State sampling is
independent of the joint query and cue draw. -/
def accuracy (r : S → Fin k) (q : Q) : ℝ :=
  best fun d : Fin k → A => ∑ s, if d (r s) = query q s then μ.prob s else 0

def recordValue (π : ProbDist Q) (r : S → Fin k) : ℝ :=
  ∑ q, π.prob q * accuracy μ query r q

def fixedValue (k : ℕ) [NeZero k] (π : ProbDist Q) :=
  best (recordValue (k := k) μ query π)

def adaptiveValue (k : ℕ) [NeZero k] (ρ : ProbDist (Q × C)) :=
  best fun r : C → S → Fin k => ∑ c, ∑ q, ρ.prob (q,c) * accuracy μ query (r c) q

/-- Proved. A constant policy ignores the cue. -/
theorem fixed_le_adaptive (ρ : ProbDist (Q × C)) :
    fixedValue μ query k (fstMarginal ρ) ≤ adaptiveValue μ query k ρ := by
  apply best_le
  intro r
  unfold recordValue
  simp only [fstMarginal, sum_mul]
  rw [sum_comm]
  exact le_best (fun t : C → S → Fin k =>
    ∑ c, ∑ q, ρ.prob (q,c) * accuracy μ query (t c) q) (fun _ => r)

/-- Proved. Independent cues only mix fixed strategies. -/
theorem independent_value (ρ : ProbDist (Q × C)) (h : mutualInfo ρ = 0) :
    adaptiveValue μ query k ρ = fixedValue μ query k (fstMarginal ρ) := by
  refine le_antisymm (best_le fun r => ?_) (fixed_le_adaptive μ query ρ)
  have hp (q : Q) (c : C) : ρ.prob (q,c) =
      (fstMarginal ρ).prob q * (sndMarginal ρ).prob c :=
    congrArg (fun p : ProbDist (Q × C) => p.prob (q,c)) ((mutualInfo_eq_zero_iff ρ).mp h)
  calc
    _ = ∑ c, (sndMarginal ρ).prob c * recordValue μ query (fstMarginal ρ) (r c) := by
      apply sum_congr rfl
      intro c _
      rw [recordValue, mul_sum]
      exact sum_congr rfl fun q _ => by rw [hp]; ring
    _ ≤ ∑ c, (sndMarginal ρ).prob c * fixedValue μ query k (fstMarginal ρ) :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (le_best (recordValue μ query (fstMarginal ρ)) (r c)) ((sndMarginal ρ).nonneg c)
    _ = _ := by rw [← sum_mul, (sndMarginal ρ).sum_eq_one, one_mul]

end Finite

section Dynamics
variable {I : Type*} [Fintype I] {f : I → ℝ} (hf : ∀ i, 0 < f i)

/-- Each row has constant payoff against all partners. -/
def selection (x : ProbDist I) : ProbDist I :=
  discreteReplicatorStep (⟨fun i _ => f i⟩ : SymmetricGame I) (fun i _ => hf i) x

include hf in
/-- Proved. Positive payoffs have positive mean. -/
theorem mean_pos (x : ProbDist I) : 0 < wMean univ x.prob f := by
  have h := expectedPayoff_pos_of_pos (G := (⟨fun i _ => f i⟩ : SymmetricGame I))
    (fun i _ => hf i) x
  simpa [SymmetricGame.expectedPayoff, bilinearPayoff_eq_sum_rowPayoff, rowPayoff,
    ← mul_sum, x.sum_eq_one, wMean] using h

/-- Proved. The game update reduces to proportional selection. -/
theorem selection_prob (x : ProbDist I) (i : I) :
    (selection hf x).prob i = x.prob i * f i / wMean univ x.prob f := by
  simp [selection, discreteReplicatorStep, SymmetricGame.expectedPayoff,
    bilinearPayoff_eq_sum_rowPayoff, rowPayoff, ← mul_sum, x.sum_eq_one, wMean]

/-- Proved. The change in mean payoff has the sign of the variance. -/
theorem mean_nondecreasing (x : ProbDist I) :
    wMean univ x.prob f ≤ wMean univ (selection hf x).prob f := by
  have hm := mean_pos hf x
  have hv : 0 ≤ wMean univ x.prob f * traitChange univ x.prob f f f := by
    rw [price_equation_faithful x.sum_eq_one hm.ne']
    exact wVar_nonneg (fun i _ => x.nonneg i) f
  have he : wMean univ (selection hf x).prob f = descendantMean univ x.prob f f := by
    unfold descendantMean wMean
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [selection_prob]; unfold wMean; ring
  rw [he]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hv hm)

/-- Proved. Every rival's share relative to the leader decays geometrically. -/
theorem takeover (x : ProbDist I) (i : I) (hi : 0 < x.prob i)
    (hmax : ∀ j, j ≠ i → f j < f i) :
    Tendsto (fun n => ((selection hf)^[n] x).prob i) atTop (𝓝 1) := by
  classical
  let y := fun n => (selection hf)^[n] x
  have decay (j : I) (hj : j ≠ i) : Tendsto (fun n => (y n).prob j) atTop (𝓝 0) := by
    let R := fun n : ℕ => x.prob j / x.prob i * (f j / f i) ^ n
    have rel (n : ℕ) : (y n).prob j = (y n).prob i * R n := by
      induction n with
      | zero => simp [y, R]; field_simp
      | succ n ih =>
        have step : y (n+1) = selection hf (y n) := Function.iterate_succ_apply' _ _ _
        rw [step, selection_prob, selection_prob, ih]
        have hr : R (n+1) = R n * (f j / f i) := by unfold R; rw [pow_succ, mul_assoc]
        rw [hr]
        field_simp [(hf i).ne', (mean_pos hf (y n)).ne']
    have lim : Tendsto R atTop (𝓝 0) := by
      simpa [R] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hf j).le (hf i).le) ((div_lt_one (hf i)).mpr (hmax j hj))).const_mul
          (x.prob j / x.prob i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (y n).nonneg j) fun n => ?_
    rw [rel]
    exact mul_le_of_le_one_left (mul_nonneg (div_nonneg (x.nonneg j) hi.le)
      (pow_nonneg (div_nonneg (hf j).le (hf i).le) n)) ((y n).prob_le_one i)
  have hs : Tendsto (fun n => ∑ j ∈ univ.erase i, (y n).prob j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (univ.erase i) (fun j hj => decay j (mem_erase.mp hj).1)
  have h : Tendsto (fun n => 1 - ∑ j ∈ univ.erase i, (y n).prob j) atTop (𝓝 1) := by
    simpa using hs.const_sub 1
  apply h.congr
  intro n
  exact sub_eq_of_eq_add ((y n).sum_eq_one.symm.trans
    (add_sum_erase univ (y n).prob (mem_univ i)).symm)

end Dynamics

section Convention

/-- A partner matches the first type with probability x and the second with
probability 1-x. Mismatches pay zero. -/
def coord (a b x : ℝ) := a * x ^ 2 / (a * x ^ 2 + b * (1 - x) ^ 2)

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

/-- Proved. The normalizer is positive even at the endpoints. -/
theorem coord_pos (x : ℝ) : 0 < a * x ^ 2 + b * (1 - x) ^ 2 := by
  by_cases h : x = 0
  · simpa [h] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h))
      (mul_nonneg hb.le (sq_nonneg _))

/-- Proved. The two pure populations and the indifference share are all the equilibria. -/
theorem coord_fixed (x : ℝ) :
    coord a b x = x ↔ x = 0 ∨ x = 1 ∨ x = b / (a+b) := by
  rw [coord, div_eq_iff (coord_pos ha hb x).ne', eq_div_iff (add_pos ha hb).ne',
    ← sub_eq_zero, show a * x ^ 2 - x * (a * x ^ 2 + b * (1-x)^2) =
      x * ((1-x) * (x * (a+b) - b)) by ring, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- Proved. Above indifference the first share grows monotonically to one. -/
theorem coord_above {x : ℝ} (hx : b / (a+b) < x) (hx1 : x ≤ 1) :
    Monotone (fun n => (coord a b)^[n] x) ∧
    Tendsto (fun n => (coord a b)^[n] x) atTop (𝓝 1) := by
  have up (t : ℝ) (ht : b / (a+b) < t) (ht1 : t ≤ 1) :
      t ≤ coord a b t ∧ coord a b t ≤ 1 := by
    have ht0 := lt_trans (div_pos hb (add_pos ha hb)) ht
    rw [coord, le_div_iff₀ (coord_pos ha hb t), div_le_one (coord_pos ha hb t)]
    constructor
    · have h := mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ht1))
        (sub_nonneg.mpr ((div_lt_iff₀ (add_pos ha hb)).mp ht).le)
      nlinarith only [h]
    · exact le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _))
  let y := fun n => (coord a b)^[n] x
  have step (n : ℕ) : y (n+1) = coord a b (y n) := Function.iterate_succ_apply' _ _ _
  have bounds (n : ℕ) : b / (a+b) < y n ∧ y n ≤ 1 := by
    induction n with
    | zero => exact ⟨hx, hx1⟩
    | succ n ih =>
      rw [step]
      have h := up _ ih.1 ih.2
      exact ⟨ih.1.trans_le h.1, h.2⟩
  have mono : Monotone y := monotone_nat_of_le_succ fun n => by
    rw [step]
    exact (up _ (bounds n).1 (bounds n).2).1
  have bd : BddAbove (Set.range y) := ⟨1, by rintro _ ⟨n,rfl⟩; exact (bounds n).2⟩
  let L := ⨆ n, y n
  have lim : Tendsto y atTop (𝓝 L) := tendsto_atTop_ciSup mono bd
  have cont : Continuous (coord a b) := by
    have hfirst : Continuous (fun t : ℝ => a * t ^ 2) := by fun_prop
    have hsecond : Continuous (fun t : ℝ => b * (1 - t) ^ 2) := by fun_prop
    exact hfirst.div (hfirst.add hsecond) fun t => (coord_pos ha hb t).ne'
  have shifted : Tendsto (fun n => y (n+1)) atTop (𝓝 L) :=
    lim.comp (tendsto_add_atTop_nat 1)
  have fix : coord a b L = L :=
    tendsto_nhds_unique (((cont.tendsto L).comp lim).congr fun n => (step n).symm) shifted
  have hL : b / (a+b) < L := hx.trans_le (le_ciSup bd 0)
  have h1 := ((coord_fixed ha hb L).mp fix).resolve_left
    (ne_of_gt ((div_pos hb (add_pos ha hb)).trans hL))
  exact ⟨mono, (h1.resolve_right hL.ne') ▸ lim⟩

/-- Proved. Relabelling the partners exchanges the two basins. -/
theorem coord_below {x : ℝ} (hx0 : 0 ≤ x) (hx : x < b / (a+b)) :
    Antitone (fun n => (coord a b)^[n] x) ∧
    Tendsto (fun n => (coord a b)^[n] x) atTop (𝓝 0) := by
  have h : a / (b+a) < 1-x := by
    rw [div_lt_iff₀ (add_pos hb ha)]
    linarith [(lt_div_iff₀ (add_pos ha hb)).mp hx]
  obtain ⟨mono, lim⟩ := coord_above hb ha h (by linarith)
  have swap (n : ℕ) : (coord a b)^[n] x = 1 - (coord b a)^[n] (1-x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      unfold coord
      rw [sub_sub_cancel, one_sub_div (coord_pos hb ha _).ne', add_sub_cancel_left, add_comm]
  simp_rw [swap]
  exact ⟨fun _ _ hmn => sub_le_sub_left (mono hmn) _, by simpa using lim.const_sub 1⟩

/-- Proved. Two interior starts with identical payoffs reach different conventions. -/
theorem convention_history :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧
      Tendsto (fun n => (coord a b)^[n] x) atTop (𝓝 0) ∧
      Tendsto (fun n => (coord a b)^[n] y) atTop (𝓝 1) := by
  have h0 := div_pos hb (add_pos ha hb)
  have h1 : b / (a+b) < 1 := (div_lt_one (add_pos ha hb)).mpr (by linarith)
  obtain ⟨x,hx,hx'⟩ := exists_between h0
  obtain ⟨y,hy,hy'⟩ := exists_between h1
  exact ⟨x,y,hx,hx'.trans hy,hy',(coord_below ha hb hx.le hx').2,
    (coord_above ha hb hy hy'.le).2⟩

end Convention

section Groups

/-- Mean offspring per group member when carriers earn u and the rest earn v. -/
def groupFitness (z u v : ℝ) := z * u + (1-z) * v

/-- Proved. For relative group sizes q, group fitness w and frequencies
z before and z' after reproduction, the mean change splits into between
and within terms. The sign test compares covariance to the within loss.
At individual resolution these are exactly the terms in
`multilevel_price_recursive` and `costly_trait_rises_iff`. -/
theorem multilevel_selection {G : Type*} [Fintype G] (q : ProbDist G)
    (w z z' : G → ℝ) (hw : 0 < wMean univ q.prob w) :
    traitChange univ q.prob w z z' =
      wCov univ q.prob w z / wMean univ q.prob w +
      transmissionTerm univ q.prob w z z' / wMean univ q.prob w ∧
    (0 < traitChange univ q.prob w z z' ↔
      -transmissionTerm univ q.prob w z z' < wCov univ q.prob w z) := by
  refine ⟨price_equation_div q.sum_eq_one hw.ne' z z', ?_⟩
  rw [← mul_pos_iff_of_pos_left hw, price_equation q.sum_eq_one hw.ne' z z']
  constructor <;> intro h <;> linarith

/-- Proved. In two equally large groups carriers earn one unit less than
noncarriers. Both frequencies fall, yet the pooled frequency rises from
one half to seventeen thirtieths after weighting by offspring counts. -/
theorem binary_reversal :
    let q := fun _ : Bool => (1 : ℝ) / 2
    let z := fun g : Bool => if g then (4 : ℝ) / 5 else 1 / 5
    let u := fun g : Bool => if g then (4 : ℝ) else 1
    let v := fun g => u g + 1
    let w := fun g => groupFitness (z g) (u g) (v g)
    let next := fun g => z g * u g / w g
    (∀ g, u g < v g ∧ next g < z g) ∧
    wMean univ q z = 1/2 ∧ descendantMean univ q w next = 17/30 ∧
    -transmissionTerm univ q w z next < wCov univ q w z := by
  intro q z u v w next
  constructor
  · intro g
    cases g <;> norm_num [next, w, groupFitness, u, v, z]
  · norm_num [descendantMean, transmissionTerm, wCov, wMean, Fintype.sum_bool,
      q, next, w, groupFitness, u, v, z]

end Groups

/-- The two competitors follow the cue or use the optimal fixed projection. -/
def codePayoff (p : ℝ) (i : Bool) :=
  if i then cueScore p else fixedScore (bit true) (fun b => (b,b))

/-- Proved. Both competitors have positive fitness above chance. -/
theorem code_positive {p : ℝ} (hp : 1/2 < p) (i : Bool) : 0 < codePayoff p i := by
  cases i <;> simp only [codePayoff, Bool.false_eq_true, ↓reduceIte, fixed_attained, cue_score] <;>
    linarith

open CodesFromCollisions CodeLayerGeometry

/-- Proved. The imported phase results rule out continuous descent and
almost-surely exclude exact alignment at the sampled times. The imported
partition and history counts apply to either projection selected by the cue.
Here the accuracy bound supplies the strict payoff gap for takeover against
the best fixed competitor. Inheritance counts histories of a given projection. -/
theorem code_formation_conditions {p : ℝ} (hp : 1/2 < p) (hp1 : p ≤ 1)
    (x : ProbDist Bool) (hx : 0 < x.prob true) (c : Bool) :
    (type_of% Spine.no_strict_phase_descent) ∧
    (type_of% Spine.exact_alignment_ae_absent) ∧
    (type_of% (codePartition_isPartition (bit c))) ∧
    (∀ r d, fixedScore r d < cueScore p) ∧ cueScore p ≤ 1 ∧
    Tendsto (fun n => ((selection (code_positive hp))^[n] x).prob true) atTop (𝓝 1) ∧
    (∀ n, (inheritedRecords (bit c) n).card = 2 ^ (n+1) ∧
      (discardedRecords (bit c) n).card ≤ 2) := by
  have gap := (cue_threshold p).1.mpr hp
  refine ⟨Spine.no_strict_phase_descent, Spine.exact_alignment_ae_absent,
    codePartition_isPartition _, gap, by rw [cue_score]; linarith,
    takeover (code_positive hp) x true hx ?_, fun n => ?_⟩
  · intro j hj
    cases j
    · exact gap (bit true) (fun b => (b,b))
    · exact (hj rfl).elim
  · have surj : Function.Surjective (bit c) := fun b => ⟨(b,b), by cases c <;> rfl⟩
    exact ⟨by simpa using card_inheritedRecords_eq_pow_of_surjective surj n,
      by simpa using card_discardedRecords_le (bit c) n⟩

end Unification.CodeSelection
