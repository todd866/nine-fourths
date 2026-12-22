import DimensionalUnification.Hangs.SecondLaw

/-!
# The floor is the limit of reversible exchanges

`SecondLaw` shows that a finite bath always takes more heat than `k_B T` times the entropy it
removes, and never blanks an uncertain record exactly. This file shows that both shortfalls can be
made as small as wanted. So "a perfect reset that wastes nothing" is the limit of finite reversible
exchanges, and `k_B T · H` is the exact price of a record, not only a bound.

1. **Exchanges compose (`ReversibleExchange.comp`, `comp_final`, `comp_heat`):** run one exchange and
   then another with a fresh bath. The result is again a reversible exchange, and the heats add.
2. **One swap (`swap_final`, `swap_heat`):** exchanging the record with a bath copy whose Gibbs state is
   `q` leaves the record in `q` and wastes exactly `k_B T · D(p ‖ q)`.
3. **Many small swaps (`path_excess`):** along a straight path of `N` steps the waste is at most a
   constant over `N`.
4. **The limit (`floor_is_the_limit`):** any record can be reset to within `ε` of blank for less than
   `k_B T · H + ε` of heat.
-/

namespace DimensionalUnification.SecondLaw

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3
open scoped BigOperators Topology

noncomputable section

universe u

/-! ## Section 1: Exchanges compose -/

section Compose

variable {S B₁ B₂ : Type*} [Fintype S] [Fintype B₁] [Fintype B₂] [Nonempty B₁] [Nonempty B₂]
variable {bath : ThermalBath}

/-- Two baths at one temperature form one bath. -/
theorem gibbsDist_add (E₁ : B₁ → ℝ) (E₂ : B₂ → ℝ) (β : ℝ) :
    gibbsDist (fun b : B₁ × B₂ => E₁ b.1 + E₂ b.2) β =
      prodDist (gibbsDist E₁ β) (gibbsDist E₂ β) := by
  have hZ : partition (fun b : B₁ × B₂ => E₁ b.1 + E₂ b.2) β =
      partition E₁ β * partition E₂ β := by
    unfold partition
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [mul_add, Real.exp_add]
  ext b
  change Real.exp (-β * (E₁ b.1 + E₂ b.2)) / _ =
    Real.exp (-β * E₁ b.1) / _ * (Real.exp (-β * E₂ b.2) / _)
  rw [hZ, mul_add, Real.exp_add, div_mul_div_comm]

omit [Nonempty B₁] [Nonempty B₂] in
theorem meanEnergy_add (E₁ : B₁ → ℝ) (E₂ : B₂ → ℝ) (J : ProbDist (B₁ × B₂)) :
    meanEnergy (fun b : B₁ × B₂ => E₁ b.1 + E₂ b.2) J =
      meanEnergy E₁ (fstMarginal J) + meanEnergy E₂ (sndMarginal J) := by
  have h1 : meanEnergy E₁ (fstMarginal J) = ∑ x : B₁ × B₂, J.prob x * E₁ x.1 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_mul Finset.univ (fun b => J.prob (a, b)) (E₁ a)
  have h2 : meanEnergy E₂ (sndMarginal J) = ∑ x : B₁ × B₂, J.prob x * E₂ x.2 := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_mul Finset.univ (fun a => J.prob (a, b)) (E₂ b)
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => mul_add _ _ _

namespace ReversibleExchange

/-- Run one exchange, then another on the same system with a fresh bath. -/
def comp (X : ReversibleExchange S B₁ bath) (Y : ReversibleExchange S B₂ bath) :
    ReversibleExchange S (B₁ × B₂) bath where
  energy b := X.energy b.1 + Y.energy b.2
  initial := X.initial
  step :=
    { toFun := fun x => ((Y.step ((X.step (x.1, x.2.1)).1, x.2.2)).1,
        ((X.step (x.1, x.2.1)).2, (Y.step ((X.step (x.1, x.2.1)).1, x.2.2)).2))
      invFun := fun x => ((X.step.symm ((Y.step.symm (x.1, x.2.2)).1, x.2.1)).1,
        ((X.step.symm ((Y.step.symm (x.1, x.2.2)).1, x.2.1)).2, (Y.step.symm (x.1, x.2.2)).2))
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable (X : ReversibleExchange S B₁ bath) (Y : ReversibleExchange S B₂ bath)

theorem comp_bathBefore : (X.comp Y).bathBefore = prodDist X.bathBefore Y.bathBefore :=
  gibbsDist_add _ _ _

theorem comp_joint_prob (s : S) (b₁ : B₁) (b₂ : B₂) :
    (X.comp Y).joint.prob (s, (b₁, b₂)) =
      X.joint.prob ((Y.step.symm (s, b₂)).1, b₁) * Y.bathBefore.prob (Y.step.symm (s, b₂)).2 := by
  change X.initial.prob _ * (X.comp Y).bathBefore.prob _ = X.initial.prob _ * _ * _
  rw [comp_bathBefore, mul_assoc]
  rfl

variable {X Y}

/-- If the second exchange starts where the first ended, the pair ends where the second ends. -/
theorem comp_final (h : Y.initial = X.final) : (X.comp Y).final = Y.final := by
  ext s
  change ∑ b : B₁ × B₂, (X.comp Y).joint.prob (s, b) = ∑ b₂, Y.joint.prob (s, b₂)
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  simp_rw [comp_joint_prob, ← Finset.sum_mul]
  change X.final.prob _ * _ = Y.initial.prob _ * _
  rw [h]

theorem comp_bathAfter_fst : fstMarginal (X.comp Y).bathAfter = X.bathAfter := by
  ext b₁
  change ∑ b₂, ∑ s, (X.comp Y).joint.prob (s, (b₁, b₂)) = ∑ s, X.joint.prob (s, b₁)
  simp_rw [comp_joint_prob]
  rw [← Fintype.sum_prod_type_right (f := fun x : S × B₂ =>
      X.joint.prob ((Y.step.symm x).1, b₁) * Y.bathBefore.prob (Y.step.symm x).2),
    Equiv.sum_comp Y.step.symm (fun x : S × B₂ => X.joint.prob (x.1, b₁) * Y.bathBefore.prob x.2),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ =>
    (Finset.mul_sum Finset.univ (fun b => Y.bathBefore.prob b) (X.joint.prob (s, b₁))).symm.trans
      (by rw [Y.bathBefore.sum_eq_one, mul_one])

theorem comp_bathAfter_snd (h : Y.initial = X.final) :
    sndMarginal (X.comp Y).bathAfter = Y.bathAfter := by
  ext b₂
  change ∑ b₁, ∑ s, (X.comp Y).joint.prob (s, (b₁, b₂)) = ∑ s, Y.joint.prob (s, b₂)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [comp_joint_prob, ← Finset.sum_mul]
  change X.final.prob _ * _ = Y.initial.prob _ * _
  rw [h]

/-- **Heats add.** -/
theorem comp_heat (h : Y.initial = X.final) : (X.comp Y).heat = X.heat + Y.heat := by
  change meanEnergy (fun b : B₁ × B₂ => X.energy b.1 + Y.energy b.2) (X.comp Y).bathAfter -
    meanEnergy (fun b : B₁ × B₂ => X.energy b.1 + Y.energy b.2) (X.comp Y).bathBefore = _
  rw [meanEnergy_add, meanEnergy_add, comp_bathAfter_fst, comp_bathAfter_snd h, comp_bathBefore,
    fstMarginal_prodDist, sndMarginal_prodDist]
  unfold heat
  ring

end ReversibleExchange

end Compose

/-! ## Section 2: One swap -/

section Swap

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Exchange the record with a bath of the same size whose levels are `-k_B T log q`. -/
def swap (bath : ThermalBath) (p q : ProbDist S) : ReversibleExchange S S bath where
  energy s := -bath.kT * Real.log (q.prob s)
  step := Equiv.prodComm S S
  initial := p

variable {bath : ThermalBath} {p q : ProbDist S}

theorem swap_bathBefore (hq : ∀ s, 0 < q.prob s) : (swap bath p q).bathBefore = q := by
  have hterm : ∀ s, Real.exp (-(1 / bath.kT) * (-bath.kT * Real.log (q.prob s))) = q.prob s := by
    intro s
    have hkT := bath.hkT.ne'
    have : -(1 / bath.kT) * (-bath.kT * Real.log (q.prob s)) = Real.log (q.prob s) := by
      field_simp
    rw [this, Real.exp_log (hq s)]
  have hZ : partition (fun s => -bath.kT * Real.log (q.prob s)) (1 / bath.kT) = 1 := by
    unfold partition
    simp_rw [hterm]
    exact q.sum_eq_one
  ext s
  change Real.exp (-(1 / bath.kT) * (-bath.kT * Real.log (q.prob s))) /
    partition (fun s => -bath.kT * Real.log (q.prob s)) (1 / bath.kT) = _
  rw [hZ, div_one, hterm]

/-- The swap leaves the record in the bath's state. -/
theorem swap_final (hq : ∀ s, 0 < q.prob s) : (swap bath p q).final = q := by
  ext s
  change ∑ b, p.prob b * (swap bath p q).bathBefore.prob s = q.prob s
  rw [← Finset.sum_mul, p.sum_eq_one, one_mul, swap_bathBefore hq]

/-- **A swap wastes exactly `k_B T · D(p ‖ q)`.** -/
theorem swap_heat (hq : ∀ s, 0 < q.prob s) :
    (swap bath p q).heat =
      bath.kT * (shannonEntropy p - shannonEntropy q + relEntropy p q) := by
  have hafter : (swap bath p q).bathAfter = p := by
    ext b
    change ∑ s, p.prob b * (swap bath p q).bathBefore.prob s = p.prob b
    rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
  have hrel : relEntropy p q = -shannonEntropy p - ∑ s, p.prob s * Real.log (q.prob s) := by
    unfold relEntropy shannonEntropy
    rw [neg_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases (p.nonneg s).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' (hq s).ne']; ring
  have hmean : ∀ r : ProbDist S, meanEnergy (swap bath p q).energy r =
      -bath.kT * ∑ s, r.prob s * Real.log (q.prob s) := by
    intro r
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      change r.prob s * (-bath.kT * Real.log (q.prob s)) = _
      ring
  unfold ReversibleExchange.heat
  rw [hafter, swap_bathBefore hq, hmean, hmean, hrel]
  unfold shannonEntropy
  ring

end Swap

/-! ## Section 3: Many small swaps -/

section Path

variable {S : Type*} [Fintype S]

/-- The point a fraction `t` of the way from `p` to `r`. -/
def mix (p r : ProbDist S) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ProbDist S where
  prob s := (1 - t) * p.prob s + t * r.prob s
  nonneg s := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (p.nonneg s)) (mul_nonneg h0 (r.nonneg s))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_eq_one, r.sum_eq_one]
    ring

/-- The `k`-th of `N` equal steps from `p` to `r` (it stays at `r` afterwards). -/
def pathAt (p r : ProbDist S) (N k : ℕ) : ProbDist S :=
  mix p r (min ((k : ℝ) / N) 1) (le_min (by positivity) zero_le_one) (min_le_right _ _)

theorem pathAt_prob (p r : ProbDist S) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (s : S) :
    (pathAt p r N k).prob s = (1 - (k : ℝ) / N) * p.prob s + (k : ℝ) / N * r.prob s := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : (k : ℝ) / N ≤ 1 := (div_le_one hN').mpr (Nat.cast_le.mpr hk)
  change (1 - min ((k : ℝ) / N) 1) * p.prob s + min ((k : ℝ) / N) 1 * r.prob s = _
  rw [min_eq_left this]

theorem pathAt_pos {p r : ProbDist S} (hp : ∀ s, 0 < p.prob s) (hr : ∀ s, 0 < r.prob s)
    (N k : ℕ) (s : S) : 0 < (pathAt p r N k).prob s := by
  have h0 : 0 ≤ min ((k : ℝ) / N) 1 := le_min (by positivity) zero_le_one
  have h1 : min ((k : ℝ) / N) 1 ≤ 1 := min_le_right _ _
  change 0 < (1 - min ((k : ℝ) / N) 1) * p.prob s + min ((k : ℝ) / N) 1 * r.prob s
  rcases h1.eq_or_lt with h | h
  · rw [h]; simpa using hr s
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (hp s)) (mul_nonneg h0 (hr s).le)

theorem relEntropy_le_sym (a b : ProbDist S) (ha : ∀ s, 0 < a.prob s) (hb : ∀ s, 0 < b.prob s) :
    relEntropy a b ≤
      ∑ s, (a.prob s - b.prob s) * (Real.log (a.prob s) - Real.log (b.prob s)) := by
  have hsum : relEntropy a b + relEntropy b a =
      ∑ s, (a.prob s - b.prob s) * (Real.log (a.prob s) - Real.log (b.prob s)) := by
    unfold relEntropy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.log_div (ha s).ne' (hb s).ne', Real.log_div (hb s).ne' (ha s).ne']
    ring
  linarith [gibbs_ineq_nonneg b a ha]

/-- **The waste of `N` equal steps is at most a constant over `N`.** -/
theorem path_excess {p r : ProbDist S} (hp : ∀ s, 0 < p.prob s) (hr : ∀ s, 0 < r.prob s)
    {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, relEntropy (pathAt p r N k) (pathAt p r N (k + 1)) ≤
      (∑ s, (p.prob s - r.prob s) * (Real.log (p.prob s) - Real.log (r.prob s))) / N := by
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let L : ℕ → S → ℝ := fun k s => Real.log ((pathAt p r N k).prob s)
  have hstep : ∀ k ∈ Finset.range N, relEntropy (pathAt p r N k) (pathAt p r N (k + 1)) ≤
      ∑ s, (p.prob s - r.prob s) / N * (L k s - L (k + 1) s) := by
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    refine (relEntropy_le_sym _ _ (pathAt_pos hp hr N k) (pathAt_pos hp hr N (k + 1))).trans
      (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    have hdiff : (pathAt p r N k).prob s - (pathAt p r N (k + 1)).prob s =
        (p.prob s - r.prob s) / N := by
      rw [pathAt_prob p r hN hk'.le, pathAt_prob p r hN hk']
      push_cast
      field_simp
      ring
    rw [hdiff]
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => L k s)]
  have h0 : (pathAt p r N 0).prob s = p.prob s := by
    rw [pathAt_prob p r hN (Nat.zero_le N)]; simp
  have h1 : (pathAt p r N N).prob s = r.prob s := by
    rw [pathAt_prob p r hN le_rfl, div_self hN']; simp
  change (p.prob s - r.prob s) / N *
    (Real.log ((pathAt p r N 0).prob s) - Real.log ((pathAt p r N N).prob s)) = _
  rw [h0, h1]
  ring

theorem shannonEntropy_nonneg (p : ProbDist S) : 0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (p.nonneg s) ?_
  refine Real.log_nonpos (p.nonneg s) ?_
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun t _ => p.nonneg t) (Finset.mem_univ s)

end Path

/-! ## Section 4: The limit -/

section Limit

variable {S : Type u} [Fintype S] [Nonempty S]

/-- A walk through full-support states `q 1, q 2, …` is one reversible exchange. Its waste is the sum
of the wastes of its steps. -/
theorem exists_walk (bath : ThermalBath) (q : ℕ → ProbDist S)
    (hq : ∀ k s, 0 < (q (k + 1)).prob s) (n : ℕ) :
    ∃ (B : Type u) (_ : Fintype B) (_ : Nonempty B) (X : ReversibleExchange S B bath),
      X.initial = q 0 ∧ X.final = q (n + 1) ∧
        X.heat = bath.kT * (shannonEntropy (q 0) - shannonEntropy (q (n + 1)) +
          ∑ k ∈ Finset.range (n + 1), relEntropy (q k) (q (k + 1))) := by
  induction n with
  | zero =>
    refine ⟨S, inferInstance, inferInstance, swap bath (q 0) (q 1), rfl, swap_final (hq 0), ?_⟩
    rw [swap_heat (hq 0)]
    simp
  | succ n ih =>
    obtain ⟨B, _, _, X, hi, hf, hh⟩ := ih
    have hstart : (swap bath (q (n + 1)) (q (n + 2))).initial = X.final := hf.symm
    refine ⟨B × S, inferInstance, inferInstance,
      X.comp (swap bath (q (n + 1)) (q (n + 2))), hi, ?_, ?_⟩
    · rw [ReversibleExchange.comp_final hstart, swap_final (hq (n + 1))]
    · rw [ReversibleExchange.comp_heat hstart, hh, swap_heat (hq (n + 1)),
        Finset.sum_range_succ _ (n + 1)]
      ring

/-- Near-blank states: full support, blank up to `ε`, with entropy below `ε`. -/
theorem exists_near_blank [DecidableEq S] (blank : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ProbDist S, (∀ s, 0 < r.prob s) ∧ 1 - ε < r.prob blank ∧ shannonEntropy r < ε := by
  let b : ProbDist S := ProbDist.pointMass blank
  let v : ProbDist S := ProbDist.uniform
  have hv : ∀ s, 0 < v.prob s := fun s => by
    change 0 < 1 / (Fintype.card S : ℝ)
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let f : ℝ → ℝ := fun t => -∑ s, ((1 - t) * b.prob s + t * v.prob s) *
    Real.log ((1 - t) * b.prob s + t * v.prob s)
  have hf : Continuous f := by
    refine Continuous.neg (continuous_finsetSum _ fun s _ => ?_)
    exact Real.continuous_mul_log.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
  have hf0 : f 0 = 0 := by
    have : f 0 = shannonEntropy b := by
      change -∑ s, ((1 - 0) * b.prob s + 0 * v.prob s) *
        Real.log ((1 - 0) * b.prob s + 0 * v.prob s) = -∑ s, b.prob s * Real.log (b.prob s)
      simp
    rw [this, shannonEntropy_pointMass]
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < ε := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), f t < ε :=
      (hf.tendsto 0).eventually (gt_mem_nhds (by rw [hf0]; exact hε))
    exact h.filter_mono nhdsWithin_le_nhds
  have hrange : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (min ε 1) :=
    Ioo_mem_nhdsGT (lt_min hε one_pos)
  obtain ⟨t, hft, ht0, htm⟩ := (hsmall.and hrange).exists
  have ht1 : t < 1 := htm.trans_le (min_le_right _ _)
  have htε : t < ε := htm.trans_le (min_le_left _ _)
  refine ⟨mix b v t ht0.le ht1.le, fun s => ?_, ?_, hft⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) (b.nonneg s))
      (mul_pos ht0 (hv s))
  · have hb : b.prob blank = 1 := by simp [b, ProbDist.pointMass]
    change 1 - ε < (1 - t) * b.prob blank + t * v.prob blank
    rw [hb]
    linarith [mul_pos ht0 (hv blank)]

/-- Smoothing a distribution slightly costs little relative entropy. -/
theorem exists_smoothing (p : ProbDist S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ProbDist S, (∀ s, 0 < w.prob s) ∧ relEntropy p w ≤ δ := by
  let v : ProbDist S := ProbDist.uniform
  have hv : ∀ s, 0 < v.prob s := fun s => by
    change 0 < 1 / (Fintype.card S : ℝ)
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have he0 : 0 < Real.exp (-δ) := Real.exp_pos _
  have he1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  let w := mix p v (1 - Real.exp (-δ)) (by linarith) (by linarith)
  have hw : ∀ s, w.prob s = Real.exp (-δ) * p.prob s + (1 - Real.exp (-δ)) * v.prob s := fun s => by
    change (1 - (1 - Real.exp (-δ))) * p.prob s + (1 - Real.exp (-δ)) * v.prob s = _
    ring
  have hpos : ∀ s, 0 < w.prob s := fun s => by
    rw [hw]
    exact add_pos_of_nonneg_of_pos (mul_nonneg he0.le (p.nonneg s))
      (mul_pos (sub_pos.mpr he1) (hv s))
  refine ⟨w, hpos, ?_⟩
  have hterm : ∀ s, p.prob s * Real.log (p.prob s / w.prob s) ≤ p.prob s * δ := by
    intro s
    rcases (p.nonneg s).eq_or_lt with h | h
    · rw [← h]; simp
    · refine mul_le_mul_of_nonneg_left ?_ h.le
      have hle : Real.exp (-δ) * p.prob s ≤ w.prob s := by
        rw [hw]
        linarith [mul_pos (sub_pos.mpr he1) (hv s)]
      rw [Real.log_le_iff_le_exp (div_pos h (hpos s)), div_le_iff₀ (hpos s)]
      calc p.prob s = Real.exp δ * (Real.exp (-δ) * p.prob s) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp δ * w.prob s := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  calc relEntropy p w ≤ ∑ s, p.prob s * δ := Finset.sum_le_sum fun s _ => hterm s
    _ = δ := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- **The floor is the limit of reversible exchanges.** Any record can be reset to within `ε` of blank
by a finite reversible exchange that takes less than `k_B T · H + ε` of heat. No finite exchange
reaches either limit (`ReversibleExchange.second_law_strict`, `final_ne_pointMass`). -/
theorem floor_is_the_limit [DecidableEq S] (bath : ThermalBath) (p : ProbDist S) (blank : S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Type u) (_ : Fintype B) (_ : Nonempty B) (X : ReversibleExchange S B bath),
      X.initial = p ∧ 1 - ε < X.final.prob blank ∧ shannonEntropy X.final < ε ∧
        X.heat < bath.kT * shannonEntropy p + ε := by
  obtain ⟨r, hr, hblank, hent⟩ := exists_near_blank blank hε
  have hkT := bath.hkT
  let δ : ℝ := ε / (2 * bath.kT)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨w, hw, hpw⟩ := exists_smoothing p hδ
  let J : ℝ := ∑ s, (w.prob s - r.prob s) * (Real.log (w.prob s) - Real.log (r.prob s))
  obtain ⟨N, hN⟩ := exists_nat_gt (max (J / δ) 0)
  have hN0 : 0 < N := Nat.cast_pos.mp ((le_max_right _ _).trans_lt hN)
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hJ : J / N < δ := by
    rw [div_lt_iff₀ hN0']
    have := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hN)
    linarith
  let q : ℕ → ProbDist S := fun k => Nat.casesOn k p (fun j => pathAt w r N j)
  have hq : ∀ k s, 0 < (q (k + 1)).prob s := fun k s => pathAt_pos hw hr N k s
  obtain ⟨B, iB, nB, X, hi, hf, hh⟩ := exists_walk bath q hq N
  have hlast : q (N + 1) = r := by
    ext s
    change (pathAt w r N N).prob s = r.prob s
    rw [pathAt_prob w r hN0 le_rfl, div_self hN0'.ne']
    simp
  have hfirst : (q 1) = w := by
    ext s
    change (pathAt w r N 0).prob s = w.prob s
    rw [pathAt_prob w r hN0 (Nat.zero_le N)]
    simp
  have hwaste : ∑ k ∈ Finset.range (N + 1), relEntropy (q k) (q (k + 1)) < 2 * δ := by
    rw [Finset.sum_range_succ', add_comm]
    have h1 : relEntropy (q 0) (q (0 + 1)) ≤ δ := by
      change relEntropy p (q 1) ≤ δ
      rw [hfirst]
      exact hpw
    have h2 : ∑ k ∈ Finset.range N, relEntropy (q (k + 1)) (q (k + 1 + 1)) ≤ J / N :=
      path_excess hw hr hN0
    linarith
  refine ⟨B, iB, nB, X, hi, by rw [hf, hlast]; exact hblank, by rw [hf, hlast]; exact hent, ?_⟩
  rw [hh, hlast]
  change bath.kT * (shannonEntropy p - shannonEntropy r + _) < _
  have h3 : bath.kT * (2 * δ) = ε := by
    change bath.kT * (2 * (ε / (2 * bath.kT))) = ε
    field_simp
  have h4 := mul_lt_mul_of_pos_left hwaste hkT
  have h5 := mul_nonneg hkT.le (shannonEntropy_nonneg r)
  rw [h3] at h4
  linarith [mul_add bath.kT (shannonEntropy p - shannonEntropy r)
    (∑ k ∈ Finset.range (N + 1), relEntropy (q k) (q (k + 1))),
    mul_sub bath.kT (shannonEntropy p) (shannonEntropy r)]

end Limit

end

end DimensionalUnification.SecondLaw

#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.comp_final
#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.comp_heat
#print axioms DimensionalUnification.SecondLaw.swap_heat
#print axioms DimensionalUnification.SecondLaw.path_excess
#print axioms DimensionalUnification.SecondLaw.floor_is_the_limit
