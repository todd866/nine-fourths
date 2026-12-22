import DimensionalUnification.Hangs.ThermalState

/-!
# The second law, derived from a reversible exchange

`S3.ThermodynamicProcess` takes the second law `k_B T (H(initial) - H(final)) ≤ heat` as a field.
Here it is a theorem about reversible dynamics.

The setting is a `ReversibleExchange`: a finite system, a finite bath with energies `E` that starts
in its Gibbs state and uncorrelated with the system, and **any** bijection of the joint states. Heat
is the energy the bath gains. Nothing is assumed about entropy.

1. **Exact heat balance (`ReversibleExchange.heat_balance`):**
   `heat = k_B T (H(initial) - H(final)) + k_B T (D(bath after ‖ Gibbs) + I(system : bath))`.
   The second bracket is what the exchange leaves behind in the bath: its displacement from
   equilibrium, and its correlation with the system. Both are nonnegative.
2. **The second law (`ReversibleExchange.second_law`, `toProcess`):** so every reversible exchange is
   a `ThermodynamicProcess`, and every theorem about those applies to it.
3. **The floor is never reached (`ReversibleExchange.second_law_strict`):** if the system's entropy
   falls at all, a finite bath takes strictly more heat than the floor.
4. **No perfect blanking (`ReversibleExchange.support_card_le`, `final_ne_pointMass`):** the number of
   states the system may be in never falls, so a finite bath at positive temperature cannot reset an
   uncertain record exactly. Floors are therefore stated with the entropy that is actually removed.
5. **What a drive can read is free (`overwrite_heat_floor`, `reset_with_source_is_free`):** the floor
   for overwriting a record is `k_B T` times the fall of its entropy *given what the drive reads*. A
   record whose source is at hand is reset by undoing the copy, with no bath at all.

The balance is the finite classical form of Reeb and Wolf (2014) and Esposito, Lindenberg and Van den
Broeck (2010). All proofs use only Lean's standard foundations (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace DimensionalUnification.SecondLaw

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3
open scoped BigOperators

noncomputable section

/-! ## Section 1: Joint distributions, marginals and correlation -/

section Joint

variable {S B : Type*} [Fintype S] [Fintype B]

/-- Two systems with no correlation. -/
def prodDist (p : ProbDist S) (q : ProbDist B) : ProbDist (S × B) where
  prob x := p.prob x.1 * q.prob x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
    exact p.sum_eq_one

/-- The first system's own distribution. -/
def fstMarginal (J : ProbDist (S × B)) : ProbDist S where
  prob s := ∑ b, J.prob (s, b)
  nonneg _ := Finset.sum_nonneg fun _ _ => J.nonneg _
  sum_eq_one := by
    rw [← Fintype.sum_prod_type (f := J.prob)]
    exact J.sum_eq_one

/-- The second system's own distribution. -/
def sndMarginal (J : ProbDist (S × B)) : ProbDist B where
  prob b := ∑ s, J.prob (s, b)
  nonneg _ := Finset.sum_nonneg fun _ _ => J.nonneg _
  sum_eq_one := by
    rw [← Fintype.sum_prod_type_right (f := J.prob)]
    exact J.sum_eq_one

theorem le_fstMarginal (J : ProbDist (S × B)) (x : S × B) :
    J.prob x ≤ (fstMarginal J).prob x.1 :=
  Finset.single_le_sum (f := fun b => J.prob (x.1, b)) (fun _ _ => J.nonneg _)
    (Finset.mem_univ x.2)

theorem le_sndMarginal (J : ProbDist (S × B)) (x : S × B) :
    J.prob x ≤ (sndMarginal J).prob x.2 :=
  Finset.single_le_sum (f := fun s => J.prob (s, x.2)) (fun _ _ => J.nonneg _)
    (Finset.mem_univ x.1)

@[simp] theorem fstMarginal_prodDist (p : ProbDist S) (q : ProbDist B) :
    fstMarginal (prodDist p q) = p := by
  ext s
  change ∑ b, p.prob s * q.prob b = p.prob s
  rw [← Finset.mul_sum, q.sum_eq_one, mul_one]

@[simp] theorem sndMarginal_prodDist (p : ProbDist S) (q : ProbDist B) :
    sndMarginal (prodDist p q) = q := by
  ext b
  change ∑ s, p.prob s * q.prob b = q.prob b
  rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- Gibbs' inequality when the reference may vanish, provided `p` vanishes there too. -/
theorem relEntropy_nonneg_of_support {Ω : Type*} [Fintype Ω] (p q : ProbDist Ω)
    (hac : ∀ x, q.prob x = 0 → p.prob x = 0) : 0 ≤ relEntropy p q := by
  have hbound : ∀ x, p.prob x - q.prob x ≤ p.prob x * Real.log (p.prob x / q.prob x) := by
    intro x
    rcases (p.nonneg x).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, zero_sub]
      exact neg_nonpos.mpr (q.nonneg x)
    · have hq : 0 < q.prob x := (q.nonneg x).lt_of_ne fun h => hp.ne' (hac x h.symm)
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
      have hflip : Real.log (p.prob x / q.prob x) = -Real.log (q.prob x / p.prob x) := by
        rw [← Real.log_inv, inv_div]
      have hcancel : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
        field_simp
      rw [hcancel] at hlog
      rw [hflip]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hbound x
  rwa [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum

/-- Correlation between the two parts of a joint distribution (mutual information, in nats). -/
def mutualInfo (J : ProbDist (S × B)) : ℝ :=
  relEntropy J (prodDist (fstMarginal J) (sndMarginal J))

theorem mutualInfo_nonneg (J : ProbDist (S × B)) : 0 ≤ mutualInfo J := by
  refine relEntropy_nonneg_of_support _ _ fun x hx => ?_
  rcases mul_eq_zero.mp hx with h | h
  · exact le_antisymm (h ▸ le_fstMarginal J x) (J.nonneg x)
  · exact le_antisymm (h ▸ le_sndMarginal J x) (J.nonneg x)

/-- Correlation is the entropy the parts have beyond the whole. -/
theorem mutualInfo_eq (J : ProbDist (S × B)) :
    mutualInfo J =
      shannonEntropy (fstMarginal J) + shannonEntropy (sndMarginal J) - shannonEntropy J := by
  have hterm : ∀ x : S × B,
      J.prob x * Real.log (J.prob x / ((fstMarginal J).prob x.1 * (sndMarginal J).prob x.2)) =
        J.prob x * Real.log (J.prob x) - J.prob x * Real.log ((fstMarginal J).prob x.1) -
          J.prob x * Real.log ((sndMarginal J).prob x.2) := by
    intro x
    rcases (J.nonneg x).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := h.trans_le (le_fstMarginal J x)
      have h2 := h.trans_le (le_sndMarginal J x)
      rw [Real.log_div h.ne' (mul_pos h1 h2).ne', Real.log_mul h1.ne' h2.ne']
      ring
  have h1 : ∑ x : S × B, J.prob x * Real.log ((fstMarginal J).prob x.1) =
      ∑ s, (fstMarginal J).prob s * Real.log ((fstMarginal J).prob s) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ =>
      (Finset.sum_mul Finset.univ (fun b => J.prob (s, b))
        (Real.log ((fstMarginal J).prob s))).symm
  have h2 : ∑ x : S × B, J.prob x * Real.log ((sndMarginal J).prob x.2) =
      ∑ b, (sndMarginal J).prob b * Real.log ((sndMarginal J).prob b) := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun b _ =>
      (Finset.sum_mul Finset.univ (fun s => J.prob (s, b))
        (Real.log ((sndMarginal J).prob b))).symm
  change ∑ x : S × B,
    J.prob x * Real.log (J.prob x / ((fstMarginal J).prob x.1 * (sndMarginal J).prob x.2)) = _
  simp_rw [hterm, Finset.sum_sub_distrib, h1, h2]
  unfold shannonEntropy
  ring

theorem relEntropy_self {Ω : Type*} [Fintype Ω] (p : ProbDist Ω) : relEntropy p p = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases eq_or_ne (p.prob x) 0 with h | h
  · simp [h]
  · simp [div_self h]

/-- Entropies of uncorrelated systems add. -/
theorem shannonEntropy_prodDist (p : ProbDist S) (q : ProbDist B) :
    shannonEntropy (prodDist p q) = shannonEntropy p + shannonEntropy q := by
  have h := mutualInfo_eq (prodDist p q)
  unfold mutualInfo at h
  rw [fstMarginal_prodDist, sndMarginal_prodDist, relEntropy_self] at h
  linarith

/-- Entropy of the second part that remains once the first part is known. -/
def condEntropy (J : ProbDist (S × B)) : ℝ :=
  shannonEntropy J - shannonEntropy (fstMarginal J)

end Joint

/-! ## Section 2: The exchange and its exact heat balance -/

/-- A reversible exchange between a finite system `S` and a finite bath `B` at temperature `k_B T`.
The bath starts in its Gibbs state, uncorrelated with the system, and the joint states are then
permuted by an arbitrary bijection. No entropy law is assumed. -/
structure ReversibleExchange (S B : Type*) [Fintype S] [Fintype B] [Nonempty B]
    (bath : ThermalBath) where
  /-- Bath energy levels. -/
  energy : B → ℝ
  /-- The reversible joint step. -/
  step : S × B ≃ S × B
  /-- The system's distribution before the exchange. -/
  initial : ProbDist S

namespace ReversibleExchange

variable {S B : Type*} [Fintype S] [Fintype B] [Nonempty B] {bath : ThermalBath}
variable (X : ReversibleExchange S B bath)

/-- The bath before the exchange: its Gibbs state at `k_B T`. -/
def bathBefore : ProbDist B := gibbsDist X.energy (1 / bath.kT)

/-- System and bath after the exchange. -/
def joint : ProbDist (S × B) := (prodDist X.initial X.bathBefore).mapEquiv X.step

/-- The system after the exchange. -/
def final : ProbDist S := fstMarginal X.joint

/-- The bath after the exchange. -/
def bathAfter : ProbDist B := sndMarginal X.joint

/-- Heat: the energy the bath gains. -/
def heat : ℝ := meanEnergy X.energy X.bathAfter - meanEnergy X.energy X.bathBefore

/-- What the exchange leaves in the bath: displacement from equilibrium and correlation with the
system, in nats. -/
def residue : ℝ := relEntropy X.bathAfter X.bathBefore + mutualInfo X.joint

theorem residue_nonneg : 0 ≤ X.residue :=
  add_nonneg (gibbs_ineq_nonneg _ _ (gibbsDist_pos _ _)) (mutualInfo_nonneg _)

/-- Relative entropy to a Gibbs state is free energy in units of `k_B T`. -/
theorem relEntropy_gibbs (E : B → ℝ) (β : ℝ) (q : ProbDist B) :
    relEntropy q (gibbsDist E β) =
      -shannonEntropy q + β * meanEnergy E q + Real.log (partition E β) := by
  have hterm : ∀ b, q.prob b * Real.log (q.prob b / (gibbsDist E β).prob b) =
      q.prob b * Real.log (q.prob b) + β * (q.prob b * E b) +
        q.prob b * Real.log (partition E β) := by
    intro b
    rcases (q.nonneg b).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' (gibbsDist_pos E β b).ne', log_gibbsDist]
      ring
  unfold relEntropy shannonEntropy meanEnergy
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, q.sum_eq_one,
    one_mul, neg_neg]

/-- **Exact heat balance of a reversible exchange.** The heat is `k_B T` times the entropy the
system loses, plus `k_B T` times what the exchange leaves in the bath. -/
theorem heat_balance :
    X.heat = bath.kT * (shannonEntropy X.initial - shannonEntropy X.final) +
      bath.kT * X.residue := by
  have hkT : bath.kT ≠ 0 := bath.hkT.ne'
  have hjoint : shannonEntropy X.joint =
      shannonEntropy X.initial + shannonEntropy X.bathBefore := by
    unfold joint
    rw [reversible_bijection_zero_entropy_change, shannonEntropy_prodDist]
  have hcorr := mutualInfo_eq X.joint
  have hafter := relEntropy_gibbs X.energy (1 / bath.kT) X.bathAfter
  have hbefore := shannonEntropy_gibbsDist X.energy (1 / bath.kT)
  have hdrop : shannonEntropy X.initial - shannonEntropy X.final + X.residue =
      1 / bath.kT * X.heat := by
    unfold residue heat
    change shannonEntropy X.bathBefore = _ at hbefore
    change relEntropy X.bathAfter X.bathBefore = _ at hafter
    change mutualInfo X.joint = shannonEntropy X.final + shannonEntropy X.bathAfter - _ at hcorr
    change _ = 1 / bath.kT * (_ - meanEnergy X.energy (gibbsDist X.energy (1 / bath.kT)))
    linear_combination hafter + hcorr - hjoint - hbefore
  rw [← mul_add, hdrop]
  field_simp

/-- **The second law, derived.** Any bijection of system and bath states delivers at least
`k_B T (H(initial) - H(final))` of heat. -/
theorem second_law :
    bath.kT * (shannonEntropy X.initial - shannonEntropy X.final) ≤ X.heat := by
  rw [X.heat_balance]
  linarith [mul_nonneg bath.hkT.le X.residue_nonneg]

/-- Every reversible exchange is a `ThermodynamicProcess`, with its second law proved. -/
def toProcess : ThermodynamicProcess S bath where
  initial := X.initial
  final := X.final
  heat := X.heat
  second_law := X.second_law

/-- **A finite bath never reaches the floor.** If the system's entropy falls, the heat strictly
exceeds `k_B T` times the fall. -/
theorem second_law_strict (hdrop : shannonEntropy X.final < shannonEntropy X.initial) :
    bath.kT * (shannonEntropy X.initial - shannonEntropy X.final) < X.heat := by
  refine lt_of_le_of_ne X.second_law fun heq => ?_
  have hbal := X.heat_balance
  have hres : X.residue = 0 := by
    have : bath.kT * X.residue = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left bath.hkT.ne'
  have hrel : relEntropy X.bathAfter X.bathBefore = 0 := by
    have h1 := gibbs_ineq_nonneg X.bathAfter X.bathBefore (gibbsDist_pos _ _)
    have h2 := mutualInfo_nonneg X.joint
    unfold residue at hres
    linarith
  have hsame := (relEntropy_eq_zero_iff _ _ (gibbsDist_pos _ _)).mp hrel
  have hzero : X.heat = 0 := by
    unfold heat
    rw [show X.bathAfter = X.bathBefore from hsame, sub_self]
  rw [hzero] at heq
  exact (mul_pos bath.hkT (sub_pos.mpr hdrop)).ne' heq

/-! ## Section 3: A finite bath cannot blank an uncertain record -/

/-- **The number of possible states never falls.** A finite bath at positive temperature occupies
all its levels, so a bijection cannot squeeze the system into fewer states than it started with. -/
theorem support_card_le :
    Fintype.card {s // X.initial.prob s ≠ 0} ≤ Fintype.card {s // X.final.prob s ≠ 0} := by
  classical
  let f : {s // X.initial.prob s ≠ 0} × B → {s // X.final.prob s ≠ 0} × B := fun x =>
    (⟨(X.step (x.1.1, x.2)).1, by
      have hpos : 0 < X.joint.prob (X.step (x.1.1, x.2)) := by
        change 0 < X.initial.prob (X.step.symm (X.step (x.1.1, x.2))).1 *
          X.bathBefore.prob (X.step.symm (X.step (x.1.1, x.2))).2
        rw [Equiv.symm_apply_apply]
        exact mul_pos ((X.initial.nonneg _).lt_of_ne x.1.2.symm) (gibbsDist_pos _ _ _)
      exact (hpos.trans_le (le_fstMarginal X.joint _)).ne'⟩, (X.step (x.1.1, x.2)).2)
  have hf : Function.Injective f := by
    rintro ⟨⟨s, hs⟩, b⟩ ⟨⟨s', hs'⟩, b'⟩ h
    have h1 : (X.step (s, b)).1 = (X.step (s', b')).1 :=
      congrArg (fun y : {s // X.final.prob s ≠ 0} × B => y.1.1) h
    have h2 : (X.step (s, b)).2 = (X.step (s', b')).2 :=
      congrArg (fun y : {s // X.final.prob s ≠ 0} × B => y.2) h
    have h3 := X.step.injective (Prod.ext h1 h2)
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rfl
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod] at hcard
  exact Nat.le_of_mul_le_mul_right hcard Fintype.card_pos

/-- **No perfect reset.** If two states of the record are possible, no exchange with a finite bath
leaves it certainly blank. -/
theorem final_ne_pointMass [DecidableEq S] {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (h₁ : X.initial.prob s₁ ≠ 0) (h₂ : X.initial.prob s₂ ≠ 0) (blank : S) :
    X.final ≠ ProbDist.pointMass blank := by
  classical
  intro hfinal
  have htwo : 1 < Fintype.card {s // X.initial.prob s ≠ 0} :=
    Fintype.one_lt_card_iff.mpr ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩, fun h => hne (congrArg Subtype.val h)⟩
  have hone : Fintype.card {s // X.final.prob s ≠ 0} ≤ 1 := by
    refine Fintype.card_le_one_iff.mpr fun a b => Subtype.ext ?_
    have key : ∀ c : {s // X.final.prob s ≠ 0}, c.1 = blank := by
      intro c
      by_contra hc
      have hval : X.final.prob c.1 = (ProbDist.pointMass blank).prob c.1 :=
        congrArg (fun p : ProbDist S => p.prob c.1) hfinal
      exact c.2 (hval.trans (by simp [ProbDist.pointMass, hc]))
    rw [key a, key b]
  exact absurd (htwo.trans_le (X.support_card_le.trans hone)) (lt_irrefl _)

end ReversibleExchange

/-! ## Section 4: What the drive can read is free -/

section Overwrite

variable {Y S B : Type*} [Fintype Y] [Fintype S] [Fintype B] [Nonempty B] {bath : ThermalBath}

/-- **Overwriting costs only what the drive cannot read.** A drive holds `Y` and overwrites a record
`S`, using the bath. If it leaves the distribution of `Y` as it was, the heat is at least `k_B T`
times the fall in the record's entropy given `Y`. -/
theorem overwrite_heat_floor (X : ReversibleExchange (Y × S) B bath)
    (hkeep : fstMarginal X.final = fstMarginal X.initial) :
    bath.kT * (condEntropy X.initial - condEntropy X.final) ≤ X.heat := by
  have h := X.second_law
  unfold condEntropy
  rw [hkeep]
  linarith

end Overwrite

section Source

variable {A : Type*} [Fintype A] [DecidableEq A] [AddGroup A]

/-- Writing `a` from the source into the record beside it: `(a, r) ↦ (a, r + a)`. A bijection. -/
def copyStep : A × A ≃ A × A where
  toFun x := (x.1, x.2 + x.1)
  invFun x := (x.1, x.2 - x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Source and record after a value drawn from `p` is written into a blank record. -/
def copied (p : ProbDist A) : ProbDist (A × A) :=
  (prodDist p (ProbDist.pointMass 0)).mapEquiv copyStep

theorem copied_prob (p : ProbDist A) (a r : A) :
    (copied p).prob (a, r) = if r = a then p.prob a else 0 := by
  change p.prob a * (if r - a = 0 then 1 else 0) = _
  simp [sub_eq_zero]

/-- The record then carries the source's distribution. -/
theorem copied_record (p : ProbDist A) : sndMarginal (copied p) = p := by
  ext r
  change ∑ a, (copied p).prob (a, r) = p.prob r
  simp_rw [copied_prob]
  simp

/-- Beside its source, the record holds nothing unknown. -/
theorem copied_condEntropy (p : ProbDist A) : condEntropy (copied p) = 0 := by
  have hfst : fstMarginal (copied p) = p := by
    ext a
    change ∑ r, (copied p).prob (a, r) = p.prob a
    simp_rw [copied_prob]
    simp
  unfold condEntropy
  rw [hfst]
  unfold copied
  rw [reversible_bijection_zero_entropy_change, shannonEntropy_prodDist, shannonEntropy_pointMass]
  ring

/-- **With the source at hand, the reset is free.** Undoing the copy leaves the source as it was and
the record exactly blank, and uses no bath. -/
theorem reset_with_source_is_free (p : ProbDist A) :
    (copied p).mapEquiv copyStep.symm = prodDist p (ProbDist.pointMass 0) := by
  ext x
  change (prodDist p (ProbDist.pointMass 0)).prob (copyStep.symm (copyStep.symm.symm x)) = _
  rw [Equiv.symm_symm, Equiv.symm_apply_apply]

/-- **Without the source, the reset is charged.** If the bath meets the record alone, the heat is at
least `k_B T` times the entropy removed from the source's distribution `p`. -/
theorem reset_without_source_heat {B : Type*} [Fintype B] [Nonempty B] {bath : ThermalBath}
    (p : ProbDist A) (X : ReversibleExchange A B bath)
    (hrecord : X.initial = sndMarginal (copied p)) :
    bath.kT * (shannonEntropy p - shannonEntropy X.final) ≤ X.heat := by
  have h := X.second_law
  rwa [hrecord, copied_record] at h

end Source

end

end DimensionalUnification.SecondLaw

#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.heat_balance
#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.second_law
#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.second_law_strict
#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.support_card_le
#print axioms DimensionalUnification.SecondLaw.ReversibleExchange.final_ne_pointMass
#print axioms DimensionalUnification.SecondLaw.overwrite_heat_floor
#print axioms DimensionalUnification.SecondLaw.reset_with_source_is_free
#print axioms DimensionalUnification.SecondLaw.reset_without_source_heat
