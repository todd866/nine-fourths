import Unification.CellBio.Folding.Read

/-!
# How much of the order in the water can be used

`Read` showed that water reads no more than the order it brings. The water round a protein
is not completely disordered: some states of it cost more than others, and next to the chain
it is held in place. So it brings order. How much can it read with that?

A chain and its water are parts of one whole. They start apart, a turn of the whole takes
them through every meeting they have, and they end apart. The turn is reversible and keeps
the energy of the two (`Keeps`). What happens to the energy while they touch does not
matter, so water held at the surface is included.

* `known_is_paid`: **what one part then knows of the other is exactly what the two gave up
  in free energy**, in units of `k_B T`. It is an equality, for any turn.
* `still_water`: **water in balance pays nothing. All that it knows, the chain has paid for.**
  `still_water_iff`: and the chain's whole payment is known exactly when the water ends in
  balance again. `attained` shows that this happens.
* `spare`: so what still water ever knows is at most what the chain has to spare.
* `settled`: **a chain in balance, in water in balance, is not read at all.**
* `fuel`: a reader out of balance adds what it has to spare to what can be known.

**Reading.** The order in still water is real but cannot be spent. It is the order that
water has when nothing more can be got from it. So how strongly the surface holds water makes
no difference to how much is read. A chain that is still folding has something to spare, and
is read as it spends it. A folded one has nothing left to spend, and in still water it is
left unread. To read it takes something out of balance: a chaperone with its fuel, or a
measurement. That is the threshold: a fold with `q` values is known only when
`k_B T log q` has been given up (`fold_price`).

**Taken, not derived.** That the two are independent before they meet, and that the turn
keeps their energy when they are apart. What is known is measured at the end, of the chain
as it then is. A pattern the chain has lost to the water altogether is not a reading of the
chain, and it is not counted.

**Not here.** How far from balance the inside of a cell is at a given protein.
-/

namespace Unification.CellBio.Folding.Spare

open Unification.Landauer Unification.FeedbackBound Unification.WriteFluctuation

variable {X K : Type*} [Fintype X] [Fintype K]

/-- The turn keeps the energy of the two when they are apart. -/
def Keeps (E : X → ℝ) (U : K → ℝ) (turn : X × K ≃ X × K) : Prop :=
  ∀ s, E (turn s).1 + U (turn s).2 = E s.1 + U s.2

/-- The energy of the two is the sum of their own energies. -/
theorem energy_split (E : X → ℝ) (U : K → ℝ) (j : ProbDist (X × K)) :
    ∑ s, j.prob s * (E s.1 + U s.2) =
      ∑ x, (fstMarginal j).prob x * E x + ∑ k, (sndMarginal j).prob k * U k := by
  simp only [mul_add, Finset.sum_add_distrib, fstMarginal, sndMarginal, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]

variable (bath : ThermalBath) (E : X → ℝ) (U : K → ℝ) (p : ProbDist X) (e : ProbDist K)
  {turn : X × K ≃ X × K}

/-- **What is known is what was paid.** -/
theorem known_is_paid (h : Keeps E U turn) :
    bath.kT * mutualInfo ((p.prod e).mapEquiv turn) =
      (noneqFreeEnergy bath E p -
        noneqFreeEnergy bath E (fstMarginal ((p.prod e).mapEquiv turn))) +
      (noneqFreeEnergy bath U e -
        noneqFreeEnergy bath U (sndMarginal ((p.prod e).mapEquiv turn))) := by
  have hE : ∑ s, ((p.prod e).mapEquiv turn).prob s * (E s.1 + U s.2) =
      ∑ s, (p.prod e).prob s * (E s.1 + U s.2) := by
    refine (Fintype.sum_equiv turn _ _ fun s => ?_).symm
    rw [h s]
    change _ = (p.prod e).prob (turn.symm (turn s)) * _
    rw [turn.symm_apply_apply]
  rw [energy_split, energy_split, fstMarginal_prod, sndMarginal_prod] at hE
  unfold mutualInfo noneqFreeEnergy FeedbackBound.meanEnergy WriteRate.meanEnergy
  rw [shannonEntropy_mapEquiv, shannonEntropy_prod]
  linarith

/-- What a part has to spare: its free energy above what it has in balance. -/
noncomputable def left (E : X → ℝ) (p : ProbDist X) : ℝ :=
  noneqFreeEnergy bath E p - freeEnergy bath E

variable [Nonempty X] [Nonempty K]

omit [Nonempty X] in
/-- **Still water knows only what the chain has paid for.** -/
theorem still_water (h : Keeps E U turn) :
    bath.kT * mutualInfo ((p.prod (gibbs bath U)).mapEquiv turn) ≤
      noneqFreeEnergy bath E p -
        noneqFreeEnergy bath E (fstMarginal ((p.prod (gibbs bath U)).mapEquiv turn)) := by
  rw [known_is_paid bath E U p _ h, noneqFreeEnergy_gibbs]
  linarith [freeEnergy_le_noneqFreeEnergy bath U
    (sndMarginal ((p.prod (gibbs bath U)).mapEquiv turn))]

omit [Nonempty X] in
/-- All of it is known exactly when the water ends in balance. -/
theorem still_water_iff (h : Keeps E U turn) :
    bath.kT * mutualInfo ((p.prod (gibbs bath U)).mapEquiv turn) =
      noneqFreeEnergy bath E p -
        noneqFreeEnergy bath E (fstMarginal ((p.prod (gibbs bath U)).mapEquiv turn)) ↔
    sndMarginal ((p.prod (gibbs bath U)).mapEquiv turn) = gibbs bath U := by
  rw [known_is_paid bath E U p _ h, noneqFreeEnergy_gibbs,
    noneqFreeEnergy_eq_freeEnergy_add_klDiv bath U (sndMarginal _),
    ← klDiv_eq_zero_iff fun x hx => absurd hx (gibbs_prob_pos bath U x).ne']
  constructor
  · intro H
    have : bath.kT * klDiv (sndMarginal ((p.prod (gibbs bath U)).mapEquiv turn))
        (gibbs bath U) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left bath.kT_pos.ne'
  · intro H; rw [H]; ring

/-- **With fuel.** What is known is at most what the two had to spare. -/
theorem fuel (h : Keeps E U turn) :
    bath.kT * mutualInfo ((p.prod e).mapEquiv turn) ≤ left bath E p + left bath U e := by
  rw [known_is_paid bath E U p e h, left, left]
  linarith [freeEnergy_le_noneqFreeEnergy bath E (fstMarginal ((p.prod e).mapEquiv turn)),
    freeEnergy_le_noneqFreeEnergy bath U (sndMarginal ((p.prod e).mapEquiv turn))]

/-- **Still water, over the whole of the folding.** At most what the chain has to spare. -/
theorem spare (h : Keeps E U turn) :
    bath.kT * mutualInfo ((p.prod (gibbs bath U)).mapEquiv turn) ≤ left bath E p := by
  have := fuel bath E U p (gibbs bath U) h
  rwa [left, left, noneqFreeEnergy_gibbs, sub_self, add_zero] at this

/-- **A settled chain in still water is not read.** -/
theorem settled (h : Keeps E U turn) :
    mutualInfo (((gibbs bath E).prod (gibbs bath U)).mapEquiv turn) = 0 := by
  have := spare bath E U (gibbs bath E) h
  rw [left, noneqFreeEnergy_gibbs, sub_self] at this
  exact le_antisymm (nonpos_of_mul_nonpos_right this bath.kT_pos) (mutualInfo_nonneg _)

/-- **The threshold.** To know `n` folds of `q` values the two must have had
`n k_B T log q` to spare. -/
theorem fold_price (h : Keeps E U turn) {n q : ℕ}
    (known : n * Real.log q ≤ mutualInfo ((p.prod e).mapEquiv turn)) :
    n * (bath.kT * Real.log q) ≤ left bath E p + left bath U e := by
  refine le_trans ?_ (fuel bath E U p e h)
  calc n * (bath.kT * Real.log q) = bath.kT * (n * Real.log q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left known bath.kT_pos.le

/-- The water shifts the chain. -/
def shift (K : Type*) [AddCommGroup K] : K × K ≃ K × K where
  toFun s := (s.1 + s.2, s.2)
  invFun s := (s.1 - s.2, s.2)
  left_inv s := by simp
  right_inv s := by simp

/-- **The price can be met exactly.** A chain in one known pattern, all patterns of equal
energy, met by still water that shifts it: the water ends as it began, and knows the
chain's pattern completely. -/
theorem attained [AddCommGroup K] [DecidableEq K] :
    mutualInfo (((ProbDist.pointMass (0 : K)).prod ProbDist.uniform).mapEquiv (shift K)) =
      Real.log (Fintype.card K) := by
  have hj (x k : K) : (((ProbDist.pointMass (0 : K)).prod ProbDist.uniform).mapEquiv
      (shift K)).prob (x, k) = if x = k then ((Fintype.card K : ℝ))⁻¹ else 0 := by
    change (ProbDist.pointMass (0 : K)).prob (x - k) * (ProbDist.uniform (Ω := K)).prob k = _
    simp [ProbDist.pointMass, ProbDist.uniform, sub_eq_zero]
  have h1 : fstMarginal (((ProbDist.pointMass (0 : K)).prod ProbDist.uniform).mapEquiv
      (shift K)) = ProbDist.uniform := by
    refine ProbDist.ext fun x => ?_
    change ∑ k, _ = _
    simp_rw [hj]
    simp [ProbDist.uniform]
  have h2 : sndMarginal (((ProbDist.pointMass (0 : K)).prod ProbDist.uniform).mapEquiv
      (shift K)) = ProbDist.uniform := by
    refine ProbDist.ext fun k => ?_
    change ∑ x, _ = _
    simp_rw [hj]
    simp [ProbDist.uniform]
  rw [mutualInfo, h1, h2, shannonEntropy_mapEquiv, shannonEntropy_prod,
    shannonEntropy_pointMass, shannonEntropy_uniform]
  ring

#print axioms known_is_paid
#print axioms still_water
#print axioms still_water_iff
#print axioms fuel
#print axioms spare
#print axioms settled
#print axioms fold_price
#print axioms attained

end Unification.CellBio.Folding.Spare
