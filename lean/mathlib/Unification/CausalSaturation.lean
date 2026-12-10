import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Unification.CausalTime
import Unification.Saturation

/-!
# Causal order as channel capacity

Causation stays atemporal. The capacity of a set of events is the longest chain under
`CausalGraph.Ancestor`, not a time coordinate and not a `LinearTimeExtension`.
`Unification.Saturation.forcedLoad` is then applied to that count.

The joint theorems are the load statements with a causal hypothesis. On a chain,
`chain_load_above_forces` and `chain_load_le_no_force` use `IsCausalChain`. On an
antichain, `antichain_load_above_one_forces` uses `IsCausalAntichain`. On a record,
`record_load_above_forces` and `record_load_le_no_force` use `CausalRecord.chained`.
On a path, `path_load_above_forces`, `path_load_le_no_force`, and
`path_load_le_length_on_graph_no_force` use `causalPath_order_iff`.
`nonempty_load_le_one_no_force` holds for every nonempty event set: a singleton is a
chain, so a load at most one does not force overflow. It is a nonempty-set corollary,
not a joint causal result.

`orderCapacity_load_le_no_force`, `orderCapacity_load_above`, `graph_load_le_no_force`,
and `graph_load_above_forces` only substitute `orderCapacity` for the capacity argument
of `Unification.Saturation.forcedLoad`. The same arithmetic holds for any real capacity.
They are **DEFINITION**, and they are not the joint.

`chain_antichain_same_card_load_split` compares one antichain with one chain. For
`1 < N ≤ k`, if both sets have cardinality `k`, then `forcedLoad` on the antichain is
`N - 1 > 0` and `forcedLoad` on the chain is `0`. The bound `1 < k` follows from
`1 < N` and `N ≤ k`.

The claim that an antichain places no forced load, and that only a chain can, is false
in this ontology and is not stated. A nonempty antichain has order-capacity `1`. When
that antichain has more than one event, this capacity is not its cardinality, so a
load strictly above `1` forces overflow even when that load is still at most the
number of unordered events.

A record's cardinality is the capacity of that chain, not the overflow. `forcedLoad C N`
equals `N - C` once `N` exceeds `C`, so it equals the record size only for the special
load `N = 2C`. That reading is false in this ontology and is not stated.
-/

namespace Unification.CausalSaturation

noncomputable section

open Classical
open Set
open Unification.CausalTime
open Unification.Saturation

variable {V : Type*} [Fintype V]

/-- **DEFINITION.** Distinct events in `S` are comparable under strict ancestry.
Comparability is `Ancestor`, read off the causal graph. It is not a time order. -/
def IsCausalChain (G : CausalGraph V) (S : Set V) : Prop :=
  ∀ u v : V, u ∈ S → v ∈ S → u ≠ v → G.Ancestor u v ∨ G.Ancestor v u

/-- **DEFINITION.** No two distinct events in `S` are ancestrally comparable. -/
def IsCausalAntichain (G : CausalGraph V) (S : Set V) : Prop :=
  ∀ u v : V, u ∈ S → v ∈ S → u ≠ v → ¬ G.Ancestor u v ∧ ¬ G.Ancestor v u

variable (G : CausalGraph V)

/-- **PROVED.** The empty set of events is a chain: there is no distinct pair to compare. -/
theorem empty_is_chain : IsCausalChain G (∅ : Set V) := by
  intro u _ hu _ _
  cases hu

/-- **PROVED.** A singleton is a chain: there is no distinct pair to compare. -/
theorem singleton_is_chain (a : V) : IsCausalChain G ({a} : Set V) := by
  intro u v hu hv hne
  simp only [mem_singleton_iff] at hu hv
  exact (hne (hu.trans hv.symm)).elim

/-- **DEFINITION.** Cardinality of `T` when its underlying set is a causal chain, and `0`
otherwise. The `0` branch is the absence of a chain, not a measured load. -/
def chainCard (T : Finset V) : ℕ :=
  if IsCausalChain G (T : Set V) then T.card else 0

/-- **DEFINITION.** Unfolding `chainCard` on a chain. -/
theorem chainCard_of_chain {T : Finset V} (h : IsCausalChain G (T : Set V)) :
    chainCard G T = T.card := by
  unfold chainCard
  rw [ite_eq_left h]

/-- **DEFINITION.** Unfolding `chainCard` off a chain. -/
theorem chainCard_of_not_chain {T : Finset V} (h : ¬ IsCausalChain G (T : Set V)) :
    chainCard G T = 0 := by
  unfold chainCard
  rw [ite_eq_right h]

/-- **PROVED.** A chain contribution never exceeds the finset's own cardinality. -/
theorem chainCard_le_card (T : Finset V) : chainCard G T ≤ T.card := by
  unfold chainCard
  split_ifs <;> simp

/-- **DEFINITION.** Order-capacity of `S`: the largest cardinality of a finset whose
underlying set lies in `S` and is a causal chain. Time extensions are not arguments. -/
def orderCapacity (S : Set V) : ℕ :=
  Finset.sup Finset.univ fun T : Finset V =>
    if (T : Set V) ⊆ S then chainCard G T else 0

/-- **PROVED.** Any causal chain inside `S` is a lower bound on `orderCapacity`. -/
theorem le_orderCapacity_of_subset_chain {T : Finset V} {S : Set V}
    (hsub : (T : Set V) ⊆ S) (hchain : IsCausalChain G (T : Set V)) :
    T.card ≤ orderCapacity G S := by
  unfold orderCapacity
  have hfun : (if (T : Set V) ⊆ S then chainCard G T else 0) = T.card := by
    rw [ite_eq_left hsub, chainCard_of_chain G hchain]
  rw [← hfun]
  exact Finset.le_sup (α := ℕ)
    (f := fun U : Finset V => if (U : Set V) ⊆ S then chainCard G U else 0)
    (Finset.mem_univ T)

/-- **PROVED.** No chain inside `S` is larger than `S` itself. -/
theorem orderCapacity_le_ncard (S : Set V) : orderCapacity G S ≤ S.ncard := by
  unfold orderCapacity
  refine Finset.sup_le fun T _ => ?_
  by_cases hsub : (T : Set V) ⊆ S
  · rw [ite_eq_left hsub]
    by_cases hchain : IsCausalChain G (T : Set V)
    · rw [chainCard_of_chain G hchain]
      have hn : (T : Set V).ncard = T.card := Set.ncard_coe_finset T
      rw [← hn]
      exact Set.ncard_le_ncard hsub
    · rw [chainCard_of_not_chain G hchain]
      exact Nat.zero_le _
  · rw [ite_eq_right hsub]
    exact Nat.zero_le _

/-- **PROVED.** On a causal chain, order-capacity equals the number of mutually
comparable events. -/
theorem chain_orderCapacity_eq {S : Set V} (hchain : IsCausalChain G S) :
    orderCapacity G S = S.ncard := by
  apply le_antisymm
  · exact orderCapacity_le_ncard G S
  · let T : Finset V := S.toFinset
    have hcoe : (T : Set V) = S := Set.coe_toFinset S
    have hsub : (T : Set V) ⊆ S := by rw [hcoe]
    have hTchain : IsCausalChain G (T : Set V) := by rwa [hcoe]
    have hle : T.card ≤ orderCapacity G S :=
      le_orderCapacity_of_subset_chain G hsub hTchain
    have hcard : T.card = S.ncard := by
      rw [← Set.ncard_coe_finset T, hcoe]
    exact hcard ▸ hle

/-- **PROVED.** Enlarging the event set cannot lower the longest chain. -/
theorem orderCapacity_mono {S T : Set V} (hST : S ⊆ T) :
    orderCapacity G S ≤ orderCapacity G T := by
  unfold orderCapacity
  refine Finset.sup_le fun U _ => ?_
  by_cases hS : (U : Set V) ⊆ S
  · have hT : (U : Set V) ⊆ T := hS.trans hST
    rw [ite_eq_left hS]
    refine le_trans ?_ (Finset.le_sup (α := ℕ)
      (f := fun W : Finset V => if (W : Set V) ⊆ T then chainCard G W else 0)
      (Finset.mem_univ U))
    rw [ite_eq_left hT]
  · rw [ite_eq_right hS]
    exact Nat.zero_le _

/-- **DEFINITION.** Unfolding `forcedLoad` at `orderCapacity`: a load at or below that
count is zero. Ancestry is not a hypothesis. -/
theorem orderCapacity_load_le_no_force {S : Set V} {N : ℝ}
    (hN : N ≤ (orderCapacity G S : ℝ)) :
    forcedLoad (orderCapacity G S : ℝ) N = 0 :=
  forcedLoad_eq_zero_of_le hN

/-- **DEFINITION.** Unfolding `forcedLoad` at `orderCapacity`: a load strictly above that
count equals the excess. Ancestry is not a hypothesis. -/
theorem orderCapacity_load_above {S : Set V} {N : ℝ}
    (hN : (orderCapacity G S : ℝ) < N) :
    forcedLoad (orderCapacity G S : ℝ) N = N - (orderCapacity G S : ℝ) ∧
      0 < forcedLoad (orderCapacity G S : ℝ) N := by
  have hle : (orderCapacity G S : ℝ) ≤ N := le_of_lt hN
  have heq := forcedLoad_eq_sub_of_ge hle
  refine ⟨heq, ?_⟩
  rw [heq]
  exact sub_pos.mpr hN

/-- **DEFINITION.** Unfolding `forcedLoad` at `orderCapacity G Set.univ`. A load at or
below that count is zero. Ancestry is not a hypothesis. -/
theorem graph_load_le_no_force {N : ℝ}
    (hN : N ≤ (orderCapacity G Set.univ : ℝ)) :
    forcedLoad (orderCapacity G Set.univ : ℝ) N = 0 :=
  orderCapacity_load_le_no_force G hN

/-- **DEFINITION.** Unfolding `forcedLoad` at `orderCapacity G Set.univ`. A load strictly
above that count equals the excess. Ancestry is not a hypothesis. -/
theorem graph_load_above_forces {N : ℝ}
    (hN : (orderCapacity G Set.univ : ℝ) < N) :
    forcedLoad (orderCapacity G Set.univ : ℝ) N =
        N - (orderCapacity G Set.univ : ℝ) ∧
      0 < forcedLoad (orderCapacity G Set.univ : ℝ) N :=
  orderCapacity_load_above G hN

/-- **PROVED.** On a chain, a load strictly above the number of mutually comparable
events forces overflow equal to the excess over that number. -/
theorem chain_load_above_forces {S : Set V} (hchain : IsCausalChain G S) {N : ℝ}
    (hN : (S.ncard : ℝ) < N) :
    forcedLoad (orderCapacity G S : ℝ) N = N - (S.ncard : ℝ) ∧
      0 < forcedLoad (orderCapacity G S : ℝ) N := by
  have hcast : (orderCapacity G S : ℝ) = (S.ncard : ℝ) :=
    congrArg Nat.cast (chain_orderCapacity_eq G hchain)
  have hlt : (orderCapacity G S : ℝ) < N := hcast.symm ▸ hN
  have habove := orderCapacity_load_above G hlt
  refine ⟨?_, habove.2⟩
  rw [habove.1, hcast]

/-- **PROVED.** On a chain, a load at or below the number of mutually comparable events
does not force overflow. -/
theorem chain_load_le_no_force {S : Set V} (hchain : IsCausalChain G S) {N : ℝ}
    (hN : N ≤ (S.ncard : ℝ)) :
    forcedLoad (orderCapacity G S : ℝ) N = 0 := by
  have hcast : (orderCapacity G S : ℝ) = (S.ncard : ℝ) :=
    congrArg Nat.cast (chain_orderCapacity_eq G hchain)
  exact orderCapacity_load_le_no_force G (hcast.symm ▸ hN)

/-- **PROVED.** The empty event set has order-capacity zero. -/
theorem empty_orderCapacity : orderCapacity G (∅ : Set V) = 0 := by
  simpa [Set.ncard_empty] using chain_orderCapacity_eq G (empty_is_chain G)

/-- **PROVED.** A chain inside an antichain has at most one event. -/
theorem antichain_finset_chain_card_le_one {S : Set V} {T : Finset V}
    (hanti : IsCausalAntichain G S) (hsub : (T : Set V) ⊆ S)
    (hchain : IsCausalChain G (T : Set V)) : T.card ≤ 1 := by
  by_contra hge
  have hlt : 1 < (T : Set V).ncard := by
    rw [Set.ncard_coe_finset]
    exact lt_of_not_ge hge
  obtain ⟨u, hu, v, hv, hne⟩ := (Set.one_lt_ncard (s := (T : Set V))).mp hlt
  have hcmp := hchain u v hu hv hne
  have hnot := hanti u v (hsub hu) (hsub hv) hne
  rcases hcmp with hanc | hanc
  · exact hnot.1 hanc
  · exact hnot.2 hanc

/-- **PROVED.** An antichain does not raise order-capacity above one. -/
theorem antichain_orderCapacity_le_one {S : Set V} (hanti : IsCausalAntichain G S) :
    orderCapacity G S ≤ 1 := by
  unfold orderCapacity
  refine Finset.sup_le fun T _ => ?_
  by_cases hsub : (T : Set V) ⊆ S
  · rw [ite_eq_left hsub]
    by_cases hchain : IsCausalChain G (T : Set V)
    · rw [chainCard_of_chain G hchain]
      exact antichain_finset_chain_card_le_one G hanti hsub hchain
    · rw [chainCard_of_not_chain G hchain]
      exact Nat.zero_le _
  · rw [ite_eq_right hsub]
    exact Nat.zero_le _

/-- **PROVED.** A nonempty antichain has order-capacity exactly one.
When the antichain has more than one event, that capacity is not its cardinality. -/
theorem antichain_nonempty_orderCapacity_eq_one {S : Set V}
    (hanti : IsCausalAntichain G S) (hne : S.Nonempty) :
    orderCapacity G S = 1 := by
  apply le_antisymm (antichain_orderCapacity_le_one G hanti)
  obtain ⟨a, ha⟩ := hne
  have hsub : (({a} : Finset V) : Set V) ⊆ S := by
    rw [Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr ha
  have hchain : IsCausalChain G (({a} : Finset V) : Set V) := by
    rw [Finset.coe_singleton]
    exact singleton_is_chain G a
  have hle := le_orderCapacity_of_subset_chain G hsub hchain
  rw [Finset.card_singleton] at hle
  exact hle

/-- **PROVED.** Once an antichain has two or more events, order-capacity is strictly
smaller than the number of events. Unordered events do not add capacity. -/
theorem antichain_capacity_lt_ncard {S : Set V}
    (hanti : IsCausalAntichain G S) (hcard : 1 < S.ncard) :
    orderCapacity G S < S.ncard := by
  have hpos : 0 < S.ncard := lt_trans Nat.zero_lt_one hcard
  have hne : S.Nonempty := (Set.ncard_pos).mp hpos
  rw [antichain_nonempty_orderCapacity_eq_one G hanti hne]
  exact hcard

/-- **PROVED.** A set that is both a chain and an antichain has at most one event.
Both comparisons are used: the chain supplies an ancestral pair, the antichain forbids it. -/
theorem chain_and_antichain_ncard_le_one {S : Set V}
    (hchain : IsCausalChain G S) (hanti : IsCausalAntichain G S) : S.ncard ≤ 1 := by
  by_contra hge
  obtain ⟨u, hu, v, hv, hne⟩ :=
    (Set.one_lt_ncard (s := S)).mp (lt_of_not_ge hge)
  rcases hchain u v hu hv hne with hanc | hanc
  · exact (hanti u v hu hv hne).1 hanc
  · exact (hanti u v hu hv hne).2 hanc

/-- **PROVED.** On every nonempty set of events, a load at most one does not force
overflow. A singleton is a chain, so the order-capacity is at least one. This is a
nonempty-set corollary: `IsCausalAntichain` is not a hypothesis, and the statement is
not a joint causal result. -/
theorem nonempty_load_le_one_no_force {S : Set V} (hne : S.Nonempty) {N : ℝ}
    (hN : N ≤ 1) :
    forcedLoad (orderCapacity G S : ℝ) N = 0 := by
  obtain ⟨a, ha⟩ := hne
  have hsub : (({a} : Finset V) : Set V) ⊆ S := by
    rw [Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr ha
  have hchain : IsCausalChain G (({a} : Finset V) : Set V) := by
    rw [Finset.coe_singleton]
    exact singleton_is_chain G a
  have hle := le_orderCapacity_of_subset_chain G hsub hchain
  rw [Finset.card_singleton] at hle
  exact orderCapacity_load_le_no_force G (le_trans hN (by exact_mod_cast hle))

/-- **PROVED.** On a nonempty antichain, a load strictly above one forces overflow
equal to the excess over one. When the antichain has more than one event, its
cardinality is not that threshold. -/
theorem antichain_load_above_one_forces {S : Set V}
    (hanti : IsCausalAntichain G S) (hne : S.Nonempty) {N : ℝ} (hN : 1 < N) :
    forcedLoad (orderCapacity G S : ℝ) N = N - 1 ∧
      0 < forcedLoad (orderCapacity G S : ℝ) N := by
  have heq : orderCapacity G S = 1 :=
    antichain_nonempty_orderCapacity_eq_one G hanti hne
  have hcast : (orderCapacity G S : ℝ) = 1 := by exact_mod_cast heq
  have habove := orderCapacity_load_above G (hcast.symm ▸ hN)
  refine ⟨?_, habove.2⟩
  rw [habove.1, hcast]

/-- **PROVED.** Same cardinality, same load, split by causal structure.
For `1 < N ≤ k`, an antichain `S` and a chain `T` of cardinality `k`
give `forcedLoad (orderCapacity G S) N = N - 1 > 0` and
`forcedLoad (orderCapacity G T) N = 0`. `IsCausalAntichain` sets the capacity of `S`
to `1`. `IsCausalChain` sets the capacity of `T` to `k`, which still covers `N`.
The bound `1 < k` follows from `1 < N` and `N ≤ k`. -/
theorem chain_antichain_same_card_load_split {k : ℕ} {S T : Set V}
    (hanti : IsCausalAntichain G S) (hScard : S.ncard = k)
    (hchain : IsCausalChain G T) (hTcard : T.ncard = k)
    {N : ℝ} (hNlo : 1 < N) (hNhi : N ≤ (k : ℝ)) :
    forcedLoad (orderCapacity G S : ℝ) N = N - 1 ∧
      0 < forcedLoad (orderCapacity G S : ℝ) N ∧
      forcedLoad (orderCapacity G T : ℝ) N = 0 := by
  have hk : 1 < k := by
    exact_mod_cast (lt_of_lt_of_le hNlo hNhi : (1 : ℝ) < (k : ℝ))
  have hSlt : 1 < S.ncard := by
    rw [hScard]
    exact hk
  have hSne : S.Nonempty := (Set.ncard_pos).mp (lt_trans Nat.zero_lt_one hSlt)
  have hS := antichain_load_above_one_forces G hanti hSne hNlo
  have hTcast : (T.ncard : ℝ) = (k : ℝ) := by exact_mod_cast hTcard
  have hT := chain_load_le_no_force G hchain (hTcast.symm ▸ hNhi)
  exact ⟨hS.1, hS.2, hT⟩

/-- **DEFINITION.** `CausalRecord.chained` is pairwise ancestry, written as `IsCausalChain`. -/
theorem record_is_chain (R : CausalRecord G) : IsCausalChain G R.nodes :=
  fun _ _ hu hv hne => R.chained hu hv hne

/-- **PROVED.** A causal record's order-capacity is the number of events on the record. -/
theorem record_orderCapacity_eq (R : CausalRecord G) :
    orderCapacity G R.nodes = R.nodes.ncard :=
  chain_orderCapacity_eq G (record_is_chain G R)

/-- **PROVED.** A load strictly above a causal record's event count forces overflow
equal to the excess over that count. -/
theorem record_load_above_forces (R : CausalRecord G) {N : ℝ}
    (hN : (R.nodes.ncard : ℝ) < N) :
    forcedLoad (orderCapacity G R.nodes : ℝ) N = N - (R.nodes.ncard : ℝ) ∧
      0 < forcedLoad (orderCapacity G R.nodes : ℝ) N :=
  chain_load_above_forces G (record_is_chain G R) hN

/-- **PROVED.** A load at or below a causal record's event count does not force overflow. -/
theorem record_load_le_no_force (R : CausalRecord G) {N : ℝ}
    (hN : N ≤ (R.nodes.ncard : ℝ)) :
    forcedLoad (orderCapacity G R.nodes : ℝ) N = 0 :=
  chain_load_le_no_force G (record_is_chain G R) hN

/-- **PROVED.** The image of a causal path is a chain, and `causalPath_order_iff` makes
its event count equal to the index count. Injectivity and the ancestor order are both used. -/
theorem path_range_chain_ncard {n : ℕ} (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩)) :
    IsCausalChain G (Set.range obs) ∧ (Set.range obs).ncard = n := by
  obtain ⟨hinj, hlt, _⟩ := causalPath_order_iff G obs hstep
  refine ⟨?_, ?_⟩
  · intro u v hu hv hne
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    have hneij : i ≠ j := fun h => hne (congrArg obs h)
    rcases lt_trichotomy i j with hij | hij | hij
    · exact Or.inl ((hlt i j).mp hij)
    · exact (hneij hij).elim
    · exact Or.inr ((hlt j i).mp hij)
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **PROVED.** The order-capacity of a causal path's image equals the number of
observed events. -/
theorem path_orderCapacity_eq {n : ℕ} (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩)) :
    orderCapacity G (Set.range obs) = n := by
  obtain ⟨hchain, hcard⟩ := path_range_chain_ncard G obs hstep
  rw [chain_orderCapacity_eq G hchain, hcard]

/-- **PROVED.** A load strictly above a causal path's event count forces overflow equal
to the excess over that count, on the path's own image. -/
theorem path_load_above_forces {n : ℕ} (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩))
    {N : ℝ} (hN : (n : ℝ) < N) :
    forcedLoad (orderCapacity G (Set.range obs) : ℝ) N = N - (n : ℝ) ∧
      0 < forcedLoad (orderCapacity G (Set.range obs) : ℝ) N := by
  obtain ⟨hchain, hcard⟩ := path_range_chain_ncard G obs hstep
  have hcast : (Set.range obs).ncard = n := hcard
  have habove := chain_load_above_forces G hchain (hcast.symm ▸ hN)
  simpa [hcast] using habove

/-- **PROVED.** A load at or below a causal path's event count does not force overflow
on the path's own image. -/
theorem path_load_le_no_force {n : ℕ} (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩))
    {N : ℝ} (hN : N ≤ (n : ℝ)) :
    forcedLoad (orderCapacity G (Set.range obs) : ℝ) N = 0 := by
  obtain ⟨hchain, hcard⟩ := path_range_chain_ncard G obs hstep
  exact chain_load_le_no_force G hchain (hcard.symm ▸ hN)

/-- **PROVED.** A causal path of `n` events is a chain in the whole graph, so the graph's
longest chain is at least `n`. This is a lower bound, not the saturation threshold of `G`
unless the path realises the longest chain. -/
theorem graph_orderCapacity_ge_path {n : ℕ} (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩)) :
    n ≤ orderCapacity G Set.univ := by
  have hcap : orderCapacity G (Set.range obs) = n := path_orderCapacity_eq G obs hstep
  have hmono : orderCapacity G (Set.range obs) ≤ orderCapacity G Set.univ :=
    orderCapacity_mono G (Set.subset_univ _)
  exact hcap ▸ hmono

/-- **PROVED.** A load at most the number of observed events on some causal path does
not force overflow on the whole graph, because that path is a chain and the graph's
capacity is at least the number of observed events. A longer chain may sit above this
path. Overflow on the whole graph is `forcedLoad` at `orderCapacity G Set.univ`. -/
theorem path_load_le_length_on_graph_no_force {n : ℕ} (obs : Fin n → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Ancestor (obs ⟨i, Nat.lt_of_succ_lt hi⟩) (obs ⟨i + 1, hi⟩))
    {N : ℝ} (hN : N ≤ (n : ℝ)) :
    forcedLoad (orderCapacity G Set.univ : ℝ) N = 0 := by
  refine graph_load_le_no_force G ?_
  exact le_trans hN (Nat.cast_le.mpr (graph_orderCapacity_ge_path G obs hstep))

end

end Unification.CausalSaturation

#print axioms Unification.CausalSaturation.empty_is_chain
#print axioms Unification.CausalSaturation.singleton_is_chain
#print axioms Unification.CausalSaturation.chainCard_le_card
#print axioms Unification.CausalSaturation.le_orderCapacity_of_subset_chain
#print axioms Unification.CausalSaturation.orderCapacity_le_ncard
#print axioms Unification.CausalSaturation.chain_orderCapacity_eq
#print axioms Unification.CausalSaturation.orderCapacity_mono
#print axioms Unification.CausalSaturation.orderCapacity_load_le_no_force
#print axioms Unification.CausalSaturation.orderCapacity_load_above
#print axioms Unification.CausalSaturation.graph_load_le_no_force
#print axioms Unification.CausalSaturation.graph_load_above_forces
#print axioms Unification.CausalSaturation.chain_load_above_forces
#print axioms Unification.CausalSaturation.chain_load_le_no_force
#print axioms Unification.CausalSaturation.empty_orderCapacity
#print axioms Unification.CausalSaturation.antichain_finset_chain_card_le_one
#print axioms Unification.CausalSaturation.antichain_orderCapacity_le_one
#print axioms Unification.CausalSaturation.antichain_nonempty_orderCapacity_eq_one
#print axioms Unification.CausalSaturation.antichain_capacity_lt_ncard
#print axioms Unification.CausalSaturation.chain_and_antichain_ncard_le_one
#print axioms Unification.CausalSaturation.nonempty_load_le_one_no_force
#print axioms Unification.CausalSaturation.antichain_load_above_one_forces
#print axioms Unification.CausalSaturation.chain_antichain_same_card_load_split
#print axioms Unification.CausalSaturation.record_orderCapacity_eq
#print axioms Unification.CausalSaturation.record_load_above_forces
#print axioms Unification.CausalSaturation.record_load_le_no_force
#print axioms Unification.CausalSaturation.path_range_chain_ncard
#print axioms Unification.CausalSaturation.path_orderCapacity_eq
#print axioms Unification.CausalSaturation.path_load_above_forces
#print axioms Unification.CausalSaturation.path_load_le_no_force
#print axioms Unification.CausalSaturation.graph_orderCapacity_ge_path
#print axioms Unification.CausalSaturation.path_load_le_length_on_graph_no_force
