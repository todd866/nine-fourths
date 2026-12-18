import Unification.ChannelGrid
import Unification.ChannelWindow
import Unification.CountableFibres

/-!
# Splitting a block of observations at each tick

A record with countable fibres admits a uniform window for splitting
the feasible states into disjoint small open pieces. For n consecutive
ticks the windows overlap, so the total coordinate count is (n+2L)d.
-/

namespace Unification.ChannelBound

open Set

variable {X : Type} [MetricSpace X] {d : ℕ} {R : ℤ → X → Fin d → ℝ}

def SplitAt (δ : ℝ) (S : Set X) : Prop :=
  ∃ U : Finset (Set X), (∀ V ∈ U, IsOpen V ∧ Metric.diam V < δ) ∧
    (∀ x ∈ S, ∃ V ∈ U, x ∈ V) ∧
    (∀ V ∈ U, ∀ W ∈ U, ∀ x, x ∈ V → x ∈ W → V = W)

theorem uniform_split [CompactSpace X] (hR : ∀ j, Continuous (R j))
    (hc : ∀ x, {y | ∀ j, R j x = R j y}.Countable) {δ : ℝ} (hd : 0 < δ) :
    ∃ L : ℕ, ∀ S : Set X, (∀ x ∈ S, ∀ y ∈ S, Close R L x y) → SplitAt δ S := by
  have hs (x : X) : SplitAt δ {y | ∀ j, R j x = R j y} := by
    have hk : IsClosed {y | ∀ j, R j x = R j y} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq continuous_const (hR j)
    exact fibre_split hk.isCompact (hc x) hd
  unfold SplitAt at hs
  choose U hu hf hj using hs
  let O (x : X) := ⋃ V ∈ U x, V
  have ho (x : X) : IsOpen (O x) :=
    isOpen_iUnion fun V => isOpen_iUnion fun hv => (hu x V hv).1
  obtain ⟨L,hL⟩ := uniform_window hR O ho (by
    intro x y h
    obtain ⟨V,hV,hy⟩ := hf x y h
    exact mem_iUnion₂.mpr ⟨V,hV,hy⟩)
  refine ⟨L,fun S hS => ?_⟩
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨z,hz⟩ := hL x
    refine ⟨U z,hu z,?_,hj z⟩
    intro y hy
    obtain ⟨V,hV,hv⟩ := mem_iUnion₂.mp (hz y (hS x hx y hy))
    exact ⟨V,hV,hv⟩
  · exact ⟨∅,by simp,fun y hy => (hn ⟨y,hy⟩).elim,by simp⟩

omit [MetricSpace X] in
theorem reading_iterate {T : X → X} (he : ∀ j x, R j (T x) = R (j+1) x)
    (j : ℤ) (n : ℕ) (x : X) : R j (T^[n] x) = R (j+n) x := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', he, ih]
    congr 1
    omega

abbrev BlockIndex (L n d : ℕ) :=
  ↥(Finset.Icc (-(L : ℤ)) ((L : ℤ) + n - 1)) × Fin d

theorem block_card (L n d : ℕ) :
    Fintype.card (BlockIndex L n d) = (n + 2*L) * d := by
  unfold BlockIndex
  rw [Fintype.card_prod, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

theorem coloured_blocks {T : X → X} (hR : ∀ j, Continuous (R j))
    (he : ∀ j x, R j (T x) = R (j+1) x) (L n : ℕ) :
    ∃ (A : Type) (B : A → Set X) (c : A → Fin ((n + 2*L)*d + 1)),
      (∀ a, IsOpen (B a)) ∧ (∀ x, ∃ a, x ∈ B a) ∧
      (∀ a b, c a = c b → ∀ x, x ∈ B a → x ∈ B b → a = b) ∧
      (∀ a, ∀ r : Fin n, ∀ x ∈ B a, ∀ y ∈ B a, Close R L (T^[r.val] x) (T^[r.val] y)) := by
  let F (x : X) (k : BlockIndex L n d) := R k.1.val x k.2
  have hF : Continuous F :=
    continuous_pi fun k => (continuous_apply k.2).comp (hR k.1.val)
  obtain ⟨A,V,c,ho,hc,hs,hv⟩ := small_grid (I := BlockIndex L n d)
    (show 0 < 1 / ((L : ℝ) + 1) by positivity)
  rw [← block_card]
  refine ⟨A,fun a => F ⁻¹' V a,c,fun a => (ho a).preimage hF,fun x => hc (F x),
    fun a b hab x => hs a b hab (F x),?_⟩
  intro a r x hx y hy j hj i
  rw [reading_iterate he, reading_iterate he]
  let k : BlockIndex L n d := (⟨j+r.val,Finset.mem_Icc.mpr (by omega)⟩,i)
  exact (hv a (F x) hx (F y) hy k).le

end Unification.ChannelBound

#print axioms Unification.ChannelBound.uniform_split
#print axioms Unification.ChannelBound.reading_iterate
#print axioms Unification.ChannelBound.block_card
#print axioms Unification.ChannelBound.coloured_blocks
