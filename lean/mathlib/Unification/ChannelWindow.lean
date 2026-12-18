import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Uniform finite windows for open neighbourhoods of exact fibres

The neighbourhood used for the uniform bound may be centred on a
different fibre from that of the test point. Compactness first
replaces an exact history by a window at each centre, then gives one
common length and tolerance. No bound on fibre sizes is used here.
-/

namespace Unification.ChannelBound

open Set

variable {X : Type} [MetricSpace X] {d : ℕ}

def Close (R : ℤ → X → Fin d → ℝ) (n : ℕ) (x y : X) : Prop :=
  ∀ j : ℤ, j.natAbs ≤ n → ∀ i,
    dist (R j x i) (R j y i) ≤ 1 / ((n : ℝ) + 1)

omit [MetricSpace X] in
theorem close_antitone {R : ℤ → X → Fin d → ℝ} {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (h : Close R n x y) : Close R m x y := by
  intro j hj i
  exact (h j (hj.trans hmn) i).trans
    (one_div_le_one_div_of_le (by positivity) (by gcongr))

theorem close_closed {R : ℤ → X → Fin d → ℝ} (hR : ∀ j, Continuous (R j)) (n : ℕ) :
    IsClosed {p : X × X | Close R n p.1 p.2} := by
  simp only [Close, Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
  have hc := (continuous_apply i).comp (hR j)
  exact isClosed_le ((hc.comp continuous_fst).dist (hc.comp continuous_snd)) continuous_const

omit [MetricSpace X] in
theorem close_all {R : ℤ → X → Fin d → ℝ} {x y : X} (h : ∀ n, Close R n x y) :
    ∀ j, R j x = R j y := by
  intro j
  funext i
  by_contra hne
  have hp := dist_pos.mpr hne
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / dist (R j x i) (R j y i))
  let N := max n j.natAbs
  have hl := (le_div_iff₀ (show 0 < (N : ℝ) + 1 by positivity)).mp
    (h N j (le_max_right _ _) i)
  have hh : 1 < ((N : ℝ) + 1) * dist (R j x i) (R j y i) :=
    (div_lt_iff₀ hp).mp (hn.trans_le ((Nat.cast_le.mpr (le_max_left _ _)).trans
      (le_add_of_nonneg_right zero_le_one)))
  linarith

variable [CompactSpace X]

theorem one_window {R : ℤ → X → Fin d → ℝ} (hR : ∀ j, Continuous (R j))
    (x : X) {O : Set X} (ho : IsOpen O) (hf : ∀ y, (∀ j, R j x = R j y) → y ∈ O) :
    ∃ n : ℕ, ∀ y, Close R n x y → y ∈ O := by
  let U (n : ℕ) := {y | Close R n x y}ᶜ
  have hu (n) : IsOpen (U n) :=
    ((close_closed hR n).preimage (continuous_const.prodMk continuous_id)).isOpen_compl
  have hm : Monotone U := fun _ _ hmn _ h hy => h (close_antitone hmn hy)
  have cover : Oᶜ ⊆ ⋃ n, U n := by
    intro y hy
    apply mem_iUnion.mpr
    by_contra hn
    exact hy (hf y (close_all (fun n => by_contra fun h => hn ⟨n,h⟩)))
  obtain ⟨n,hn⟩ := ho.isClosed_compl.isCompact.elim_directed_cover U hu cover hm.directed_le
  exact ⟨n,fun y h => by_contra fun hy => hn hy h⟩

theorem open_window {R : ℤ → X → Fin d → ℝ} (hR : ∀ j, Continuous (R j))
    (n : ℕ) {O : Set X} (ho : IsOpen O) :
    IsOpen {x | ∀ y, Close R n x y → y ∈ O} := by
  let F : Set (X × X) := {p | Close R n p.1 p.2} ∩ Prod.snd ⁻¹' Oᶜ
  have hc : IsClosed F := (close_closed hR n).inter (ho.isClosed_compl.preimage continuous_snd)
  have e : {x | ∀ y, Close R n x y → y ∈ O} = (Prod.fst '' F)ᶜ := by
    ext x
    constructor
    · rintro h ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      exact hv (h v hu)
    · intro h y hy
      exact by_contra fun hn => h ⟨(x,y),⟨hy,hn⟩,rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

theorem uniform_window {R : ℤ → X → Fin d → ℝ} (hR : ∀ j, Continuous (R j))
    (O : X → Set X) (ho : ∀ x, IsOpen (O x))
    (hf : ∀ x y, (∀ j, R j x = R j y) → y ∈ O x) :
    ∃ n : ℕ, ∀ x : X, ∃ z : X, ∀ y, Close R n x y → y ∈ O z := by
  let U (n : ℕ) := ⋃ z, {x | ∀ y, Close R n x y → y ∈ O z}
  have hu (n) : IsOpen (U n) := isOpen_iUnion fun z => open_window hR n (ho z)
  have hm : Monotone U := by
    intro m n hmn x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨z,fun y hy => hz y (close_antitone hmn hy)⟩
  have cover : univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨n,hn⟩ := one_window hR x (ho x) (hf x)
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨x,hn⟩⟩
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover U hu cover hm.directed_le
  exact ⟨n,fun x => mem_iUnion.mp (hn (mem_univ x))⟩

end Unification.ChannelBound

#print axioms Unification.ChannelBound.close_antitone
#print axioms Unification.ChannelBound.close_closed
#print axioms Unification.ChannelBound.close_all
#print axioms Unification.ChannelBound.one_window
#print axioms Unification.ChannelBound.open_window
#print axioms Unification.ChannelBound.uniform_window
