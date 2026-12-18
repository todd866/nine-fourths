-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceAccounting
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sort

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Interpolation space along a motion

Use the seam-energy debit to count new marks. Added to the insertion
energies, the remaining seam energies pay for the pole degrees.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
open Finset
open scoped Classical

variable {F T E V X : Type} {r t P g H U : ℕ} (s : Stage F r t T V E X)

theorem portWeight_eq_sum (v : V) (h : ((s.ports v).map Prod.fst).Nodup) :
    portWeight s.scene.level (s.scene.cell v).ports = ∑ e ∈ s.edges v, s.scene.level e := by
  unfold ports at h
  rw [edges, List.sum_toFinset _ h, List.map_map]
  rfl

variable [Fintype V]

theorem energy_le (P H : ℕ) (v : V) :
    P * sumA (s.scene.cell v).stations + sumB (s.scene.cell v).stations ≤
      (s.ledger P H).mobile v + (s.ledger P H).collected v := by
  simp only [ledger, tally, sumA, sumB]
  generalize (s.scene.cell v).stations = us
  induction us with
  | nil => simp
  | cons a as ih =>
    have ha : P * a.a + a.b ≤ a.label.role.mobile (2 * P * H) (energyOf P a) +
        a.label.role.collected (energyOf P a) := by
      cases a.label.role <;> simp [Role.mobile, Role.collected, energyOf]
    simp only [List.map_cons, List.sum_cons, mul_add]
    omega

variable [Field F] [Fintype E] {s} {s' : Stage F r t T V E X}

theorem Reach.room (h : s.Reach P g H U s') (hp : 0 < P) (hh : 0 < H)
    (unique : ∀ v, ((s.ports v).map Prod.fst).Nodup) (M N : ℕ)
    (hm : ∀ v, (2 * P * H) * (s.scene.cell v).positions.length +
      (∑ e ∈ s.edges v, P * s.scene.level e) ≤ (2 * P * H) * M)
    (hn : ∀ v, (s.ledger P H).cost g v +
      (1 + 2 * g) * (∑ e ∈ s.edges v, P * s.scene.level e) ≤ N) : s'.Room M N := by
  intro v
  have he := h.budget
  have pt := congrFun h.ports_eq v
  change (s'.scene.cell v).ports = (s.scene.cell v).ports at pt
  constructor
  · have hs : (s'.scene.cell v).positions.length + (∑ e ∈ s.edges v, s.hits e) ≤
        (s.scene.cell v).positions.length + (∑ e ∈ s.edges v, s'.hits e) := by
      have := h.stations_le v
      simp only [Cell.positions, List.length_append, List.length_map, pt]
      omega
    have hsum : (2 * P * H) * (∑ e ∈ s.edges v, s'.hits e) ≤
        (∑ e ∈ s.edges v, P * s.scene.level e) + (2 * P * H) * (∑ e ∈ s.edges v, s.hits e) := by
      rw [mul_sum, mul_sum, ←sum_add_distrib]
      exact sum_le_sum fun e _ => le_trans (Nat.le_add_left _ _) (he.edge e)
    have hs' := Nat.mul_le_mul_left (2 * P * H) hs
    simp only [mul_add] at hs'
    have := hm v
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * P * H by positivity)
    omega
  · have ht := (he.site v).trans (hn v)
    have hcost := s'.energy_le P H v
    have ha := Nat.le_mul_of_pos_left (sumA (s'.scene.cell v).stations) hp
    have hb := Nat.le_mul_of_pos_left ((s'.ledger P H).mobile v) (show 0 < 1 + 2 * g by omega)
    have huniq : ((s'.ports v).map Prod.fst).Nodup := by rw [h.ports_eq]; exact unique v
    have hw : portWeight s'.scene.level (s'.scene.cell v).ports ≤
        (1 + 2 * g) * ∑ e ∈ s.edges v, (s'.ledger P H).seam e := by
      rw [s'.portWeight_eq_sum v huniq, h.edges_eq]
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
      exact sum_le_sum fun e _ => Nat.le_mul_of_pos_left _ hp
    unfold Ledger.cost at ht
    unfold Cell.bigA
    omega

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end

/-!
# Distinguishing private residues from untouched auxiliary marks

A fresh residue reads the numbered wire created by a crossing. It has
zero first-sphere energy. Residues without a numbered wire have never
been moved or fused, so retain their original bounds on both energies.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface
open Finset Function
open scoped Classical

variable {F T V E X : Type} {r t P g H U : ℕ}

def thinStation (u : Station F r t (Tag V T) X) : Prop :=
  u.label.role = .residue ∧ ∀ k ∈ u.label.reads, k.isLeft

def thinCount (us : List (Station F r t (Tag V T) X)) :=
  (us.map fun u => if thinStation u then 1 else 0).sum

def heavyCount (us : List (Station F r t (Tag V T) X)) :=
  (us.map fun u => if thinStation u then 0 else 1).sum

private theorem parts (us : List (Station F r t (Tag V T) X)) :
    thinCount us + heavyCount us = us.length := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    unfold thinCount heavyCount at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

namespace Stage
variable [Field F] {s s' : Stage F r t T V E X}

theorem Step.counts (h : Step P g H U s s') (z : V) :
    thinCount (s'.scene.cell z).stations ≤ thinCount (s.scene.cell z).stations ∧
      heavyCount (s'.scene.cell z).stations + (∑ e ∈ s.edges z, s.hits e) ≤
        heavyCount (s.scene.cell z).stations + ∑ e ∈ s.edges z, s'.hits e := by
  have hsize := h.stations_le z
  have hp := parts (s.scene.cell z).stations
  have hp' := parts (s'.scene.cell z).stations
  suffices ht : thinCount (s'.scene.cell z).stations = thinCount (s.scene.cell z).stations ∨
      (thinCount (s'.scene.cell z).stations + 1 = thinCount (s.scene.cell z).stations ∧
        (s'.scene.cell z).stations.length < (s.scene.cell z).stations.length ∧ s'.hits = s.hits) by
    rcases ht with ht | ⟨ht, hl, he⟩
    · omega
    · rw [he]; omega
  cases h with
  | perm v ls hs =>
    left
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self, thinCount]
      exact (hs.symm.map _).sum_eq
    · simp [put, Scene.put, he]
  | expire v c u hv ha =>
    left
    by_cases he : z = v <;> simp [freeze, put, Scene.put, he, hv, Cell.insert, thinCount, thinStation, ha]
  | merge v c a b n hv ha _ j q =>
    by_cases he : z = v
    · subst z
      have hb : ¬thinStation b := by simp [thinStation, ha]
      have hm : ¬thinStation (mergeAt a b (a.label.join b.label) q) := by
        by_cases h : a.label.role = .collector <;> simp [thinStation, mergeAt, Surface.merge, Tag.join, ha, h]
      by_cases ha' : thinStation a
      · right
        simp [put, Scene.put, hv, Cell.insert, thinCount, hb, hm, ha', add_comm]
        rfl
      · left
        simp [put, Scene.put, hv, Cell.insert, thinCount, hb, hm, ha']
        rfl
    · left
      simp [put, Scene.put, he]
  | cross v w j L R u a S i n hv hw ne _ _ ha =>
    left
    by_cases h : z = w
    · simp [advance, Scene.crossed, h, hw, Passage.right, Cell.insert, Cell.pull, Station.pull,
        Passage.arrives, transfer, Tag.take, thinCount, thinStation, Function.comp_def]
    by_cases h' : z = v
    · simp [advance, Scene.crossed, h', ne, hv, ha, Passage.left, Cell.insert, Cell.pull, Station.pull,
        Passage.leaves, residue, Tag.leave, thinCount, thinStation, Function.comp_def]
    simp [advance, Scene.crossed, h, h', Cell.pull, Station.pull, thinCount, thinStation, Function.comp_def]

theorem Reach.counts (h : s.Reach P g H U s') (v : V) :
    thinCount (s'.scene.cell v).stations ≤ thinCount (s.scene.cell v).stations ∧
      heavyCount (s'.scene.cell v).stations + (∑ e ∈ s.edges v, s.hits e) ≤
        heavyCount (s.scene.cell v).stations + ∑ e ∈ s.edges v, s'.hits e := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail r q ih =>
    have hs := q.counts v
    rw [Reach.edges_eq r] at hs
    omega

theorem Reach.hidden_le (h : s.Reach P g H U s') {M : ℕ} (init : ∀ k ∈ s.hidden, k ≤ M)
    (bnd : ∀ y, s.Reach P g H U y → ∀ v a, a ∈ (y.scene.cell v).stations → a.b ≤ M) :
    ∀ k ∈ s'.hidden, k ≤ M := by
  induction h with
  | refl => exact init
  | tail r q ih =>
    cases q with
    | perm => exact ih
    | expire => exact ih
    | merge => exact ih
    | cross v w j L R u a S i n hv =>
      intro k hk
      rcases List.mem_cons.mp hk with he|he
      · rw [he]; exact bnd _ r v u (by simp [hv, Cell.insert])
      · exact ih k he

/-- A residue either has the initial auxiliary energy bounds or has
zero first-sphere energy. The numbered-wire read distinguishes them. -/
def Residues (s : Stage F r t T V E X) (A B : ℕ) : Prop :=
  ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role = .residue →
    if thinStation u then u.a ≤ A ∧ u.b ≤ B else u.a = 0

theorem Step.residues (h : Step P g H U s s') {A B : ℕ} (initial : s.Residues A B) :
    s'.Residues A B := by
  cases h with
  | perm v ls hs =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self] at hb
      exact hs.mem_iff.mpr hb
    · simp [put, Scene.put, he] at hb
      exact hb
  | expire v c u hv =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [freeze, put, Scene.put, update_self, Cell.insert] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · cases hr
      · rw [hv]; exact List.mem_cons_of_mem _ hm
    · simp [freeze, put, Scene.put, he] at hb
      exact hb
  | merge v c a u n hv ha _ j q =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self, Cell.insert] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · by_cases h : a.label.role = .collector <;>
          simp [mergeAt, Surface.merge, Tag.join, h, ha] at hr
      · rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · simp [put, Scene.put, he] at hb
      exact hb
  | cross v w j L R u a S i n hv hw ne =>
    intro z (b : Station F r t (Tag V T) (Stack X t s.hidden × Level t u.b)) hb hr
    by_cases hz : z = w
    · subst z
      simp only [advance, Scene.crossed, update_self, Passage.right, Cell.insert, Cell.pull] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · cases hr
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact initial w q (by rw [hw]; exact hq) hr
    by_cases hz' : z = v
    · subst z
      simp only [advance, Scene.crossed, update_of_ne ne, update_self, Passage.left, Cell.insert, Cell.pull] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · simp [thinStation, Passage.leaves, residue, Tag.leave]
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact initial v q (by rw [hv]; exact List.mem_cons_of_mem _ hq) hr
    simp only [advance, Scene.crossed, update_of_ne hz, update_of_ne hz', Cell.pull] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact initial z q hq hr

theorem Reach.residues (h : s.Reach P g H U s') {A B : ℕ} (initial : s.Residues A B) :
    s'.Residues A B := by
  induction h with
  | refl => exact initial
  | tail _ q ih => exact q.residues ih

omit [Field F] in
theorem Residues.classify {A B : ℕ} (h : s.Residues A B) (stop : s.Stopped) (v : V)
    (u : s.St) (hu : u ∈ (s.scene.cell v).stations) :
    (thinStation u → u.a ≤ A ∧ u.b ≤ B) ∧
    (¬thinStation u → u.label.role ≠ .collector → u.a = 0) := by
  refine ⟨fun ht => by simpa [ht] using h v u hu ht.1, fun ht hc => ?_⟩
  cases hr : u.label.role with
  | active i => exact (stop v u hu i hr).elim
  | collector => exact (hc hr).elim
  | residue => simpa [ht] using h v u hu hr

end Stage
end Unification.OmegaNetworks.Compression.Sphere.Surface
end

/-! # Finite expansions with a common scalar for all exterior assignments -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P : ℕ}

theorem trace_mul (t : ℕ) (x : X) (l : List ℕ) (a : F) (f : Stack X t l → F) :
    traceStack t x l (fun y => a * f y) = a * traceStack t x l f := by
  induction l with
  | nil => rfl
  | cons n l ih => simp only [traceStack, ← mul_sum, ih]

theorem trace_sum {I : Type} [Fintype I] (t : ℕ) (x : X) (l : List ℕ)
    (f : I → Stack X t l → F) :
    traceStack t x l (fun y => ∑ i, f i y) = ∑ i, traceStack t x l (f i) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [traceStack, ← ih]
    congr 1
    funext y
    exact sum_comm

namespace Stage

def observe (s : Stage F r t T V E X) (P : ℕ) (v : V) (f : Test F r t) (x : X) :=
  traceStack t x s.hidden (s.scene.observe P v f)

theorem observe_forms (s : Stage F r t T V E X) (v : V) : s.observe P v forms = s.value P := by
  unfold observe value
  rw [funext (s.scene.observe_forms v)]

/-- A bounded linear combination of stages, valid as a table identity. -/
def Terms (P : ℕ) (good : Stage F r t T V E X → Prop) (n : ℕ) (f : X → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → F) (y : I → Stage F r t T V E X),
    Fintype.card I ≤ n ∧ (∀ i, good (y i)) ∧ ∀ x, f x = ∑ i, c i * (y i).value P x

namespace Terms
variable {good : Stage F r t T V E X → Prop} {n m : ℕ} {f : X → F}

theorem mono (h : Terms P good n f) (e : n ≤ m) : Terms P good m f := by
  obtain ⟨I, fi, c, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, c, y, hc.trans e, hy, hf⟩

theorem one {s : Stage F r t T V E X} (h : good s) : Terms P good 1 (s.value P) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => s, by simp, fun _ => h, by simp⟩

theorem scale (h : Terms P good n f) (a : F) : Terms P good n (fun x => a * f x) := by
  obtain ⟨I, fi, c, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, fun i => a * c i, y, hc, hy, fun x => by simp only [hf, mul_sum, mul_assoc]⟩

theorem combine {I : Type} [Fintype I] (c : I → F) (u : I → X → F)
    (hu : ∀ i, Terms P good n (u i)) : Terms P good (Fintype.card I * n) (fun x => ∑ i, c i * u i x) := by
  unfold Terms at hu ⊢
  choose A hA k y hk hy he using hu
  let _ := hA
  refine ⟨Σ i, A i, inferInstance, fun i => c i.1 * k i.1 i.2, fun i => y i.1 i.2,
    ?_, fun i => hy i.1 i.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun i _ => hk i)
  · simp only [he, mul_sum, Fintype.sum_sigma, mul_assoc]

end Terms
end Stage
end Unification.OmegaNetworks.Compression.Sphere.Surface
end

/-! # Preservation of positions and the moving clock -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U : ℕ}

@[simp] theorem Cell.positions_insert (c : Cell F r t T E X) (u : Station F r t T X) :
    (c.insert u).positions = u.pos :: c.positions := rfl

@[simp] theorem Cell.positions_pull {Y K : Type} (c : Cell F r t T E X) (f : Y → X) (q : T → K) :
    (c.pull f q).positions = c.positions := by simp [Cell.positions, Cell.pull, Station.pull, Function.comp_def]

namespace Stage

variable {s : Stage F r t T V E X}

private theorem valid_of_one (hd : ∀ v, (s.scene.cell v).positions.Nodup)
    (hc : ∀ v, ∃ u ∈ (s.scene.cell v).stations, u.label.role = .collector)
    (v : V) (u : s.St) (hu : u.label.role.clock ≤ U)
    (h : ∀ w b, b ∈ (s.scene.cell w).stations → b.label.role.clock ≠ 0 → w = v ∧ b = u) :
    s.Valid U := by
  refine ⟨hd, hc, ?_, ?_⟩
  · intro w b hb
    by_cases hz : b.label.role.clock = 0
    · simp [hz]
    rw [(h w b hb hz).2]
    exact hu
  · intro w b hb hb' w' a ha ha'
    obtain ⟨rfl, rfl⟩ := h w b hb hb'
    exact h w' a ha ha'

theorem Valid.choose (h : s.Valid U) (hs : ¬ s.Stopped) :
    ∃ (v : V) (a b : List s.St) (u : s.St) (n : ℕ),
      (s.scene.cell v).stations = a ++ u :: b ∧ u.label.role = .active n ∧
        n ≤ U ∧ s.Ready v (a ++ b) := by
  have pick : ∃ v u, u ∈ (s.scene.cell v).stations ∧ (∃ n, u.label.role = .active n) ∧
      (∀ w t, t ∈ (s.scene.cell w).stations → t.label.role.clock ≠ 0 → w = v ∧ t = u) := by
    by_cases pos : ∃ v u, u ∈ (s.scene.cell v).stations ∧ u.label.role.clock ≠ 0
    · obtain ⟨v, u, hu, hc⟩ := pos
      refine ⟨v, u, hu, ?_, h.focus v u hu hc⟩
      cases e : u.label.role <;> simp_all [Role.clock]
    · push Not at pos
      unfold Stopped at hs
      push Not at hs
      obtain ⟨v, u, hu, n, hn⟩ := hs
      exact ⟨v, u, hu, ⟨n, hn⟩, fun w t ht hc => (hc (pos w t ht)).elim⟩
  obtain ⟨v, u, hu, ⟨n, hn⟩, hp⟩ := pick
  obtain ⟨a, b, hb⟩ := List.append_of_mem hu
  have hnd : u ∉ a ++ b := by
    have h' := (List.nodup_append.mp (h.distinct v)).1.of_map Station.pos
    rw [hb] at h'
    exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp h')).1
  refine ⟨v, a, b, u, n, hb, hn, by simpa [hn, Role.clock] using h.bound v u hu, ?_, ?_⟩
  · intro t ht
    by_contra h'
    have he : t ∈ (s.scene.cell v).stations := by rw [hb]; exact List.perm_middle.mem_iff.mpr (.tail _ ht)
    exact hnd ((hp v t he h').2 ▸ ht)
  · intro w hw t ht
    by_contra h'
    exact hw (hp w t ht h').1

theorem Valid.perm (h : s.Valid U) (v : V) (ls : List s.St) (hl : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).Valid U := by
  let s' := s.put v ⟨(s.scene.cell v).ports, ls⟩
  have mem (w : V) (u : s.St) : u ∈ (s'.scene.cell w).stations ↔ u ∈ (s.scene.cell w).stations := by
    change u ∈ (update s.scene.cell v ⟨(s.scene.cell v).ports, ls⟩ w).stations ↔ _
    by_cases hv : w = v
    · subst w; simpa using hl.mem_iff.symm
    · simp [hv]
  change s'.Valid U
  refine ⟨?_, ?_, fun w u hu => h.bound w u ((mem w u).mp hu), ?_⟩
  · intro w
    by_cases hv : w = v
    · subst w
      simpa [s', put, Scene.put, Cell.positions] using
        ((hl.map Station.pos).append_right ((s.scene.cell v).ports.map Prod.snd)).nodup_iff.mp
          (h.distinct v)
    · simpa [s', put, Scene.put, hv] using h.distinct w
  · intro w
    obtain ⟨u, hu, he⟩ := h.collector w
    exact ⟨u, (mem w u).mpr hu, he⟩
  · exact fun w u hu hc w' b hb hb' => h.focus w u ((mem w u).mp hu) hc w' b ((mem w' b).mp hb) hb'

private theorem Valid.place (hs : s.Valid U) (v : V) (c : s.Ct) (u : s.St) (n : ℕ)
    (hr : s.Ready v c.stations) (hc : ∃ a ∈ (c.insert u).stations, a.label.role = .collector)
    (hd : (c.insert u).positions.Nodup) (hu : u.label.role.clock ≤ U) :
    ({s.put v (c.insert u) with expired := n}).Valid U := by
  refine valid_of_one ?_ ?_ v u hu ?_
  · intro w
    change (update s.scene.cell v (c.insert u) w).positions.Nodup
    by_cases e : w = v
    · subst w; simpa using hd
    · rw [update_of_ne e]; exact hs.distinct w
  · intro w
    change ∃ a ∈ (update s.scene.cell v (c.insert u) w).stations, a.label.role = .collector
    by_cases e : w = v
    · subst w; rw [update_self]; exact hc
    · rw [update_of_ne e]; exact hs.collector w
  · intro w b hb hn
    change b ∈ (update s.scene.cell v (c.insert u) w).stations at hb
    by_cases e : w = v
    · subst w
      rw [update_self] at hb
      rcases List.mem_cons.mp hb with h|h
      · exact ⟨rfl, h⟩
      · exact (hn (hr.1 _ h)).elim
    · rw [update_of_ne e] at hb
      exact (hn (hr.2 w e _ hb)).elim

theorem Valid.freeze (hs : s.Valid U) (v : V) (c : s.Ct) (u : s.St)
    (hv : s.scene.cell v = c.insert u) (hr : s.Ready v c.stations) :
    (s.freeze v c u).Valid U := by
  unfold Stage.freeze
  apply hs.place v c _ _ hr
  · exact ⟨_, List.mem_cons_self, rfl⟩
  · simpa only [hv, Cell.positions_insert] using hs.distinct v
  · exact Nat.zero_le U

variable [Field F]

theorem Valid.merge (hs : s.Valid U) (v : V) (c : s.Ct) (a b : s.St) (n : ℕ)
    (hv : s.scene.cell v = (c.insert b).insert a) (ha : b.label.role = .active n)
    (hr : s.Ready v (a :: c.stations)) (q : ℤ × ℤ) :
    (s.put v (c.insert (mergeAt a b (a.label.join b.label) q))).Valid U := by
  let y := mergeAt a b (a.label.join b.label) q
  have ready : s.Ready v c.stations := ⟨fun t ht => hr.1 t (.tail _ ht), hr.2⟩
  apply hs.place v c y s.expired ready
  · by_cases h : a.label.role = .collector
    · exact ⟨y, List.mem_cons_self, by simp [y, mergeAt, Surface.merge, Tag.join, h]⟩
    obtain ⟨u, hu, hc⟩ := hs.collector v
    rw [hv] at hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (h hc).elim
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [ha] at hc
    · exact ⟨u, .tail _ hu, hc⟩
  · have h := hs.distinct v
    rw [hv, Cell.positions_insert, Cell.positions_insert] at h
    exact ((List.Sublist.refl _).cons b.pos |>.cons_cons a.pos).nodup h
  · have h := hs.bound v b (by rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    change (a.label.join b.label).role.clock ≤ U
    unfold Tag.join
    split_ifs with he
    · simp [he, Role.clock]
    · exact h

theorem Valid.advance (hs : s.Valid U) (v w : V) (j : E) (L R : s.Sock)
    (u : s.St) (a : Passage P u) (S : Lower F r) (i : a.Branch) (n : ℕ)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (ha : u.label.role = .active n) (hn : n < U) (ready : s.Ready v L.stations)
    (hl : i.2.1.val ∉ (L.plug j a.z).positions) (hr : a.root i.2.2.2 ∉ (R.plug j a.y).positions) :
    (s.advance a v w j L R S i).Valid U := by
  let s' := s.advance a v w j L R S i
  let l : s'.St := a.leaves (Tag.leave s.hidden.length) i
  let z : s'.St := a.arrives (u.label.take s.hidden.length) S i
  let f : Stack X t s'.hidden → Stack X t s.hidden := Prod.fst
  let c (i : V) := if i = v then L.plug j a.z else s.scene.cell i
  have old (k) : (c k).positions.Nodup ∧
      (∃ u ∈ (c k).stations, u.label.role = .collector) ∧ ∀ u ∈ (c k).stations, u.label.role.clock = 0 := by
    by_cases e : k = v
    · subst k
      unfold c; rw [ite_eq_left rfl]
      have h := hs.distinct v
      obtain ⟨p, hp, ht⟩ := hs.collector v
      rw [hv, Cell.positions_insert] at h
      rw [hv] at hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp [ha] at ht
      · exact ⟨(List.nodup_cons.mp h).2, ⟨p, hp, ht⟩, ready.1⟩
    · unfold c; rw [ite_eq_right e]
      exact ⟨hs.distinct k, hs.collector k, ready.2 k e⟩
  let add (k : V) : List s'.St := if k = v then [l] else if k = w then [z] else []
  have eqn (k : V) : s'.scene.cell k =
      ⟨(c k).ports, add k ++ (c k).stations.map (Station.pull · f id)⟩ := by
    by_cases e : k = v
    · subst k
      simp only [s', Stage.advance, Scene.crossed, update_of_ne ne, update_self, c, add, ↓reduceIte]
      rfl
    by_cases e' : k = w
    · subst k
      simp only [s', Stage.advance, Scene.crossed, update_self, c, add, ite_eq_right e, ↓reduceIte, hw]
      rfl
    simp only [s', Stage.advance, Scene.crossed, update_of_ne e', update_of_ne e, c, add,
      ite_eq_right e, ite_eq_right e']
    rfl
  change s'.Valid U
  refine valid_of_one ?_ ?_ w z ?_ ?_
  · intro k
    rw [eqn]
    have h := (old k).1
    simp only [Cell.positions, List.map_append, List.map_map, Function.comp_def, Station.pull,
      List.append_assoc]
    change ((add k).map Station.pos ++ (c k).positions).Nodup
    by_cases e : k = v
    · subst k
      rw [show add v = [l] by simp [add]]
      change (i.2.1.val :: (c v).positions).Nodup
      exact h.cons (by simpa [c] using hl)
    by_cases e' : k = w
    · subst k
      rw [show add w = [z] by simp [add, e]]
      change (a.root i.2.2.2 :: (c w).positions).Nodup
      exact h.cons (by simpa [c, e, hw] using hr)
    simpa [add, e, e'] using h
  · intro k
    obtain ⟨u, hu, hr⟩ := (old k).2.1
    rw [eqn]
    exact ⟨u.pull f id, List.mem_append_right _ (List.mem_map_of_mem hu), hr⟩
  · change u.label.role.clock + 1 ≤ U
    simpa [ha, Role.clock] using hn
  · intro k b hb hb'
    rw [eqn] at hb
    rcases List.mem_append.mp hb with hm|hm
    · unfold add at hm
      split_ifs at hm with hv' hw'
      · rw [List.mem_singleton.mp hm] at hb'
        exact (hb' rfl).elim
      · exact ⟨hw', List.mem_singleton.mp hm⟩
      · contradiction
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact (hb' ((old k).2.2 u hu)).elim

end Stage
end Unification.OmegaNetworks.Compression.Sphere.Surface
end

/-! # Finite choices for interpolation and fresh marks -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ}

def window (P g H N : ℕ) := P * N + N + g * (P * N + N + 2 * P * H) + 1

theorem pairs_card {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {j : ℤ}
    (hj : j ≤ (g * (P * N + N + 2 * P * H) : ℕ)) :
    (pairs P a b j).card ≤ window P g H N := by
  unfold pairs
  dsimp only
  split_ifs with he
  · simp
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  rw [card_range]
  have e := Nat.mul_le_mul_left P ha
  unfold window
  omega

theorem orders_card {D : F → ℕ} {seams S : Finset F} {collector : F} {L : ℕ}
    (hD : ∀ i, D i ≤ P * N + N) (hL : L ≤ P * N + N + 2 * P * H) (hS : S.card ≤ M) :
    Fintype.card (Σ i : S, Fin (orders seams collector D g L i.val)) ≤ M * window P g H N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : S, window P g H N := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_fin]
      have := hD i.val
      have := Nat.mul_le_mul_left g hL
      unfold orders window
      split_ifs <;> omega
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (window P g H N) hS

namespace Cell

variable (c : Cell F r t T E X)

def sites := c.positions.toFinset
def inserts := (c.stations.map Station.pos).toFinset
def seams := (c.ports.map Prod.snd).toFinset

@[simp] theorem sites_eq : c.sites = c.inserts ∪ c.seams := by simp [sites, inserts, seams, positions]
theorem inserts_sub : c.inserts ⊆ c.sites := by rw [sites_eq]; exact subset_union_left
theorem seams_sub : c.seams ⊆ c.sites := by rw [sites_eq]; exact subset_union_right
theorem mem_inserts {u} (h : u ∈ c.stations) : u.pos ∈ c.inserts :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)
theorem mem_seams {i} (h : i ∈ c.ports) : i.2 ∈ c.seams :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)
theorem disjoint (h : c.positions.Nodup) : Disjoint c.inserts c.seams := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp h).2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl

theorem order_bounds (d : E → ℕ) (h : c.bigA d + sumB c.stations ≤ N) :
    c.orderA d ≤ N ∧ c.orderB ≤ N := by
  unfold orderA orderB bigA at *
  omega

theorem sizes (h : c.positions.length ≤ M) : c.sites.card ≤ M :=
  (List.toFinset_card_le _).trans h

end Cell

variable [Field F]
theorem powered_iff (p l : ℕ) [ExpChar F p] (A : Finset F) (x : F) :
    x ^ (p ^ l) ∈ powered (p ^ l) A ↔ x ∈ A := by
  simp only [powered, mem_image, (power_injective p l).eq_iff, exists_eq_right]

/-- Positions for a fresh evaluation exclude the full cell, even
stationary positions that are regular for the particular sphere. -/
def fresh [Fintype F] (s : Finset F) := univ \ s

omit [Field F] in
theorem fresh_size [Fintype F] {s : Finset F} (hs : s.card ≤ M) (h : M * (2 * N + 1) < Fintype.card F) :
    M * (2 * N) < (fresh s).card := by
  rw [fresh, card_sdiff_of_subset (subset_univ s), card_univ]
  rw [mul_add, mul_one] at h
  omega

def breadth (P g H M N K : ℕ) := (M + 1) * window P g H N ^ 2 * (N + 1) * K ^ 2

end Unification.OmegaNetworks.Compression.Sphere.Surface
end

/-! # Isolating a seam in a fixed loopless layout -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t g : ℕ}

namespace Socket

theorem exists_of_mem {c : Cell F r t T E X} {j : E} {z : F} (h : (j, z) ∈ c.ports) :
    ∃ L : Socket F r t T E X, L.plug j z = c := by
  obtain ⟨a, b, e⟩ := List.append_of_mem h
  exact ⟨⟨a, b, c.stations⟩, by simp [plug, ← e]⟩

variable (L : Socket F r t T E X) (j : E) (z : F)

theorem mem : (j, z) ∈ (L.plug j z).ports := by simp [plug]

theorem unused (h : ((L.plug j z).ports.map Prod.fst).Nodup) : Unused j L.base.ports := by
  have e := (List.perm_middle.map Prod.fst).nodup_iff.mp h
  intro k hk h'
  exact (List.nodup_cons.mp e).1 (List.mem_map.mpr ⟨k, hk, h'⟩)

theorem bigA (d : E → ℕ) : (L.plug j z).bigA d = d j + L.base.bigA d := by
  simp only [plug, base, Cell.bigA, portWeight, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons]
  omega

theorem sites : (L.plug j z).sites = insert z L.base.sites := by
  ext k
  simp [plug, base, Cell.sites, Cell.positions]

theorem avoids (hd : (L.plug j z).positions.Nodup) : z ∉ L.base.sites := by
  have h : (L.plug j z).positions.Perm (z :: L.base.positions) := by
    simp only [Cell.positions, plug, base, List.map_append, List.map_cons, ← List.append_assoc]
    exact List.perm_middle
  exact fun h' => (List.nodup_cons.mp (h.nodup_iff.mp hd)).1 (List.mem_toFinset.mp h')

end Socket

theorem Stage.Layout.partner {s : Stage F r t T V E X} {src dst : E → V}
    (hl : s.Layout src dst g) {v : V} {i : E} {z : F} (h : (i, z) ∈ s.ports v) :
    ∃ (w : V) (y : F) (R : s.Sock), v ≠ w ∧ s.scene.cell w = R.plug i y ∧
      (∀ k, k ≠ v → k ≠ w → Unused i (s.ports k)) := by
  have h₁ := (hl.incident v i).mp (List.mem_map.mpr ⟨_, h, rfl⟩)
  let w := if src i = v then dst i else src i
  have e (k : V) : i ∈ (s.ports k).map Prod.fst ↔ k = v ∨ k = w := by
    rw [hl.incident]
    unfold w
    grind
  have ne : v ≠ w := by have := hl.loopless i; unfold w; grind
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.mp ((e w).mpr (.inr rfl))
  obtain ⟨R, hr⟩ := Socket.exists_of_mem hy
  refine ⟨w, y, R, ne, hr.symm, fun k hv hw a ha he => ?_⟩
  exact ((e k).mp (List.mem_map.mpr ⟨a, ha, he⟩)).elim hv hw

variable [Field F]

theorem Cell.fixed_erase (c : Cell F r t T E X) (p l : ℕ) [ExpChar F p] (z : F)
    (hz : z ∉ c.sites) (S B : Finset F) (hS : c.sites ⊆ S) (hB : c.inserts ⊆ B) :
    c.Fixed (p ^ l) ((powered (p ^ l) S).erase (z ^ (p ^ l))) B := by
  have h (y : F) (hy : y ∈ c.sites) : y ^ (p ^ l) ∈ (powered (p ^ l) S).erase (z ^ (p ^ l)) :=
    mem_erase.mpr ⟨(power_injective p l).ne (fun e => hz (e ▸ hy)), mem_image_of_mem _ (hS hy)⟩
  exact ⟨fun _ hx => h _ (c.seams_sub (c.mem_seams hx)), fun _ hx =>
    ⟨h _ (c.inserts_sub (c.mem_inserts hx)), hB (c.mem_inserts hx)⟩⟩

end Unification.OmegaNetworks.Compression.Sphere.Surface
end

/-! # Productive local changes under the trace on ordinary wires -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage

open Finset Function Motion
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P g H U M N : ℕ}
variable {s q : Stage F r t T V E X}

def Gain (s : Stage F r t T V E X) (P g H U : ℕ) (q : Stage F r t T V E X) : Prop :=
  s.Reach P g H U q ∧ q.Valid U ∧ q.potential U < s.potential U

theorem Terms.transfer {f : X → F} {k : ℕ} (h : Terms P (q.Gain P g H U) k f)
    (he : Step P g H U s q) (hle : q.potential U = s.potential U) :
    Terms P (s.Gain P g H U) k f := by
  obtain ⟨I, fi, w, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, w, y, hc, fun i => ⟨(hy i).1.head he, (hy i).2.1, (hy i).2.2.trans_eq hle⟩, hf⟩

theorem freeze_value (v : V) (c : s.Ct) (u : s.St)
    (he : s.scene.cell v = c.insert u) : s.value P = (s.freeze v c u).value P := by
  have e (x : Stack X t s.hidden) : s.scene.value P x = (s.freeze v c u).scene.value P x := by
    unfold Scene.value eval
    apply sum_congr rfl
    intro y _
    refine prod_congr rfl fun k _ => ?_
    by_cases h : k = v
    · subst k
      simp only [freeze, put, Scene.put, update_self, he]
      rfl
    · simp only [freeze, put, Scene.put, update_of_ne h]
  unfold value
  rw [funext e]
  rfl

theorem freeze_terms (hv : s.Valid U) (v : V) (c : s.Ct) (u : s.St)
    (he : s.scene.cell v = c.insert u) (ha : u.label.role = .active U)
    (hr : s.Ready v c.stations) : Terms P (s.Gain P g H U) 1 (s.value P) := by
  rw [freeze_value v c u he]
  exact Terms.one ⟨.single (.expire _ _ _ _ he ha hr), hv.freeze v c u he hr,
    s.potential_expire v c u he ha⟩

def reord (s : Stage F r t T V E X) (v : V) (a b c : List s.St) :=
  s.put v ⟨(s.scene.cell v).ports, b ++ a ++ c⟩

theorem rotate_terms (v : V) (f : Test F r t) (hf : Signed f) (a b c : List s.St)
    (hs : (s.scene.cell v).stations = a ++ b ++ c) {k : ℕ}
    (ht : Terms P ((s.reord v a b c).Gain P g H U) k ((s.reord v a b c).observe P v f)) :
    Terms P (s.Gain P g H U) k (s.observe P v f) := by
  have e : s.observe P v f = fun x => (-1 : F) ^ (sumA a * sumA b + sumB a * sumB b) *
      (s.reord v a b c).observe P v f x := by
    funext x
    unfold observe
    rw [funext (s.scene.rotate v f hf a b c hs), trace_mul]
    rfl
  rw [e]
  have perm : (s.scene.cell v).stations.Perm (b ++ a ++ c) := by
    rw [hs]
    exact List.perm_append_comm.append_right c
  exact (ht.transfer (.perm _ _ _ perm) (s.potential_perm v _ perm)).scale _

theorem merge_terms (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hvalid : s.Valid U)
    (v : V) (c : s.Ct) (a b : s.St) (n : ℕ) (hv : s.scene.cell v = (c.insert b).insert a)
    (ha : b.label.role = .active n) (hr : s.Ready v (a :: c.stations))
    (A B : Finset F) (ha' : a.pos ^ P ∈ A) (hb' : a.pos ∈ B) (hm : b.pos ^ P ∉ A) (hm' : b.pos ∉ B)
    (hc : c.Fixed P (A.erase (a.pos ^ P)) (B.erase a.pos)) (j : ℤ)
    (hj : j ≤ if a.label.role = .collector then (g * (energyOf P b + 2 * P * H) : ℕ) else 0) :
    Terms P (s.Gain P g H U) (merges P a b ((s.scene.cell v).orderA s.scene.level)
      (s.scene.cell v).orderB j).card (s.observe P v (coefficient P A B a.pos j)) := by
  subst P
  let I := merges (p ^ l) a b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j
  let z (q : I) := mergeAt a b (a.label.join b.label) q.val
  refine ⟨I, inferInstance, fun _ => 1, fun q => s.put v (c.insert (z q)), by simp [I], ?_, ?_⟩
  · intro q
    exact ⟨.single (.merge _ _ _ _ _ n hv ha hr j _ q.property hj),
      hvalid.merge v c a b n hv ha hr q.val, s.potential_merge _ _ _ _ _ hv ha rfl⟩
  · intro x
    unfold observe
    have h := s.scene.merge p l v c a b hv (a.label.join b.label) A B ha' hb' hm hm' hc j
    rw [funext h, trace_sum]
    simp only [one_mul]
    rfl

theorem cross_terms (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hvalid : s.Valid U)
    (v w : V) (j : E) (L R : s.Sock) (u : s.St) (a : Passage P u) (n : ℕ)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (he : s.scene.level j = a.e) (hH : a.H = H) (ha : u.label.role = .active n)
    (hn : n < U) (hr : s.Ready v L.stations)
    (fits : a.Fits L.base R.base s.scene.level) (hl : Unused j L.base.ports) (hr' : Unused j R.base.ports)
    (other : ∀ z, z ≠ v → z ≠ w → Unused j (s.scene.cell z).ports)
    (freshL : ∀ i : a.U, i.val ∉ (L.plug j a.z).positions)
    (freshR : ∀ i : a.V, a.root i ∉ (R.plug j a.y).positions) :
    Terms P (s.Gain P g H U) (Fintype.card a.Branch) (s.observe P v a.coeff) := by
  let S := lowering F r
  let f := a.signed s.scene.level L R p l hP
  have hf := s.scene.cross a v w j L R (Tag.leave s.hidden.length)
    (u.label.take s.hidden.length) p l hP fits ne he hv hw hl hr' other
  refine ⟨a.Branch, inferInstance, f, s.advance a v w j L R S, le_rfl, fun i => ?_, fun x => ?_⟩
  · exact ⟨.single (.cross _ _ _ _ _ _ _ _ _ _ n hv hw ne he hH ha hn hr rfl),
      hvalid.advance v w j L R u a S i n hv hw ne ha hn hr (freshL _) (freshR _),
      s.potential_advance _ _ _ _ _ _ _ _ _ hv hw ne ha hn⟩
  · unfold observe
    rw [funext hf, trace_sum]
    exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end

/-!
# Connectivity of the ordinary information carried by moving stations

Selectors are indexed by their cell, and the fresh wire created by a
crossing is indexed by the current stack length. Carrying information
to the neighboring cell extends each footprint along a seam.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface
open Relation
open scoped Classical
variable {V E : Type}

abbrev TraceSet (V : Type) := V → Finset (V ⊕ ℕ)

def available (n : ℕ) : V ⊕ ℕ → Prop
  | .inl _ => True
  | .inr j => j < n

def path (src dst : E → V) (u : TraceSet V) (j : V ⊕ ℕ) :=
  EqvGen (fun a b => j ∈ u a ∧ j ∈ u b ∧ ∃ e, src e = a ∧ dst e = b)

structure Tracks (src dst : E → V) (u : TraceSet V) (n : ℕ) : Prop where
  present : ∀ j, (∃ v, j ∈ u v) ↔ available n j
  connected : ∀ j v w, j ∈ u v → j ∈ u w → path src dst u j v w

def carry (u : TraceSet V) (n : ℕ) (s : Finset (V ⊕ ℕ)) (v w : V) : TraceSet V :=
  fun z => if z = v ∨ z = w then insert (.inr n) (u z ∪ s) else u z

variable {src dst : E → V} {u : TraceSet V} {n : ℕ} {s : Finset (V ⊕ ℕ)} {v w : V}

theorem carry_mono (z : V) : u z ⊆ carry u n s v w z := by
  unfold carry
  split_ifs
  · exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  · exact Finset.Subset.refl _

theorem tracks_init : Tracks src dst (fun v => {Sum.inl v}) 0 := by
  constructor
  · rintro (v|j)
    · exact ⟨fun _ => trivial, fun _ => ⟨v, by simp⟩⟩
    · simp [available]
  · intro j v w hv hw
    have : v = w := Sum.inl_injective ((Finset.mem_singleton.mp hv).symm.trans
      (Finset.mem_singleton.mp hw))
    subst w
    exact .refl _

theorem Tracks.carry (h : Tracks src dst u n) (hs : s ⊆ u v) (e : E)
    (adj : (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v)) :
    Tracks src dst (carry u n s v w) (n + 1) := by
  let u' := Surface.carry u n s v w
  have entered (j : V ⊕ ℕ) (z : V) (hz : j ∈ u' z) :
      j ∈ u z ∨ (z = v ∨ z = w) ∧ (j = .inr n ∨ j ∈ s) := by
    unfold u' Surface.carry at hz
    split_ifs at hz with ht
    · simp only [Finset.mem_insert, Finset.mem_union] at hz
      tauto
    · exact Or.inl hz
  have both (j : V ⊕ ℕ) (hj : j = .inr n ∨ j ∈ s) : j ∈ u' v ∧ j ∈ u' w := by
    simp only [u', Surface.carry, true_or, or_true, ↓reduceIte, Finset.mem_insert, Finset.mem_union]
    tauto
  have along (j : V ⊕ ℕ) (hj : j = .inr n ∨ j ∈ s) (z : V) (hz : z = v ∨ z = w) :
      path src dst u' j z v := by
    rcases hz with rfl|rfl
    · exact .refl _
    · obtain ⟨hv, hw⟩ := both j hj
      rcases adj with f|f
      · exact .symm _ _ (.rel _ _ ⟨hv, hw, e, f⟩)
      · exact .rel _ _ ⟨hw, hv, e, f⟩
  have earlier (j : V ⊕ ℕ) (x y : V) (hx : j ∈ u x) (hy : j ∈ u y) :
      path src dst u' j x y :=
    EqvGen.mono (fun a b h => ⟨carry_mono _ h.1, carry_mono _ h.2.1, h.2.2⟩) _ _
      (h.connected j x y hx hy)
  have fresh (z : V) : Sum.inr n ∉ u z := fun hj =>
    Nat.lt_irrefl n ((h.present _).mp ⟨z, hj⟩)
  constructor
  · intro j
    have hc : available (n + 1) j ↔ available n j ∨ j = .inr n := by
      cases j <;> simp [available]; omega
    rw [hc, ← h.present]
    constructor
    · rintro ⟨z, hz⟩
      rcases entered j z hz with hh|⟨_, hh|hh⟩
      · exact .inl ⟨z, hh⟩
      · exact .inr hh
      · exact .inl ⟨v, hs hh⟩
    · rintro (⟨z, hz⟩|hj)
      · exact ⟨z, carry_mono z hz⟩
      · exact ⟨v, (both _ (.inl hj)).1⟩
  · intro j x y hx hy
    by_cases hj : j = .inr n ∨ j ∈ s
    · have toSource (z : V) (hz : j ∈ u' z) : path src dst u' j z v := by
        rcases entered j z hz with hh|⟨hh, _⟩
        · rcases hj with rfl|hj
          · exact (fresh z hh).elim
          · exact earlier _ _ _ hh (hs hj)
        · exact along _ hj _ hh
      exact .trans _ _ _ (toSource x hx) (.symm _ _ (toSource y hy))
    · exact earlier _ _ _ ((entered _ _ hx).resolve_right (fun h => hj h.2))
        ((entered _ _ hy).resolve_right (fun h => hj h.2))

end Unification.OmegaNetworks.Compression.Sphere.Surface
end

/-! # Cells of a network and their nonempty oriented seams -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

structure Grid (V E C : Type) where
  src : E → V
  dst : E → V
  cell : V → C
  stationRank : V → ℕ := fun _ => 0
  cellRank : C → ℕ := fun _ => 0
  packetRank : E → ℕ := fun _ => 0

namespace Grid
open Finset
open scoped Classical

variable {V E C : Type} (g : Grid V E C)

abbrev Seam := {p : C × C // p.1 ≠ p.2 ∧ ∃ e, g.cell (g.src e) = p.1 ∧ g.cell (g.dst e) = p.2}

def seamRank (v : g.Seam) := Nat.pair (g.cellRank v.val.1) (g.cellRank v.val.2)

def stations [Fintype V] (c : C) := univ.filter fun v => g.cell v = c

def ports [Fintype C] (c : C) := univ.filter fun s : g.Seam => s.val.1 = c ∨ s.val.2 = c

def uses [Fintype E] (v : V) := univ.filter fun e => g.src e = v ∨ g.dst e = v

def carries [Fintype E] (s : g.Seam) :=
  univ.filter fun e => g.cell (g.src e) = s.val.1 ∧ g.cell (g.dst e) = s.val.2

end Grid
end Unification.OmegaNetworks.Compression.Sphere
end

/-! # Counting port incidences in a grid of stations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Grid
open Finset
open scoped Classical

variable {V E C : Type} [Fintype C] (g : Grid V E C)

/-- Each crossing wire along a port charges its unique endpoint in this cell. -/
theorem carries_le_uses [Fintype V] [Fintype E] (c : C) :
    ∑ s ∈ g.ports c, (g.carries s).card ≤ ∑ v ∈ g.stations c, (g.uses v).card := by
  rw [← card_sigma, ← card_sigma]
  let charge (p : Σ _ : g.Seam, E) : Σ _ : V, E :=
    ⟨if p.1.val.1 = c then g.src p.2 else g.dst p.2, p.2⟩
  apply card_le_card_of_injOn charge
  · rintro ⟨s, e⟩ he
    obtain ⟨hs, ha, hb⟩ : (s.val.1 = c ∨ s.val.2 = c) ∧
        g.cell (g.src e) = s.val.1 ∧ g.cell (g.dst e) = s.val.2 := by
      simpa only [mem_coe, mem_sigma, ports, carries, mem_filter_univ] using he
    by_cases hd : s.val.1 = c
    · simp [charge, hd, stations, uses, ha]
    · simp [charge, hd, stations, uses, hb, hs.resolve_left hd]
  · rintro ⟨s, e⟩ he ⟨t, a⟩ ha eq
    have ee : e = a := congrArg (fun p => p.2) eq
    subst a
    have hs := (mem_filter.mp (mem_sigma.mp he).2).2
    have ht := (mem_filter.mp (mem_sigma.mp ha).2).2
    have st : s = t := Subtype.ext (Prod.ext (hs.1.symm.trans ht.1) (hs.2.symm.trans ht.2))
    cases st
    rfl

/-- Each neighboring cell contributes at most two oriented ports. -/
theorem ports_bound (N : C → Finset C) (sym : ∀ c d, d ∈ N c → c ∈ N d)
    (adj : ∀ e, g.cell (g.src e) ≠ g.cell (g.dst e) → g.cell (g.dst e) ∈ N (g.cell (g.src e)))
    (c : C) : (g.ports c).card ≤ 2 * (N c).card := by
  calc
    _ ≤ (({c} ×ˢ N c) ∪ (N c ×ˢ {c})).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro s hs
      obtain ⟨hne, e, ha, hb⟩ := s.property
      have hn : s.val.2 ∈ N s.val.1 := by rw [← ha, ← hb] at hne ⊢; exact adj e hne
      rcases (mem_filter.mp hs).2 with rfl | rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hn⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨sym _ _ hn, mem_singleton_self _⟩)
    _ ≤ _ := by simpa [Nat.two_mul] using card_union_le ({c} ×ˢ N c) (N c ×ˢ {c})

end Unification.OmegaNetworks.Compression.Sphere.Grid
end

/-! # Numbering a finite set by a local key -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Grid

open Finset
open scoped Classical
variable {A B : Type}

/-- Use increasing key order where the keys distinguish the elements.
Unordered inputs still allow the same contraction proofs. -/
def number (f : A → ℕ) (s : Finset A) : Fin s.card ≃ ↥s :=
  if h : Function.Injective (fun v : s => f v.val) then
    letI := LinearOrder.lift' (fun v : s => f v.val) h
    (Fintype.orderIsoFinOfCardEq s (by simp)).toEquiv
  else Fintype.equivOfCardEq (by simp)

theorem number_lt {f : A → ℕ} {s : Finset A} (hf : Set.InjOn f s) (i j : Fin s.card) :
    f (number f s i).val < f (number f s j).val ↔ i < j := by
  have h : Function.Injective (fun v : s => f v.val) :=
    fun i j e => Subtype.ext (hf i.property j.property e)
  unfold number
  rw [dite_eq_left h]
  let _ := LinearOrder.lift' (fun v : s => f v.val) h
  exact (Fintype.orderIsoFinOfCardEq s (by simp)).lt_iff_lt

/-- Absolute element names disappear after numbering. The ordered
list of keys depends only on the unordered set of keys. -/
theorem number_keys {f : A → ℕ} {s : Finset A} (hf : Set.InjOn f s) :
    List.ofFn (fun i => f (number f s i).val) = (s.image f).sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · rw [List.pairwise_ofFn]
    intro i j h
    exact ((number_lt hf i j).mpr h).le
  · exact pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup ?_ (sort_nodup _ _)).mpr
    · intro k
      simp only [List.mem_ofFn, mem_sort, mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (number f s i).property, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨(number f s).symm ⟨x, hx⟩, by simp⟩
    exact List.nodup_ofFn.mpr fun i j h => (number f s).injective
      (Subtype.ext (hf (number f s i).property (number f s j).property h))

end Unification.OmegaNetworks.Compression.Sphere.Grid
end

section
/-! # Transporting stationwise properties through a scene update -/

namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage

open Function
open scoped Classical
variable {F T V E X : Type} [Field F] {r t P : ℕ} {s : Stage F r t T V E X}

omit [Field F] in
theorem all_put {v : V} {c : s.Ct} {Q : V → s.St → Prop}
    (old : ∀ z, ∀ x ∈ (s.scene.cell z).stations, Q z x)
    (new : ∀ x ∈ c.stations, Q v x) :
    ∀ z, ∀ x ∈ ((s.put v c).scene.cell z).stations, Q z x := by
  intro z
  change ∀ x ∈ (update s.scene.cell v c z).stations, Q z x
  by_cases h : z = v
  · subst z; rw [update_self]; exact new
  · rw [update_of_ne h]; exact old z

theorem all_advance {u : s.St} {a : Passage P u} {v w : V} {j : E} {L R : s.Sock}
    {S : Lower F r} {i : a.Branch}
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    {Q : V → Station F r t (Tag V T) (Stack X t s.hidden × Level t u.b) → Prop}
    (old : ∀ z, ∀ x ∈ (s.scene.cell z).stations, Q z (x.pull Prod.fst id))
    (leave : Q v (a.leaves (Tag.leave s.hidden.length) i))
    (take : Q w (a.arrives (u.label.take s.hidden.length) S i)) :
    ∀ z, ∀ x ∈ ((s.advance a v w j L R S i).scene.cell z).stations, Q z x := by
  intro z
  change ∀ x ∈ (update (update (fun z => (s.scene.cell z).pull Prod.fst id) v
    (a.left L j (Tag.leave s.hidden.length) i)) w
    (a.right R j (u.label.take s.hidden.length) S i) z).stations, Q z x
  by_cases h : z = w
  · subst z
    rw [update_self]
    simp only [Passage.right, Cell.insert, Cell.pull, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨take, fun x hx => old w x (by rwa [hw])⟩
  rw [update_of_ne h]
  by_cases h' : z = v
  · subst z
    rw [update_self]
    simp only [Passage.left, Cell.insert, Cell.pull, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨leave, fun x hx => old v x (by rw [hv]; exact List.mem_cons_of_mem _ hx)⟩
  simp only [update_of_ne h', Cell.pull, List.forall_mem_map]
  exact old z

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end

/-! # Information that a station may read -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ}

def base : (ns : List ℕ) → Stack X t ns → X
  | [], x => x
  | _ :: ns, x => base ns x.1

/-- Agreement on one ordinary key. Natural-number keys are introduced
sequentially and their values are homogeneous states. -/
def Observe (keys : V → X → X → Prop) :
    (ns : List ℕ) → V ⊕ ℕ → Stack X t ns → Stack X t ns → Prop
  | [], .inl i, x, y => keys i x y
  | [], .inr _, _, _ => True
  | _ :: ns, j, x, y => Observe keys ns j x.1 y.1 ∧ (j = .inr ns.length → x.2 = y.2)

structure Reads (keys : V → X → X → Prop) (ext : T → X → X → Prop)
    (l : List ℕ) (seen : Finset (V ⊕ ℕ)) (a : Station F r t (Tag V T) (Stack X t l)) : Prop where
  named : a.label.name ≠ none → a.label.role = .collector
  within : a.label.reads ⊆ seen
  respects : ∀ x y, (∀ j ∈ a.label.reads, Observe keys l j x y) →
    (∀ i, a.label.name = some i → ext i (base l x) (base l y)) → a.table x = a.table y

def Controls (s : Stage F r t T V E X) (keys : V → X → X → Prop) (ext : T → X → X → Prop) : Prop :=
  ∀ v, ∀ a ∈ (s.scene.cell v).stations, Reads keys ext s.hidden (s.footprint v) a

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end

/-!
# Propagation of ordinary information

Merging takes the union of the reads. A crossing transfers those reads
and creates one independent key for the mover's former private state.
The near-side residue needs only that new key.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] {r t P g H U : ℕ}
  {s s' : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}
  {l : List ℕ} {u v : Station F r t (Tag V T) (Stack X t l)} {seen : Finset (V ⊕ ℕ)}

omit [Field F] in
theorem Reads.unnamed (h : Reads keys ext l seen u) (h' : u.label.role ≠ .collector) :
    u.label.name = none := by
  by_contra hn
  exact h' (h.named hn)

omit [Field F] in
theorem Reads.join_name (h : Reads keys ext l seen u) (k : Reads keys ext l seen v)
    (hv : v.label.role ≠ .collector) : (u.label.join v.label).name = u.label.name := by
  unfold Tag.join
  split_ifs with hu
  · rfl
  · exact (k.unnamed hv).trans (h.unnamed hu).symm

theorem Reads.merge (h : Reads keys ext l seen u) (k : Reads keys ext l seen v)
    (hv : v.label.role ≠ .collector) (q : ℤ × ℤ) :
    Reads keys ext l seen (mergeAt u v (u.label.join v.label) q) := by
  have join := h.join_name k hv
  have union : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.label.join v.label).name ≠ none → (u.label.join v.label).role = .collector
    rw [join]
    intro hn
    simp [Tag.join, h.named hn]
  · change (u.label.join v.label).reads ⊆ seen
    rw [union]
    exact union_subset h.within k.within
  · intro x y hr he
    change ∀ j ∈ (u.label.join v.label).reads, _ at hr
    rw [union] at hr
    change ∀ i, (u.label.join v.label).name = some i → _ at he
    rw [join] at he
    have h₁ := h.respects x y (fun j hj => hr j (mem_union_left _ hj)) he
    have h₂ := k.respects x y (fun j hj => hr j (mem_union_right _ hj))
      (by simp [k.unnamed hv])
    unfold mergeAt Surface.merge
    simp only [jointWeight, h₁, h₂]

theorem Step.controls (h : Step P g H U s s') (hc : s.Controls keys ext) :
    s'.Controls keys ext := by
  cases h with
  | perm v ls hv => exact all_put hc (fun a ha => hc v a (hv.mem_iff.mpr ha))
  | expire v c u hv ha ready =>
    refine all_put (Q := fun z => Reads keys ext s.hidden (s.footprint z)) (c := c.insert {u with label := {u.label with role := .collector}}) hc ?_
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h ⊢
    exact ⟨⟨fun _ => rfl, h.1.within, h.1.respects⟩, h.2⟩
  | merge v c a b n hv ha ready j q hq bound =>
    refine all_put (Q := fun z => Reads keys ext s.hidden (s.footprint z)) hc ?_
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h ⊢
    exact ⟨h.1.merge h.2.1 (by simp [ha]) q, h.2.2⟩
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    let f := carry s.footprint s.hidden.length u.label.reads v w
    have hu := hc v u (by simp [hv, Cell.insert])
    have hn' := hu.unnamed (by simp [ha])
    refine all_advance hv hw (Q := fun z => Reads keys ext (u.b :: s.hidden) (f z)) ?_ ?_ ?_
    · intro z b hb
      have h := hc z b hb
      refine ⟨h.named, h.within.trans (carry_mono z), ?_⟩
      intro x y hr he
      exact h.respects x.1 y.1 (fun j hj => (hr j hj).1) he
    · refine ⟨fun h => (h rfl).elim, ?_, ?_⟩
      · change {Sum.inr s.hidden.length} ⊆ f v
        simp [f, carry]
      · intro x y hr _
        have e := (hr (.inr s.hidden.length) (mem_singleton_self _)).2 rfl
        unfold Passage.leaves residue
        simp only [e]
    · refine ⟨fun h => (h hn').elim, ?_, ?_⟩
      · change insert (.inr s.hidden.length) u.label.reads ⊆ f w
        simp [f, carry]
      · intro x y hr he
        have e := (hr (.inr s.hidden.length) (mem_insert_self _ _)).2 rfl
        have e' := hu.respects x.1 y.1 (fun j hj => (hr j (mem_insert_of_mem hj)).1) he
        unfold Passage.arrives transfer
        simp only [e, e']

theorem Step.tracks {src dst : E → V} (h : Step P g H U s s')
    (hs : s.Layout src dst g) (hc : s.Controls keys ext)
    (hp : Tracks src dst s.footprint s.hidden.length) :
    Tracks src dst s'.footprint s'.hidden.length := by
  cases h with
  | perm => exact hp
  | expire => exact hp
  | merge => exact hp
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    have hu := hc v u (by simp [hv, Cell.insert])
    apply hp.carry hu.within j
    have hl := (hs.incident v j).mp (by simp [ports, hv, Cell.insert, Socket.plug])
    have hr := (hs.incident w j).mp (by simp [ports, hw, Socket.plug])
    grind

theorem Reach.controls (h : s.Reach P g H U s') (hc : s.Controls keys ext) :
    s'.Controls keys ext := by
  induction h with
  | refl => exact hc
  | tail _ step ih => exact step.controls ih

theorem Reach.tracks {src dst : E → V} (h : s.Reach P g H U s') (hs : s.Layout src dst g)
    (hc : s.Controls keys ext) (hp : Tracks src dst s.footprint s.hidden.length) :
    Tracks src dst s'.footprint s'.hidden.length := by
  suffices s'.Layout src dst g ∧ Tracks src dst s'.footprint s'.hidden.length from this.2
  induction h with
  | refl => exact ⟨hs, hp⟩
  | tail h step ih => exact ⟨step.layout ih.1, step.tracks ih.1 (Reach.controls h hc) ih.2⟩

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end

/-!
# Bounding the number of ordinary keys at a cell

A fresh private state becomes local to the departure cell. The only
non-collector allowed to carry keys from elsewhere is the current
mover. Its number of nonlocal keys grows linearly in its crossing
count, independently of the number of untouched auxiliary marks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U L : ℕ}
  {s s' : Stage F r t T V E X}

def visits (s : Stage F r t T V E X) (v : V) := ∑ e ∈ s.edges v, s.hits e

def loadLimit (U L : ℕ) := (U + 1) * (L + 2) + 1

private def Watch (L : ℕ) (home : Finset (V ⊕ ℕ)) (tag : Tag V T) :=
  tag.role ≠ .collector → (tag.reads \ home).card ≤ tag.role.clock * (L + 2)

def Load (s : Stage F r t T V E X) (U L : ℕ) : Prop :=
  ∃ home : TraceSet V,
    (∀ v, (home v).card ≤ s.visits v + 1) ∧
    (∀ v, (s.footprint v).card ≤ s.visits v * loadLimit U L + 1) ∧
    ∀ v, ∀ a ∈ (s.scene.cell v).stations, Watch L (home v) a.label

variable {home home' : Finset (V ⊕ ℕ)} {a b : Tag V T}

private theorem Watch.mono (h : Watch L home a) (hh : home ⊆ home') : Watch L home' a :=
  fun hn => (card_le_card (sdiff_subset_sdiff (Subset.refl _) hh)).trans (h hn)

private theorem Watch.merge (ha : Watch L home a) (hb : Watch L home b)
    (h : a.role.clock = 0) : Watch L home (a.join b) := by
  by_cases hn : a.role = .collector
  · simp [Watch, Tag.join, hn]
  have he : a.reads \ home = ∅ := card_eq_zero.mp (by simpa [h] using ha hn)
  have hs : (a.reads ∪ b.reads) \ home = b.reads \ home := by
    ext x
    have h := sdiff_eq_empty_iff_subset.mp he
    simp only [mem_sdiff, mem_union]
    grind
  simpa only [Watch, Tag.join, hn, ↓reduceIte, hs] using hb

private theorem Watch.size (h : Watch L home a) (hn : a.role ≠ .collector)
    (hh : home.card ≤ L + 1) : a.reads.card + 1 ≤ (a.role.clock + 1) * (L + 2) := by
  have he : a.reads ⊆ (a.reads \ home) ∪ home := by intro x hx; simp [hx]
  have := (card_le_card he).trans (card_union_le _ _)
  have := h hn
  rw [add_mul, one_mul]
  omega

theorem init_load {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (hc : s.Controls keys ext) (hi : ∀ v, s.footprint v = {Sum.inl v}) : s.Load U L := by
  refine ⟨s.footprint, fun v => ?_, fun v => ?_, fun v a ha _ => ?_⟩
  · simp [hi]
  · simp [hi]
  · simp [sdiff_eq_empty_iff_subset.mpr (hc v a ha).within]

variable [Field F]

theorem Step.load (h : Step P g H U s s') (hc : s.Load U L)
    (hvis : ∀ v, s.visits v ≤ L) : s'.Load U L := by
  obtain ⟨pool, hp, hseen, hw⟩ := hc
  have visits' (v) : s'.visits v = ∑ e ∈ s.edges v, s'.hits e := by rw [visits, h.edges_eq]
  cases h with
  | perm v ls hs =>
    refine ⟨pool, fun z => ?_, fun z => ?_, all_put hw (fun a ha => hw v a (hs.mem_iff.mpr ha))⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
  | expire v c u hv =>
    refine ⟨pool, fun z => ?_, fun z => ?_, ?_⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
    · refine all_put (Q := fun z a => Watch L (pool z) a.label)
        (c := c.insert {u with label := {u.label with role := .collector}}) hw ?_
      have h := hw v
      rw [hv] at h
      simp only [Cell.insert, List.forall_mem_cons] at h ⊢
      exact ⟨fun hn => (hn rfl).elim, h.2⟩
  | merge v c a b n hv ha ready j q hq bound =>
    refine ⟨pool, fun z => ?_, fun z => ?_, ?_⟩
    · rw [visits']; exact hp z
    · rw [visits']; exact hseen z
    · refine all_put (Q := fun z a => Watch L (pool z) a.label) hw ?_
      have h := hw v
      rw [hv] at h
      simp only [Cell.insert, List.forall_mem_cons] at h ⊢
      exact ⟨h.1.merge h.2.1 (ready.1 a (by simp)), h.2.2⟩
  | cross v w j A B u a S i n hv hw' ne he hh ha hn ready =>
    let s₁ := s.advance a v w j A B S i
    let next := update pool v (insert (.inr s.hidden.length) (pool v))
    have inc (z : V) : s₁.visits z = s.visits z + if j ∈ s.edges z then 1 else 0 := by
      rw [visits']
      have e (k) : s₁.hits k = s.hits k + if k = j then 1 else 0 := by
        by_cases h : k = j <;> simp [s₁, advance, h]
      change (∑ k ∈ s.edges z, s₁.hits k) = _
      simp only [e, sum_add_distrib, sum_ite_eq', visits]
    have near (z : V) (hz : z = v ∨ z = w) : s₁.visits z = s.visits z + 1 := by
      rw [inc, ite_eq_left]
      rcases hz with rfl|rfl
      · simp [edges, hv, Socket.plug, Cell.insert]
      · simp [edges, hw', Socket.plug]
    have mono (z : V) : s.visits z ≤ s₁.visits z := by rw [inc]; omega
    have hu := (hw v u (by simp [hv, Cell.insert])).size (by simp [ha])
      ((hp v).trans (Nat.add_le_add_right (hvis v) 1))
    have hu' : u.label.reads.card + 1 ≤ loadLimit U L := by
      rw [ha, Role.clock] at hu
      unfold loadLimit
      exact hu.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hn.le)).trans (Nat.le_succ _))
    change s₁.Load U L
    refine ⟨next, ?_, ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z; dsimp only [next]; rw [update_self, near v (.inl rfl)]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right (hp v) 1)
      · dsimp only [next]; rw [update_of_ne hz]
        exact (hp z).trans (Nat.add_le_add_right (mono z) 1)
    · intro z
      change (carry _ _ _ v w z).card ≤ _
      unfold carry
      split_ifs with hz
      · rw [near z hz, add_mul, one_mul]
        have h₀ := card_insert_le (Sum.inr s.hidden.length) (s.footprint z ∪ u.label.reads)
        have h₁ := card_union_le (s.footprint z) u.label.reads
        have h₂ := hseen z
        omega
      · exact (hseen z).trans (by gcongr; exact mono z)
    · refine all_advance hv hw' (Q := fun z x => Watch L (next z) x.label) ?_ ?_ ?_
      · intro z x hx
        refine (hw z x hx).mono ?_
        by_cases h : z = v <;> simp [next, h]
      · change Watch L (next v) (Tag.leave _)
        have he : {Sum.inr s.hidden.length} ⊆ next v := by simp [next]
        simp [Watch, Tag.leave, sdiff_eq_empty_iff_subset.mpr he]
      · intro _
        change ((insert (Sum.inr s.hidden.length) u.label.reads) \ next w).card ≤ _
        exact ((card_le_card sdiff_subset).trans (card_insert_le _ _)).trans hu

theorem Reach.footprint_bound (h : s.Reach P g H U s') (hc : s.Load U L)
    (hvis : ∀ a, s.Reach P g H U a → ∀ v, a.visits v ≤ L) (v : V) :
    (s'.footprint v).card ≤ L * loadLimit U L + 1 := by
  have hs : s'.Load U L := by
    induction h with
    | refl => exact hc
    | tail h step ih => exact step.load ih (hvis _ h)
  exact (hs.choose_spec.2.1 v).trans (by gcongr; exact hvis _ h _)

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end

/-!
# Station names stay in their original cells

Only collectors carry names. Moving a station can therefore neither
displace a name nor duplicate one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Stage

open Function
open scoped Classical

variable {F T V E X Y : Type} {r t P g H U : ℕ}

private def labels (c : Cell F r t (Tag V T) E X) :=
  c.stations.filterMap (fun a => a.label.name)

private theorem labels_insert (c : Cell F r t (Tag V T) E X) (a : Station F r t (Tag V T) X) :
    labels (c.insert a) = a.label.name.toList ++ labels c := by
  unfold labels Cell.insert
  simp only [List.filterMap_cons]
  cases a.label.name <;> rfl

private theorem labels_pull (c : Cell F r t (Tag V T) E X) (π : Y → X) :
    labels (c.pull π id) = labels c := by
  simp only [labels, Cell.pull, List.filterMap_map]
  rfl

def names (s : Stage F r t T V E X) (v : V) := labels (s.scene.cell v)

theorem mem_names (s : Stage F r t T V E X) (v : V) (i : T) :
    i ∈ s.names v ↔ ∃ a ∈ (s.scene.cell v).stations, a.label.name = some i :=
  List.mem_filterMap

variable {s s' : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}

private theorem names_put {v : V} {c : s.Ct} (z : V)
    (h : (labels c).Perm (s.names v)) : ((s.put v c).names z).Perm (s.names z) := by
  change (labels (update s.scene.cell v c z)).Perm _
  by_cases e : z = v
  · subst z; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _

variable [Field F]

theorem Step.names (h : s.Step P g H U s') (hc : s.Controls keys ext) (z : V) :
    (s'.names z).Perm (s.names z) := by
  cases h with
  | perm v ls hl =>
    apply names_put
    exact hl.symm.filterMap _
  | expire v c u hv ha ready =>
    change ((s.put v _).names z).Perm _
    apply names_put
    rw [Stage.names, hv, labels_insert, labels_insert]
  | merge v c a b n hv ha ready j q hq bound =>
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h
    have hn := h.2.1.unnamed (by simp [ha])
    have hj := h.1.join_name h.2.1 (by simp [ha])
    apply names_put
    rw [Stage.names, hv, labels_insert, labels_insert, labels_insert]
    change ((a.label.join b.label).name.toList ++ _).Perm _
    rw [hj, hn]
    rfl
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    have hu := hc v u (by simp [hv, Cell.insert])
    have hn := hu.unnamed (by simp [ha])
    change (labels (update (update (fun z => (s.scene.cell z).pull Prod.fst id) v
      (a.left L j (Tag.leave s.hidden.length) i)) w
      (a.right R j (u.label.take s.hidden.length) S i) z)).Perm (labels (s.scene.cell z))
    by_cases h : z = w
    · subst z
      rw [update_self, hw, Passage.right, labels_insert, labels_pull]
      change (u.label.name.toList ++ _).Perm _
      rw [hn]
      rfl
    rw [update_of_ne h]
    by_cases h' : z = v
    · subst z
      rw [update_self, hv, Passage.left, labels_insert, labels_insert, labels_pull, hn]
      rfl
    · rw [update_of_ne h', labels_pull]

theorem Reach.names (h : s.Reach P g H U s') (hc : s.Controls keys ext) (z : V) :
    (s'.names z).Perm (s.names z) := by
  induction h with
  | refl => exact .refl _
  | tail h step ih => exact (step.names (Reach.controls h hc) z).trans ih

end Unification.OmegaNetworks.Compression.Sphere.Surface.Stage
end
