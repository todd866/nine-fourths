import Mathlib
import Unification.RegistrationHeat.HorizonCollapse
import Unification.SpaceTimeSplit

/-!
# Reversible lattice exchange as a product of feeder chains

Maps `exchangeWhole σ` on a finite box to a commuting `StepSystem` with reachable states
order-isomorphic to `ProdGrid` of exit depths. `Local σ` confines crossings to the boundary
and bounds chain count by area; separation examples show which hypotheses imply diamonds.
-/
open Finset
open Unification.RegistrationCore
open Unification.RegistrationCore.HorizonCollapse
open Unification.RegistrationCore.ExchangeSpace
open Unification.RegistrationCore.LightSubstrate
open Unification.TimeFromReversibleWhole
open Unification.SpaceTimeSplit

namespace Unification.RecordDimension.Chains

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## §0. Commuting-Step Framework (verbatim definitions from `OrderDimProduct.lean`) -/

section StepFramework

abbrev ProdGrid {k : ℕ} (m : Fin k → ℕ) := (i : Fin k) → Fin (m i + 1)

def prodRank {k : ℕ} {m : Fin k → ℕ} (x : ProdGrid m) : ℕ := ∑ i, (x i : ℕ)

lemma prodRank_le {k : ℕ} {m : Fin k → ℕ} (x : ProdGrid m) :
    prodRank x ≤ ∑ i, m i := by
  unfold prodRank
  exact Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (x i).isLt

lemma prodRank_lt_of_lt {k : ℕ} {m : Fin k → ℕ} {x y : ProdGrid m} (h : x < y) :
    prodRank x < prodRank y := by
  rw [Pi.lt_def] at h
  obtain ⟨hle, i, hi⟩ := h
  unfold prodRank
  exact Finset.sum_lt_sum (fun j _ => Fin.le_iff_val_le_val.mp (hle j))
    ⟨i, mem_univ _, Fin.lt_def.mp hi⟩

theorem card_prodGrid {k : ℕ} (m : Fin k → ℕ) :
    (univ : Finset (ProdGrid m)).card = ∏ i, (m i + 1) := by
  simp [Fintype.card_pi, Fintype.card_fin]

/-- A deterministic `k`-kind partial transition system with initial state `init`. -/
structure StepSystem (S : Type*) (k : ℕ) where
  init : S
  step : Fin k → S → Option S

def OneStep {S : Type*} {k : ℕ} (sys : StepSystem S k) (x y : S) : Prop :=
  ∃ i : Fin k, sys.step i x = some y

def Reach {S : Type*} {k : ℕ} (sys : StepSystem S k) : S → S → Prop :=
  Relation.ReflTransGen (OneStep sys)

def Reachable {S : Type*} {k : ℕ} (sys : StepSystem S k) : Type _ :=
  {x : S // Reach sys sys.init x}

def StrictAcyclic {S : Type*} {k : ℕ} (sys : StepSystem S k) : Prop :=
  ∀ x : Reachable sys, ¬ Relation.TransGen (OneStep sys) x.1 x.1

def ForwardDiamond {S : Type*} {k : ℕ} (sys : StepSystem S k) : Prop :=
  ∀ x : Reachable sys, ∀ i j : Fin k, i ≠ j → ∀ y₁ y₂ : S,
    sys.step i x.1 = some y₁ → sys.step j x.1 = some y₂ →
      ∃ z : S, sys.step j y₁ = some z ∧ sys.step i y₂ = some z

def BackwardDiamond {S : Type*} {k : ℕ} (sys : StepSystem S k) : Prop :=
  ∀ x : Reachable sys, ∀ i j : Fin k, i ≠ j → ∀ y z : S,
    sys.step i x.1 = some y → sys.step j y = some z →
      ∃ y' : S, sys.step j x.1 = some y' ∧ sys.step i y' = some z

lemma transGen_of_reach_ne {S : Type*} {k : ℕ} {sys : StepSystem S k} {x y : S}
    (h : Reach sys x y) (hne : x ≠ y) : Relation.TransGen (OneStep sys) x y := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c hab hbc ih =>
    by_cases hxb : x = b
    · subst hxb; exact Relation.TransGen.single hbc
    · exact Relation.TransGen.tail (ih hxb) hbc

@[instance_reducible]
def reachablePartialOrder {S : Type*} {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) : PartialOrder (Reachable sys) where
  le x y := Reach sys x.1 y.1
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm x y hxy hyx := by
    by_contra hne
    have hv : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have h1 := transGen_of_reach_ne hxy hv
    have h2 := transGen_of_reach_ne hyx hv.symm
    exact hacyc x (h1.trans h2)

def stepPow {S : Type*} {k : ℕ} (sys : StepSystem S k) (i : Fin k) : ℕ → S → Option S
  | 0, x => some x
  | n + 1, x => (sys.step i x).bind (stepPow sys i n)

lemma stepPow_add {S : Type*} {k : ℕ} (sys : StepSystem S k) (i : Fin k) :
    ∀ a b : ℕ, ∀ x : S, stepPow sys i (a + b) x = (stepPow sys i a x).bind (stepPow sys i b) := by
  intro a
  induction a with
  | zero => intro b x; simp [stepPow]
  | succ a ih =>
    intro b x
    simp only [Nat.succ_add, stepPow]
    cases h : sys.step i x with
    | none => rfl
    | some y => exact ih b y

lemma reach_of_stepPow_eq_some {S : Type*} {k : ℕ} {sys : StepSystem S k} {i : Fin k} :
    ∀ {n : ℕ} {x y : S}, stepPow sys i n x = some y → Reach sys x y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    simp only [stepPow, Option.some.injEq] at h
    subst h; exact .refl
  | succ n ih =>
    intro x y h
    simp only [stepPow] at h
    cases hx : sys.step i x with
    | none => rw [hx] at h; simp at h
    | some x₁ =>
      rw [hx] at h
      exact Relation.ReflTransGen.head ⟨i, hx⟩ (ih h)

lemma transGen_of_stepPow_pos {S : Type*} {k : ℕ} {sys : StepSystem S k} {i : Fin k}
    {n : ℕ} (hn : 0 < n) {x y : S} (h : stepPow sys i n x = some y) :
    Relation.TransGen (OneStep sys) x y := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [stepPow] at h
    cases hx : sys.step i x with
    | none => rw [hx] at h; simp at h
    | some x₁ =>
      rw [hx] at h
      have hreach := reach_of_stepPow_eq_some h
      have hstep : Relation.TransGen (OneStep sys) x x₁ := Relation.TransGen.single ⟨i, hx⟩
      clear hx h hn
      induction hreach with
      | refl => exact hstep
      | tail _ hbc ih => exact Relation.TransGen.tail ih hbc

lemma stepPow_none_of_le {S : Type*} {k : ℕ} (sys : StepSystem S k) (i : Fin k) :
    ∀ {a b : ℕ} {x : S}, a ≤ b → stepPow sys i a x = none → stepPow sys i b x = none := by
  intro a b x hab ha
  have heq : b = a + (b - a) := by omega
  rw [heq, stepPow_add, ha]
  rfl

lemma exists_stepPow_none {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (i : Fin k) (x : Reachable sys) :
    ∃ n : ℕ, stepPow sys i n x.1 = none := by
  by_contra hall
  push Not at hall
  have hisSome : ∀ n : ℕ, (stepPow sys i n x.1).isSome := fun n =>
    Option.isSome_iff_ne_none.mpr (hall n)
  let f : Fin (Fintype.card S + 1) → S := fun t => (stepPow sys i t.1 x.1).get (hisSome t.1)
  have hf_eq : ∀ t : Fin (Fintype.card S + 1), stepPow sys i t.1 x.1 = some (f t) := fun t => by
    simp [f]
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hlt_case : ∀ u v : Fin (Fintype.card S + 1), u.1 < v.1 → f u = f v → False := by
    intro u v huv hfuv
    have hadd : stepPow sys i (u.1 + (v.1 - u.1)) x.1 = some (f v) := by
      have : u.1 + (v.1 - u.1) = v.1 := by omega
      rw [this]; exact hf_eq v
    rw [stepPow_add, hf_eq u] at hadd
    simp only [Option.bind_some] at hadd
    rw [← hfuv] at hadd
    have hreach_u : Reach sys sys.init (f u) := x.2.trans (reach_of_stepPow_eq_some (hf_eq u))
    exact hacyc ⟨f u, hreach_u⟩ (transGen_of_stepPow_pos (by omega) hadd)
  rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
  · exact hlt_case a b h hfab
  · exact hlt_case b a h hfab.symm

def rem {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (i : Fin k) (x : Reachable sys) : ℕ :=
  Nat.find (exists_stepPow_none sys hacyc i x) - 1

lemma rem_congr {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (i : Fin k) {x y : Reachable sys} (h : x.1 = y.1) :
    rem sys hacyc i x = rem sys hacyc i y := by
  cases x; cases y; cases h; rfl

lemma rem_spec {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (i : Fin k) (x : Reachable sys) :
    (stepPow sys i (rem sys hacyc i x) x.1).isSome ∧
    stepPow sys i (rem sys hacyc i x + 1) x.1 = none := by
  set n := Nat.find (exists_stepPow_none sys hacyc i x)
  have hn_none : stepPow sys i n x.1 = none := Nat.find_spec (exists_stepPow_none sys hacyc i x)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_none
    simp [stepPow] at hn_none
  have hprev : stepPow sys i (n - 1) x.1 ≠ none :=
    Nat.find_min (exists_stepPow_none sys hacyc i x) (by omega)
  have hsucc : n - 1 + 1 = n := by omega
  exact ⟨Option.isSome_iff_ne_none.mpr hprev, hsucc ▸ hn_none⟩

lemma rem_eq_of_spec {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (i : Fin k) (x : Reachable sys) {r : ℕ}
    (hsome : (stepPow sys i r x.1).isSome) (hnone : stepPow sys i (r + 1) x.1 = none) :
    rem sys hacyc i x = r := by
  have ⟨hs, hn⟩ := rem_spec sys hacyc i x
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := stepPow_none_of_le sys i (show rem sys hacyc i x + 1 ≤ r by omega) hn
    rw [this] at hsome; simp at hsome
  · have := stepPow_none_of_le sys i (show r + 1 ≤ rem sys hacyc i x by omega) hnone
    rw [this] at hs; simp at hs

lemma rem_step_self {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (i : Fin k) (x : Reachable sys) {y : S}
    (hxy : sys.step i x.1 = some y) :
    rem sys hacyc i x = rem sys hacyc i ⟨y, x.2.tail ⟨i, hxy⟩⟩ + 1 := by
  have ⟨hs, hn⟩ := rem_spec sys hacyc i ⟨y, x.2.tail ⟨i, hxy⟩⟩
  refine rem_eq_of_spec sys hacyc i x ?_ ?_
  · simp only [stepPow, hxy, Option.bind_some]; exact hs
  · simp only [stepPow, hxy, Option.bind_some]; exact hn

lemma stepPow_isSome_step_ne_fwd {S : Type*} {k : ℕ} (sys : StepSystem S k)
    (hfd : ForwardDiamond sys) {i j : Fin k} (hij : i ≠ j) :
    ∀ n : ℕ, ∀ (x : Reachable sys) (y : S),
      sys.step j x.1 = some y → (stepPow sys i n x.1).isSome → (stepPow sys i n y).isSome := by
  intro n
  induction n with
  | zero => intro _ y _ _; simp [stepPow]
  | succ n ih =>
    intro x y hxy hsome
    simp only [stepPow] at hsome ⊢
    cases hx : sys.step i x.1 with
    | none => rw [hx] at hsome; simp at hsome
    | some x₁ =>
      rw [hx] at hsome
      obtain ⟨z, hz1, hz2⟩ := hfd x i j hij x₁ y hx hxy
      rw [hz2]
      exact ih ⟨x₁, x.2.tail ⟨i, hx⟩⟩ z hz1 hsome

lemma stepPow_isSome_step_ne_bwd {S : Type*} {k : ℕ} (sys : StepSystem S k)
    (hbd : BackwardDiamond sys) {i j : Fin k} (hij : i ≠ j) :
    ∀ n : ℕ, ∀ (x : Reachable sys) (y : S),
      sys.step j x.1 = some y → (stepPow sys i n y).isSome → (stepPow sys i n x.1).isSome := by
  intro n
  induction n with
  | zero => intro x _ _ _; simp [stepPow]
  | succ n ih =>
    intro x y hxy hsome
    simp only [stepPow] at hsome ⊢
    cases hy : sys.step i y with
    | none => rw [hy] at hsome; simp at hsome
    | some y₁ =>
      rw [hy] at hsome
      obtain ⟨x₁, hx1, hxy1⟩ := hbd x j i hij.symm y y₁ hxy hy
      rw [hx1]
      exact ih ⟨x₁, x.2.tail ⟨i, hx1⟩⟩ y₁ hxy1 hsome

lemma rem_step_ne {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (hfd : ForwardDiamond sys) (hbd : BackwardDiamond sys)
    {i j : Fin k} (hij : i ≠ j) (x : Reachable sys) {y : S} (hxy : sys.step j x.1 = some y) :
    rem sys hacyc i ⟨y, x.2.tail ⟨j, hxy⟩⟩ = rem sys hacyc i x := by
  have ⟨hsx, hnx⟩ := rem_spec sys hacyc i x
  refine rem_eq_of_spec sys hacyc i ⟨y, x.2.tail ⟨j, hxy⟩⟩ ?_ ?_
  · exact stepPow_isSome_step_ne_fwd sys hfd hij _ x y hxy hsx
  · by_contra hne
    have hsome := stepPow_isSome_step_ne_bwd sys hbd hij _ x y hxy
      (Option.isSome_iff_ne_none.mpr hne)
    rw [hnx] at hsome; simp at hsome

def exec {S : Type*} {k : ℕ} (sys : StepSystem S k) : List (Fin k) → S → Option S
  | [], x => some x
  | i :: ws, x => (sys.step i x).bind (exec sys ws)

lemma exec_append {S : Type*} {k : ℕ} (sys : StepSystem S k) :
    ∀ w₁ w₂ : List (Fin k), ∀ x : S,
      exec sys (w₁ ++ w₂) x = (exec sys w₁ x).bind (exec sys w₂) := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ x; simp [exec]
  | cons i ws ih =>
    intro w₂ x
    simp only [List.cons_append, exec]
    cases sys.step i x with
    | none => rfl
    | some y => exact ih w₂ y

lemma reach_of_exec_eq_some {S : Type*} {k : ℕ} {sys : StepSystem S k} :
    ∀ {w : List (Fin k)} {x y : S}, exec sys w x = some y → Reach sys x y := by
  intro w
  induction w with
  | nil =>
    intro x y h
    simp only [exec, Option.some.injEq] at h; subst h; exact .refl
  | cons i ws ih =>
    intro x y h
    simp only [exec] at h
    cases hx : sys.step i x with
    | none => rw [hx] at h; simp at h
    | some x₁ =>
      rw [hx] at h
      exact Relation.ReflTransGen.head ⟨i, hx⟩ (ih h)

lemma exists_exec_of_reach {S : Type*} {k : ℕ} {sys : StepSystem S k} {x y : S}
    (h : Reach sys x y) : ∃ w : List (Fin k), exec sys w x = some y := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨i, hi⟩ := hbc
    refine ⟨w ++ [i], ?_⟩
    rw [exec_append, hw]
    simp [exec, hi]

lemma exec_perm_of_backwardDiamond {S : Type*} {k : ℕ} (sys : StepSystem S k)
    (hbd : BackwardDiamond sys) :
    ∀ {w₁ w₂ : List (Fin k)}, w₁.Perm w₂ → ∀ (x : Reachable sys) {z : S},
      exec sys w₁ x.1 = some z → exec sys w₂ x.1 = some z := by
  intro w₁ w₂ hperm
  induction hperm with
  | nil => intro _ _ h; exact h
  | @cons a l₁ l₂ _ ih =>
    intro x z h
    simp only [exec] at h ⊢
    cases hx : sys.step a x.1 with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      exact ih ⟨y, x.2.tail ⟨a, hx⟩⟩ h
  | @swap a b l =>
    intro x z h
    by_cases hab : a = b
    · subst hab; exact h
    · simp only [exec] at h ⊢
      cases hx : sys.step b x.1 with
      | none => rw [hx] at h; simp at h
      | some y =>
        rw [hx, Option.bind_some] at h
        cases hy : sys.step a y with
        | none => rw [hy] at h; simp at h
        | some u =>
          rw [hy, Option.bind_some] at h
          obtain ⟨y', hxy', hy'u⟩ := hbd x b a (Ne.symm hab) y u hx hy
          rw [hxy', Option.bind_some, hy'u, Option.bind_some]
          exact h
  | trans _ _ ih1 ih2 =>
    intro x z h
    exact ih2 x (ih1 x h)

lemma rem_exec {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (hfd : ForwardDiamond sys) (hbd : BackwardDiamond sys) :
    ∀ (w : List (Fin k)) (x : Reachable sys) (y : S) (h : exec sys w x.1 = some y) (i : Fin k),
      rem sys hacyc i ⟨y, x.2.trans (reach_of_exec_eq_some h)⟩ + w.count i =
        rem sys hacyc i x := by
  intro w
  induction w with
  | nil =>
    intro x y h i
    simp only [exec, Option.some.injEq] at h
    subst h
    simp only [List.count_nil, Nat.add_zero]
    exact rem_congr sys hacyc i rfl
  | cons a ws ih =>
    intro x y h i
    have h0 : exec sys (a :: ws) x.1 = some y := h
    simp only [exec] at h
    cases hx : sys.step a x.1 with
    | none => rw [hx] at h; simp at h
    | some x₁ =>
      rw [hx, Option.bind_some] at h
      have ih' := ih ⟨x₁, x.2.tail ⟨a, hx⟩⟩ y h i
      have hcongr : rem sys hacyc i ⟨y, x.2.trans (reach_of_exec_eq_some h0)⟩ =
          rem sys hacyc i ⟨y, (x.2.tail ⟨a, hx⟩).trans (reach_of_exec_eq_some h)⟩ :=
        rem_congr sys hacyc i rfl
      by_cases hia : a = i
      · subst hia
        have hself := rem_step_self sys hacyc a x hx
        simp only [List.count_cons_self]
        omega
      · have hne := rem_step_ne sys hacyc hfd hbd (Ne.symm hia) x hx
        simp only [List.count_cons, beq_eq_false_iff_ne.mpr hia, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        omega

lemma exists_reach_of_le_rem {S : Type*} [Fintype S] {k : ℕ} (sys : StepSystem S k)
    (hacyc : StrictAcyclic sys) (hfd : ForwardDiamond sys) (hbd : BackwardDiamond sys) :
    ∀ (N : ℕ) (x : Reachable sys) (d : Fin k → ℕ),
      (∑ i, d i) = N → (∀ i, d i ≤ rem sys hacyc i x) →
      ∃ z : Reachable sys, Reach sys x.1 z.1 ∧ ∀ i, rem sys hacyc i z = rem sys hacyc i x - d i := by
  intro N
  induction N with
  | zero =>
    intro x d hsum _
    have hd0 : ∀ i, d i = 0 := fun i =>
      (Finset.sum_eq_zero_iff.mp hsum) i (mem_univ i)
    refine ⟨x, .refl, fun i => by simp [hd0 i]⟩
  | succ N ih =>
    intro x d hsum hle
    have hex : ∃ i₀ : Fin k, 0 < d i₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ i, d i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hrem_pos : 0 < rem sys hacyc i₀ x := lt_of_lt_of_le hi₀ (hle i₀)
    have hstep_some : (sys.step i₀ x.1).isSome := by
      have ⟨hs, _⟩ := rem_spec sys hacyc i₀ x
      cases hrem : rem sys hacyc i₀ x with
      | zero => omega
      | succ r =>
        rw [hrem] at hs
        simp only [stepPow] at hs
        cases hx : sys.step i₀ x.1 with
        | none => rw [hx] at hs; simp at hs
        | some _ => rfl
    cases hx : sys.step i₀ x.1 with
    | none => rw [hx] at hstep_some; simp at hstep_some
    | some x₁ =>
      let x₁r : Reachable sys := ⟨x₁, x.2.tail ⟨i₀, hx⟩⟩
      let d' : Fin k → ℕ := Function.update d i₀ (d i₀ - 1)
      have hsum' : ∑ i, d' i = N := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀)] at hsum ⊢
        have hrest : ∑ i ∈ univ.erase i₀, d' i = ∑ i ∈ univ.erase i₀, d i :=
          Finset.sum_congr rfl fun i hi => by simp [d', (mem_erase.mp hi).1]
        have hself : d' i₀ = d i₀ - 1 := by simp [d']
        rw [hrest, hself]; omega
      have hle' : ∀ i, d' i ≤ rem sys hacyc i x₁r := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          have hself := rem_step_self sys hacyc i x hx
          have hxr : rem sys hacyc i x₁r = rem sys hacyc i ⟨x₁, x.2.tail ⟨i, hx⟩⟩ := rfl
          simp only [d', Function.update_self]
          have := hle i
          omega
        · have hne := rem_step_ne sys hacyc hfd hbd hi x hx
          have hxr : rem sys hacyc i x₁r = rem sys hacyc i ⟨x₁, x.2.tail ⟨i₀, hx⟩⟩ := rfl
          simp only [d', Function.update_of_ne hi]
          have := hle i
          omega
      obtain ⟨z, hxz, hzrem⟩ := ih x₁r d' hsum' hle'
      refine ⟨z, Relation.ReflTransGen.head ⟨i₀, hx⟩ hxz, fun i => ?_⟩
      rw [hzrem i]
      by_cases hi : i = i₀
      · subst hi
        have hself := rem_step_self sys hacyc i x hx
        have hxr : rem sys hacyc i x₁r = rem sys hacyc i ⟨x₁, x.2.tail ⟨i, hx⟩⟩ := rfl
        simp only [d', Function.update_self]
        omega
      · have hne := rem_step_ne sys hacyc hfd hbd hi x hx
        have hxr : rem sys hacyc i x₁r = rem sys hacyc i ⟨x₁, x.2.tail ⟨i₀, hx⟩⟩ := rfl
        simp only [d', Function.update_of_ne hi]
        rw [hxr, hne]

/-- **Commuting-Steps Theorem** (`OrderDimProduct.lean`): finite, strictly acyclic `StepSystem`
with `ForwardDiamond` and `BackwardDiamond` has reachable order isomorphic to `ProdGrid m`,
where `m i = rem i init`. -/
def commutingSteps_orderIso_prodGrid {S : Type*} [Fintype S] {k : ℕ}
    (sys : StepSystem S k) (hacyc : StrictAcyclic sys)
    (hfd : ForwardDiamond sys) (hbd : BackwardDiamond sys) :
    letI := reachablePartialOrder sys hacyc
    Reachable sys ≃o ProdGrid (fun i => rem sys hacyc i ⟨sys.init, .refl⟩) := by
  letI := reachablePartialOrder sys hacyc
  let m : Fin k → ℕ := fun i => rem sys hacyc i ⟨sys.init, .refl⟩
  have hrem_le : ∀ (x : Reachable sys) (i : Fin k), rem sys hacyc i x ≤ m i := by
    intro x i
    obtain ⟨w, hw⟩ := exists_exec_of_reach x.2
    have h := rem_exec sys hacyc hfd hbd w ⟨sys.init, .refl⟩ x.1 hw i
    have hcx : rem sys hacyc i ⟨x.1, _⟩ = rem sys hacyc i x := rem_congr sys hacyc i rfl
    dsimp only [m]; omega
  let coord : Reachable sys → ProdGrid m := fun x i =>
    ⟨m i - rem sys hacyc i x, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have hcoord_inj : Function.Injective coord := by
    intro x y hxy
    have hrem_eq : ∀ i, rem sys hacyc i x = rem sys hacyc i y := by
      intro i
      have hi : m i - rem sys hacyc i x = m i - rem sys hacyc i y :=
        congrArg (fun f : ProdGrid m => (f i : ℕ)) hxy
      have hx := hrem_le x i
      have hy := hrem_le y i
      omega
    obtain ⟨w₁, hw₁⟩ := exists_exec_of_reach x.2
    obtain ⟨w₂, hw₂⟩ := exists_exec_of_reach y.2
    have hperm : w₁.Perm w₂ := by
      rw [List.perm_iff_count]
      intro i
      have h1 := rem_exec sys hacyc hfd hbd w₁ ⟨sys.init, .refl⟩ x.1 hw₁ i
      have h2 := rem_exec sys hacyc hfd hbd w₂ ⟨sys.init, .refl⟩ y.1 hw₂ i
      have hcx : rem sys hacyc i ⟨x.1, _⟩ = rem sys hacyc i x := rem_congr sys hacyc i rfl
      have hcy : rem sys hacyc i ⟨y.1, _⟩ = rem sys hacyc i y := rem_congr sys hacyc i rfl
      have he := hrem_eq i
      omega
    have heq := exec_perm_of_backwardDiamond sys hbd hperm ⟨sys.init, .refl⟩ hw₁
    rw [hw₂] at heq
    exact Subtype.ext (Option.some.inj heq.symm)
  have hcoord_surj : Function.Surjective coord := by
    intro c
    obtain ⟨z, _, hz⟩ := exists_reach_of_le_rem sys hacyc hfd hbd (∑ i, (c i : ℕ))
      ⟨sys.init, .refl⟩ (fun i => (c i : ℕ)) rfl (fun i => Nat.lt_succ_iff.mp (c i).isLt)
    refine ⟨z, funext fun i => Fin.ext ?_⟩
    have hc : (c i : ℕ) ≤ m i := Nat.lt_succ_iff.mp (c i).isLt
    change m i - rem sys hacyc i z = (c i : ℕ)
    rw [hz i]; dsimp only [m] at hc ⊢; omega
  have hcoord_le : ∀ x y : Reachable sys, x ≤ y ↔ coord x ≤ coord y := by
    intro x y
    constructor
    · intro hxy i
      obtain ⟨w, hw⟩ := exists_exec_of_reach hxy
      have h := rem_exec sys hacyc hfd hbd w x y.1 hw i
      have hcy : rem sys hacyc i ⟨y.1, _⟩ = rem sys hacyc i y := rem_congr sys hacyc i rfl
      have hx := hrem_le x i
      have hy := hrem_le y i
      exact Fin.le_def.mpr (by dsimp only [coord]; omega)
    · intro hle
      have hrem_ge : ∀ i, rem sys hacyc i y ≤ rem sys hacyc i x := by
        intro i
        have hi : m i - rem sys hacyc i x ≤ m i - rem sys hacyc i y := Fin.le_def.mp (hle i)
        have hx := hrem_le x i
        have hy := hrem_le y i
        omega
      let d : Fin k → ℕ := fun i => rem sys hacyc i x - rem sys hacyc i y
      obtain ⟨z, hxz, hz⟩ := exists_reach_of_le_rem sys hacyc hfd hbd (∑ i, d i)
        x d rfl (fun i => Nat.sub_le _ _)
      have hzy : z = y := hcoord_inj (funext fun i => Fin.ext (by
        change m i - rem sys hacyc i z = m i - rem sys hacyc i y
        rw [hz i]
        have := hrem_ge i
        dsimp only [d]; omega))
      subst hzy
      exact hxz
  exact
    { Equiv.ofBijective coord ⟨hcoord_inj, hcoord_surj⟩ with
      map_rel_iff' := fun {x y} => (hcoord_le x y).symm }

/-- Reindexing `ProdGrid` along a function equality on chain lengths. -/
def prodGridCast {k : ℕ} {m₁ m₂ : Fin k → ℕ} (h : m₁ = m₂) : ProdGrid m₁ ≃o ProdGrid m₂ where
  toFun x i := Fin.cast (by rw [h]) (x i)
  invFun y i := Fin.cast (by rw [h]) (y i)
  left_inv x := by funext i; ext; simp
  right_inv y := by funext i; ext; simp
  map_rel_iff' := by
    intro x y
    constructor <;> intro hle i <;> exact Fin.le_def.mpr (by simpa using Fin.le_def.mp (hle i))

end StepFramework

/-! ## §1. Reading crossing links, unclosable links, and feeder chains off `(σ, Q)` -/

section FeederOrbits

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma perm_iterate_symm_cancel (σ : Equiv.Perm ι) :
    ∀ (m : ℕ) (x : ι), σ^[m] (σ.symm^[m] x) = x
  | 0, _ => rfl
  | m + 1, x => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        Equiv.apply_symm_apply, perm_iterate_symm_cancel σ m x]

omit [DecidableEq ι] in
lemma perm_iterate_apply_symm_lt (σ : Equiv.Perm ι) {a b : ℕ} (hab : a < b) (x : ι) :
    σ^[a + 1] (σ.symm^[b] x) = σ.symm^[b - a - 1] x := by
  have hb : b = (a + 1) + (b - a - 1) := by omega
  calc σ^[a + 1] (σ.symm^[b] x)
      = σ^[a + 1] (σ.symm^[a + 1] (σ.symm^[b - a - 1] x)) := by
          rw [← Function.iterate_add_apply, ← hb]
    _ = σ.symm^[b - a - 1] x := perm_iterate_symm_cancel σ (a + 1) _

omit [DecidableEq ι] in
lemma perm_iterate_apply_symm_succ (σ : Equiv.Perm ι) (a : ℕ) (x : ι) :
    σ^[a + 1] (σ.symm^[a] x) = σ x := by
  rw [Function.iterate_succ_apply', perm_iterate_symm_cancel]

/-- All crossing links of `σ` out of `Q` (registered by `descRecord (restrict Q)`). -/
def crossingSet (σ : Equiv.Perm ι) (Q : Finset ι) : Finset (Crossing σ Q) :=
  Finset.univ

theorem card_crossingSet (σ : Equiv.Perm ι) (Q : Finset ι) :
    (crossingSet σ Q).card = crossCount σ Q := by
  simp [crossingSet, crossCount]

/-- **Unclosable (one-way forever) crossing links** of `σ` out of `Q`: sites `c ∈ Q` whose
forward `σ`-orbit never returns to `Q`. A thrifty record (`AreaHysteresis`) registers only
these links and merges zero bits for returning/closable links (`twoWay_buffer_count_zero`). -/
def unclosableSet (σ : Equiv.Perm ι) (Q : Finset ι) : Finset (Crossing σ Q) :=
  Finset.univ.filter fun c => ∀ n : ℕ, 1 ≤ n → σ^[n] c.1.1 ∉ Q

theorem card_unclosableSet_le (σ : Equiv.Perm ι) (Q : Finset ι) :
    (unclosableSet σ Q).card ≤ crossCount σ Q := by
  rw [← card_crossingSet]
  exact Finset.card_le_card (Finset.filter_subset _ _)

omit [DecidableEq ι] in
/-- Every crossing link `c ∈ Crossing σ Q` has a finite backward orbit inside `Q`: since `σ`
is a bijection on `ι` and `σ c ∉ Q`, the backward iterates `σ⁻ʳ(c)` cannot stay in the finite
set `Q` forever. -/
theorem exists_exit_backward (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) :
    ∃ r : ℕ, 1 ≤ r ∧ σ.symm^[r] c.1.1 ∉ Q := by
  by_contra hall
  push Not at hall
  have hmem : ∀ r : ℕ, σ.symm^[r] c.1.1 ∈ Q := by
    intro r
    cases r with
    | zero => simp
    | succ r => exact hall (r + 1) (Nat.succ_le_succ (Nat.zero_le _))
  let f : Fin (Q.card + 1) → Q := fun t => ⟨σ.symm^[t.1] c.1.1, hmem t.1⟩
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have heq : σ.symm^[a.1] c.1.1 = σ.symm^[b.1] c.1.1 := congrArg Subtype.val hfab
  rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hlt
  · have h1 := congrArg (σ^[a.1 + 1]) heq
    rw [perm_iterate_apply_symm_succ, perm_iterate_apply_symm_lt σ hlt] at h1
    exact c.2 (h1 ▸ hmem (b.1 - a.1 - 1))
  · have h1 := congrArg (σ^[b.1 + 1]) heq.symm
    rw [perm_iterate_apply_symm_succ, perm_iterate_apply_symm_lt σ hlt] at h1
    exact c.2 (h1 ▸ hmem (a.1 - b.1 - 1))

/-- **Exit depth (per-link budget read directly off `σ` and `Q`)**: the number of sites inside
`Q` along the backward `σ`-orbit feeding into crossing link `c`. -/
def exitDepth (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) : ℕ :=
  Nat.find (exists_exit_backward σ Q c)

theorem exitDepth_pos (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) :
    1 ≤ exitDepth σ Q c :=
  (Nat.find_spec (exists_exit_backward σ Q c)).1

theorem exitDepth_not_mem (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) :
    σ.symm^[exitDepth σ Q c] c.1.1 ∉ Q :=
  (Nat.find_spec (exists_exit_backward σ Q c)).2

theorem mem_box_of_lt_exitDepth (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q)
    {r : ℕ} (hr : r < exitDepth σ Q c) : σ.symm^[r] c.1.1 ∈ Q := by
  cases r with
  | zero => simp
  | succ r =>
    by_contra hnot
    exact Nat.find_min (exists_exit_backward σ Q c) hr ⟨Nat.succ_le_succ (Nat.zero_le _), hnot⟩

theorem exitDepth_eq_of_spec (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) {L : ℕ}
    (hL : 1 ≤ L) (hmem : ∀ r < L, σ.symm^[r] c.1.1 ∈ Q) (hout : σ.symm^[L] c.1.1 ∉ Q) :
    exitDepth σ Q c = L := by
  apply le_antisymm
  · exact Nat.find_min' (exists_exit_backward σ Q c) ⟨hL, hout⟩
  · by_contra hlt
    push Not at hlt
    exact exitDepth_not_mem σ Q c (hmem _ hlt)

/-- **THEOREM (Disjointness of feeder chains — the exact geometric consequence of `σ` being a
bijection)**: distinct crossing links have pairwise disjoint backward orbits inside `Q`, and
each single link's backward orbit inside `Q` has no self-intersections.
Notice **`Local σ` is NOT used here** — only `σ : Equiv.Perm ι` and `σ c ∉ Q`. -/
theorem feeder_disjoint (σ : Equiv.Perm ι) (Q : Finset ι)
    {c₁ c₂ : Crossing σ Q} {r₁ r₂ : ℕ}
    (h₁ : r₁ < exitDepth σ Q c₁) (h₂ : r₂ < exitDepth σ Q c₂)
    (heq : σ.symm^[r₁] c₁.1.1 = σ.symm^[r₂] c₂.1.1) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exfalso
    have h := congrArg (σ^[r₁ + 1]) heq
    rw [perm_iterate_apply_symm_succ, perm_iterate_apply_symm_lt σ hlt] at h
    have hin : σ.symm^[r₂ - r₁ - 1] c₂.1.1 ∈ Q :=
      mem_box_of_lt_exitDepth σ Q c₂ (by omega)
    exact c₁.2 (h ▸ hin)
  · have h := congrArg (σ^[r₁]) heq
    rw [perm_iterate_symm_cancel, perm_iterate_symm_cancel] at h
    exact ⟨Subtype.ext (Subtype.ext h), rfl⟩
  · exfalso
    have h := congrArg (σ^[r₂ + 1]) heq.symm
    rw [perm_iterate_apply_symm_succ, perm_iterate_apply_symm_lt σ hgt] at h
    have hin : σ.symm^[r₁ - r₂ - 1] c₁.1.1 ∈ Q :=
      mem_box_of_lt_exitDepth σ Q c₁ (by omega)
    exact c₂.2 (h ▸ hin)

end FeederOrbits

/-! ## §2. The Non-Circular Step System on Registered Subsets `Finset Q` -/

section CrossingStepSystem

variable {ι : Type*} [DecidableEq ι]

/-- Equivalence indexing a finite set `K` of crossing links by `Fin K.card`. -/
def kindEquiv {σ : Equiv.Perm ι} {Q : Finset ι} (K : Finset (Crossing σ Q)) :
    Fin K.card ≃ K :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm

/-- The crossing link corresponding to kind `i : Fin K.card`. -/
def kindOf {σ : Equiv.Perm ι} {Q : Finset ι} (K : Finset (Crossing σ Q))
    (i : Fin K.card) : Crossing σ Q :=
  (kindEquiv K i).1

omit [DecidableEq ι] in
lemma kindOf_mem {σ : Equiv.Perm ι} {Q : Finset ι} (K : Finset (Crossing σ Q))
    (i : Fin K.card) : kindOf K i ∈ K :=
  (kindEquiv K i).2

omit [DecidableEq ι] in
lemma kindOf_injective {σ : Equiv.Perm ι} {Q : Finset ι} (K : Finset (Crossing σ Q)) :
    Function.Injective (kindOf K) := fun _ _ h =>
  (kindEquiv K).injective (Subtype.ext h)

/-- For any crossing link `c` and registered subset `R ⊆ Q`, some backward iterate of `c` is
not in `R` (at latest `r = exitDepth σ Q c`, which has left `Q`). -/
lemma exists_not_in_reg (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q) :
    ∃ r : ℕ, ¬ (∃ h : σ.symm^[r] c.1.1 ∈ Q, ⟨σ.symm^[r] c.1.1, h⟩ ∈ R) :=
  ⟨exitDepth σ Q c, fun ⟨h, _⟩ => exitDepth_not_mem σ Q c h⟩

/-- The index along `c`'s backward orbit of the first site not yet registered in `R`. -/
def nextIdx (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q) : ℕ :=
  Nat.find (exists_not_in_reg σ Q c R)

lemma nextIdx_le_exitDepth (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q) :
    nextIdx σ Q c R ≤ exitDepth σ Q c :=
  Nat.find_min' (exists_not_in_reg σ Q c R) (fun ⟨h, _⟩ => exitDepth_not_mem σ Q c h)

/-- The next unregistered site of `Q` waiting to exit through crossing link `c`, given
already-registered subset `R : Finset Q`. Returns `none` once `c`'s entire in-box feeder
chain has been registered. -/
def nextSite (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q) : Option Q :=
  let r := nextIdx σ Q c R
  if h : σ.symm^[r] c.1.1 ∈ Q then some ⟨σ.symm^[r] c.1.1, h⟩ else none

lemma nextSite_eq_some_iff (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q)
    (x : Q) :
    nextSite σ Q c R = some x ↔
      ∃ h : nextIdx σ Q c R < exitDepth σ Q c,
        x = ⟨σ.symm^[nextIdx σ Q c R] c.1.1, mem_box_of_lt_exitDepth σ Q c h⟩ := by
  unfold nextSite
  dsimp only
  have hle := nextIdx_le_exitDepth σ Q c R
  constructor
  · intro h
    split_ifs at h with hmem
    have hlt : nextIdx σ Q c R < exitDepth σ Q c := by
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso; rw [heq] at hmem; exact exitDepth_not_mem σ Q c hmem
    exact ⟨hlt, (Option.some.inj h).symm⟩
  · rintro ⟨hlt, rfl⟩
    have hmem : σ.symm^[nextIdx σ Q c R] c.1.1 ∈ Q := mem_box_of_lt_exitDepth σ Q c hlt
    simp only [hmem, ↓reduceDIte]

lemma nextSite_not_mem (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q)
    {x : Q} (hx : nextSite σ Q c R = some x) : x ∉ R := by
  obtain ⟨hlt, rfl⟩ := (nextSite_eq_some_iff σ Q c R x).mp hx
  have hspec := Nat.find_spec (exists_not_in_reg σ Q c R)
  intro hmem
  exact hspec ⟨mem_box_of_lt_exitDepth σ Q c hlt, hmem⟩

lemma nextSite_mem_feeder (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) (R : Finset Q)
    {x : Q} (hx : nextSite σ Q c R = some x) :
    ∃ r < exitDepth σ Q c, x.1 = σ.symm^[r] c.1.1 := by
  obtain ⟨hlt, rfl⟩ := (nextSite_eq_some_iff σ Q c R x).mp hx
  exact ⟨nextIdx σ Q c R, hlt, rfl⟩

/-- **Core non-interference lemma**: inserting a site `x` from link `c₁`'s feeder chain never
changes `nextIdx` or `nextSite` of any other crossing link `c₂ ≠ c₁`. -/
lemma nextIdx_insert_of_ne (σ : Equiv.Perm ι) (Q : Finset ι)
    {c₁ c₂ : Crossing σ Q} (hne : c₁ ≠ c₂) (R : Finset Q) {x : Q}
    (hx : ∃ r₁ < exitDepth σ Q c₁, x.1 = σ.symm^[r₁] c₁.1.1) :
    nextIdx σ Q c₂ (insert x R) = nextIdx σ Q c₂ R := by
  obtain ⟨r₁, hr₁, hxeq⟩ := hx
  have hiff : ∀ r ≤ exitDepth σ Q c₂,
      (∃ h : σ.symm^[r] c₂.1.1 ∈ Q, ⟨σ.symm^[r] c₂.1.1, h⟩ ∈ insert x R) ↔
      (∃ h : σ.symm^[r] c₂.1.1 ∈ Q, ⟨σ.symm^[r] c₂.1.1, h⟩ ∈ R) := by
    intro r hr
    rcases hr.lt_or_eq with hlt | rfl
    · constructor
      · rintro ⟨h, hmem⟩
        rcases Finset.mem_insert.mp hmem with heq | hR
        · exfalso
          have hval : σ.symm^[r] c₂.1.1 = σ.symm^[r₁] c₁.1.1 :=
            (congrArg Subtype.val heq).trans hxeq
          exact hne (feeder_disjoint σ Q hr₁ hlt hval.symm).1
        · exact ⟨h, hR⟩
      · rintro ⟨h, hR⟩
        exact ⟨h, Finset.mem_insert_of_mem hR⟩
    · constructor <;> rintro ⟨h, _⟩ <;> exact absurd h (exitDepth_not_mem σ Q c₂)
  apply le_antisymm
  · apply Nat.find_min'
    rw [hiff _ (nextIdx_le_exitDepth σ Q c₂ R)]
    exact Nat.find_spec (exists_not_in_reg σ Q c₂ R)
  · apply Nat.find_min'
    rw [← hiff _ (nextIdx_le_exitDepth σ Q c₂ (insert x R))]
    exact Nat.find_spec (exists_not_in_reg σ Q c₂ (insert x R))

lemma nextSite_insert_of_ne (σ : Equiv.Perm ι) (Q : Finset ι)
    {c₁ c₂ : Crossing σ Q} (hne : c₁ ≠ c₂) (R : Finset Q) {x : Q}
    (hx : ∃ r₁ < exitDepth σ Q c₁, x.1 = σ.symm^[r₁] c₁.1.1) :
    nextSite σ Q c₂ (insert x R) = nextSite σ Q c₂ R := by
  unfold nextSite
  rw [nextIdx_insert_of_ne σ Q hne R hx]

/-- **The explicit, non-circular step system of an exchange record**:
* States: `Finset Q` (subsets of box sites whose content has been irreversibly registered).
* `init`: `∅` (no sites registered yet).
* Kinds: `Fin K.card`, one kind per active crossing link `c ∈ K ⊆ Crossing σ Q`.
* `step i R`: register the next site `nextSite σ Q c R` waiting to exit through link `c`
  (inserting it into `R`), or `none` if `c`'s in-box feeder chain is exhausted. -/
def crossingStepSys (σ : Equiv.Perm ι) (Q : Finset ι) (K : Finset (Crossing σ Q)) :
    StepSystem (Finset Q) K.card where
  init := ∅
  step i R := (nextSite σ Q (kindOf K i) R).map (fun x => insert x R)

/-- The step system of `descRecord (restrict Q)` (all 1-step crossing links). -/
abbrev descStepSys (σ : Equiv.Perm ι) (Q : Finset ι) :
    StepSystem (Finset Q) (crossingSet σ Q).card :=
  crossingStepSys σ Q (crossingSet σ Q)

/-- The step system of a thrifty record (only unclosable / one-way crossing links). -/
abbrev thriftyStepSys (σ : Equiv.Perm ι) (Q : Finset ι) :
    StepSystem (Finset Q) (unclosableSet σ Q).card :=
  crossingStepSys σ Q (unclosableSet σ Q)

lemma crossingStepSys_step_eq_some_iff {σ : Equiv.Perm ι} {Q : Finset ι}
    {K : Finset (Crossing σ Q)} {i : Fin K.card} {R R' : Finset Q} :
    (crossingStepSys σ Q K).step i R = some R' ↔
      ∃ x : Q, nextSite σ Q (kindOf K i) R = some x ∧ R' = insert x R := by
  simp only [crossingStepSys, Option.map_eq_some_iff]
  exact ⟨fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.symm⟩, fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.symm⟩⟩

lemma crossingStepSys_step_card {σ : Equiv.Perm ι} {Q : Finset ι}
    {K : Finset (Crossing σ Q)} {i : Fin K.card} {R R' : Finset Q}
    (h : (crossingStepSys σ Q K).step i R = some R') :
    R'.card = R.card + 1 := by
  obtain ⟨x, hx, rfl⟩ := crossingStepSys_step_eq_some_iff.mp h
  rw [Finset.card_insert_of_notMem (nextSite_not_mem σ Q (kindOf K i) R hx)]

/-- **THEOREM (Strict acyclicity)**: every step strictly increases the number of registered
sites `R.card`. -/
theorem crossingStepSys_strictAcyclic (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) :
    StrictAcyclic (crossingStepSys σ Q K) := by
  have hlt : ∀ R₁ R₂ : Finset Q,
      Relation.TransGen (OneStep (crossingStepSys σ Q K)) R₁ R₂ → R₁.card < R₂.card := by
    intro R₁ R₂ h
    induction h with
    | single h1 =>
      obtain ⟨i, hi⟩ := h1
      have := crossingStepSys_step_card hi; omega
    | tail _ h2 ih =>
      obtain ⟨i, hi⟩ := h2
      have := crossingStepSys_step_card hi; omega
  exact fun x hx => lt_irrefl _ (hlt x.1 x.1 hx)

/-- **THEOREM (`ForwardDiamond` from `exchangeWhole` + unconstrained registration)**:
advancing crossing link `i` inserts a site from `i`'s feeder chain, which is disjoint from
link `j`'s feeder chain (`j ≠ i`), so `j` stays enabled and both orders insert the same two
sites into `R`. -/
theorem crossingStepSys_forwardDiamond (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) :
    ForwardDiamond (crossingStepSys σ Q K) := by
  intro R i j hij y₁ y₂ h1 h2
  obtain ⟨x₁, hx₁, rfl⟩ := crossingStepSys_step_eq_some_iff.mp h1
  obtain ⟨x₂, hx₂, rfl⟩ := crossingStepSys_step_eq_some_iff.mp h2
  have hne : kindOf K i ≠ kindOf K j := fun h => hij (kindOf_injective K h)
  have hnj : nextSite σ Q (kindOf K j) (insert x₁ R.1) = some x₂ := by
    rw [nextSite_insert_of_ne σ Q hne R.1 (nextSite_mem_feeder σ Q _ R.1 hx₁), hx₂]
  have hni : nextSite σ Q (kindOf K i) (insert x₂ R.1) = some x₁ := by
    rw [nextSite_insert_of_ne σ Q hne.symm R.1 (nextSite_mem_feeder σ Q _ R.1 hx₂), hx₁]
  refine ⟨insert x₂ (insert x₁ R.1), ?_, ?_⟩
  · exact crossingStepSys_step_eq_some_iff.mpr ⟨x₂, hnj, rfl⟩
  · exact crossingStepSys_step_eq_some_iff.mpr ⟨x₁, hni, Finset.insert_comm x₂ x₁ R.1⟩

/-- **THEOREM (`BackwardDiamond` from `exchangeWhole`)**: if link `j` fires after link `i`
(`i ≠ j`), link `j` was already enabled before link `i` with the exact same next site, and
both orders reach the same registered subset. -/
theorem crossingStepSys_backwardDiamond (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) :
    BackwardDiamond (crossingStepSys σ Q K) := by
  intro R i j hij y z h1 h2
  obtain ⟨x₁, hx₁, rfl⟩ := crossingStepSys_step_eq_some_iff.mp h1
  obtain ⟨x₂, hx₂, rfl⟩ := crossingStepSys_step_eq_some_iff.mp h2
  have hne : kindOf K i ≠ kindOf K j := fun h => hij (kindOf_injective K h)
  have hnj : nextSite σ Q (kindOf K j) R.1 = some x₂ := by
    rwa [nextSite_insert_of_ne σ Q hne R.1 (nextSite_mem_feeder σ Q _ R.1 hx₁)] at hx₂
  have hni : nextSite σ Q (kindOf K i) (insert x₂ R.1) = some x₁ := by
    rw [nextSite_insert_of_ne σ Q hne.symm R.1 (nextSite_mem_feeder σ Q _ R.1 hnj), hx₁]
  refine ⟨insert x₂ R.1, ?_, ?_⟩
  · exact crossingStepSys_step_eq_some_iff.mpr ⟨x₂, hnj, rfl⟩
  · exact crossingStepSys_step_eq_some_iff.mpr ⟨x₁, hni, Finset.insert_comm x₂ x₁ R.1⟩

/-- The first `r` sites of link `c`'s feeder chain inside `Q` (for `r ≤ exitDepth σ Q c`). -/
def feederPrefix (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) : ℕ → Finset Q
  | 0 => ∅
  | r + 1 =>
    if h : σ.symm^[r] c.1.1 ∈ Q then
      insert ⟨σ.symm^[r] c.1.1, h⟩ (feederPrefix σ Q c r)
    else
      feederPrefix σ Q c r

lemma mem_feederPrefix_iff (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q) :
    ∀ {r : ℕ}, r ≤ exitDepth σ Q c → ∀ x : Q,
      x ∈ feederPrefix σ Q c r ↔ ∃ j < r, x.1 = σ.symm^[j] c.1.1 := by
  intro r
  induction r with
  | zero => intro _ x; simp [feederPrefix]
  | succ r ih =>
    intro hr x
    have hmem : σ.symm^[r] c.1.1 ∈ Q := mem_box_of_lt_exitDepth σ Q c (by omega)
    simp only [feederPrefix, hmem, ↓reduceDIte, Finset.mem_insert, ih (by omega)]
    constructor
    · rintro (rfl | ⟨j, hj, hxj⟩)
      · exact ⟨r, Nat.lt_succ_self r, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
    · rintro ⟨j, hj, hxj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, hxj⟩
      · exact Or.inl (Subtype.ext hxj)

lemma nextIdx_feederPrefix (σ : Equiv.Perm ι) (Q : Finset ι) (c : Crossing σ Q)
    {r : ℕ} (hr : r ≤ exitDepth σ Q c) :
    nextIdx σ Q c (feederPrefix σ Q c r) = r := by
  apply le_antisymm
  · apply Nat.find_min'
    rintro ⟨h, hmem⟩
    obtain ⟨j, hj, heq⟩ := (mem_feederPrefix_iff σ Q c hr _).mp hmem
    rcases hr.lt_or_eq with hlt | rfl
    · have := (feeder_disjoint σ Q hlt (lt_trans hj hlt) heq).2
      omega
    · exact exitDepth_not_mem σ Q c h
  · by_contra hlt
    push Not at hlt
    have hspec := Nat.find_spec (exists_not_in_reg σ Q c (feederPrefix σ Q c r))
    have hmem : σ.symm^[nextIdx σ Q c (feederPrefix σ Q c r)] c.1.1 ∈ Q :=
      mem_box_of_lt_exitDepth σ Q c (lt_of_lt_of_le hlt hr)
    exact hspec ⟨hmem, (mem_feederPrefix_iff σ Q c hr _).mpr ⟨_, hlt, rfl⟩⟩

lemma stepPow_crossingStepSys_init (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) (i : Fin K.card) :
    ∀ r ≤ exitDepth σ Q (kindOf K i),
      stepPow (crossingStepSys σ Q K) i r ∅ = some (feederPrefix σ Q (kindOf K i) r) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hr' : r ≤ exitDepth σ Q (kindOf K i) := by omega
    rw [show r + 1 = r + 1 from rfl, stepPow_add, ih hr']
    simp only [Option.bind_some, stepPow]
    have hidx : nextIdx σ Q (kindOf K i) (feederPrefix σ Q (kindOf K i) r) = r :=
      nextIdx_feederPrefix σ Q (kindOf K i) hr'
    have hmem : σ.symm^[r] (kindOf K i).1.1 ∈ Q :=
      mem_box_of_lt_exitDepth σ Q (kindOf K i) (by omega)
    have hns : nextSite σ Q (kindOf K i) (feederPrefix σ Q (kindOf K i) r) =
        some ⟨σ.symm^[r] (kindOf K i).1.1, hmem⟩ := by
      unfold nextSite; dsimp only; rw [hidx]; simp [hmem]
    simp only [crossingStepSys, hns, Option.map_some, Option.bind_some]
    simp [feederPrefix, hmem]

/-- **THEOREM (Exact per-kind budget read off `σ`)**: the number of consecutive steps of kind `i`
available from `init = ∅` is `exitDepth σ Q (kindOf K i)`. -/
theorem crossingStepSys_rem_init (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) (i : Fin K.card) :
    rem (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K) i ⟨∅, .refl⟩ =
      exitDepth σ Q (kindOf K i) := by
  set c := kindOf K i
  set L := exitDepth σ Q c
  refine rem_eq_of_spec (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K) i ⟨∅, .refl⟩ ?_ ?_
  · rw [stepPow_crossingStepSys_init σ Q K i L le_rfl]; rfl
  · rw [stepPow_add, stepPow_crossingStepSys_init σ Q K i L le_rfl]
    simp only [Option.bind_some, stepPow, crossingStepSys]
    have hidx := nextIdx_feederPrefix σ Q c (le_refl L)
    have hout : σ.symm^[L] c.1.1 ∉ Q := exitDepth_not_mem σ Q c
    have hns : nextSite σ Q c (feederPrefix σ Q c L) = none := by
      unfold nextSite; dsimp only; rw [hidx]
      simp [hout]
    change ((nextSite σ Q c (feederPrefix σ Q c L)).map _).bind _ = none
    rw [hns]; rfl

/-- **MAIN DICTIONARY THEOREM**: for any exchange `σ : Equiv.Perm ι`, any finite box `Q`, and
any active crossing subset `K ⊆ Crossing σ Q` (in particular `crossingSet` for `descRecord`
and `unclosableSet` for a thrifty record), the reachable order of `crossingStepSys σ Q K` is
order-isomorphic to `ProdGrid (fun i => exitDepth σ Q (kindOf K i))`. -/
def crossingStepSys_orderIso_prodGrid (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) :
    letI := reachablePartialOrder (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K)
    Reachable (crossingStepSys σ Q K) ≃o ProdGrid (fun i => exitDepth σ Q (kindOf K i)) := by
  letI := reachablePartialOrder (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K)
  exact (commutingSteps_orderIso_prodGrid (crossingStepSys σ Q K)
      (crossingStepSys_strictAcyclic σ Q K)
      (crossingStepSys_forwardDiamond σ Q K)
      (crossingStepSys_backwardDiamond σ Q K)).trans
    (prodGridCast (funext (crossingStepSys_rem_init σ Q K)))

end CrossingStepSystem

/-! ## §3. Exact Match with `HorizonCollapse` (`descRecord`, `card_compat_exchange`) & Thrift -/

section HorizonMatch

variable {ι S : Type*} [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- The equivalence class (fiber) of box descriptions `m : Q → S` that agree with `m₀` off the
registered subset `R : Finset Q` (all sites in `R` have been irreversibly merged/erased). -/
def erasedFiber (Q : Finset ι) (R : Finset Q) (m₀ : Q → S) : Finset (Q → S) :=
  Finset.univ.filter fun m => ∀ i : Q, i ∉ R → m i = m₀ i

/-- **THEOREM**: erasing subset `R` merges exactly `|S| ^ R.card` descriptions. -/
theorem card_erasedFiber (Q : Finset ι) (R : Finset Q) (m₀ : Q → S) :
    (erasedFiber Q R m₀).card = Fintype.card S ^ R.card := by
  let ext : (R → S) → (Q → S) := fun f i => if h : i ∈ R then f ⟨i, h⟩ else m₀ i
  have hinj : Function.Injective ext := by
    intro f g h
    funext ⟨i, hi⟩
    have := congrFun h i
    simpa [ext, hi] using this
  have hset : erasedFiber Q R m₀ = (Finset.univ : Finset (R → S)).image ext := by
    ext m
    simp only [erasedFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hm
      refine ⟨fun i => m i.1, ?_⟩
      funext i
      by_cases hi : i ∈ R
      · simp [ext, hi]
      · simp [ext, hi, hm i hi]
    · rintro ⟨f, rfl⟩ i hi
      simp [ext, hi]
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe]

/-- The set of sites of `Q` whose content crosses out of `Q` at one exchange step. -/
def oneStepSubset (σ : Equiv.Perm ι) (Q : Finset ι) : Finset Q :=
  Finset.univ.filter fun i : Q => σ i.1 ∉ Q

theorem card_oneStepSubset (σ : Equiv.Perm ι) (Q : Finset ι) :
    (oneStepSubset σ Q).card = crossCount σ Q := by
  unfold oneStepSubset crossCount
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun c => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **THEOREM (Exact 1-step bridge to `HorizonCollapse`)**:
1. `oneStepSubset σ Q` is reachable from `∅` in `descStepSys σ Q` (by registering each crossing
   link once, in any order).
2. Its erased fiber cardinality equals `HorizonCollapse.card_compat_exchange`:
   `|erasedFiber Q (oneStepSubset σ Q) m₀| = |compatibleMem (exchangeWhole σ) (descRecord (restrict Q)) m₀ (k+1) o|`.
3. Its merged bits equal `HorizonCollapse.stepMergedBits_exchange`:
   `log₂ |erasedFiber| = stepMergedBits (exchangeWhole σ) (descRecord (restrict Q)) m₀ (k+1)`. -/
theorem oneStepSubset_matches_horizonCollapse [Nonempty S] (σ : Equiv.Perm ι) (Q : Finset ι)
    (m₀ o : Q → S) (k : ℕ) :
    Reach (descStepSys σ Q) ∅ (oneStepSubset σ Q) ∧
    (erasedFiber Q (oneStepSubset σ Q) m₀).card =
      (compatibleMem (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (ExchangeSpace.restrict Q)) m₀ (k + 1) o).card ∧
    Real.logb 2 (erasedFiber Q (oneStepSubset σ Q) m₀).card =
      stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (ExchangeSpace.restrict Q)) m₀ (k + 1) := by
  have hreach : Reach (descStepSys σ Q) ∅ (oneStepSubset σ Q) := by
    let K := crossingSet σ Q
    have hstep_all : ∀ (s : Finset (Fin K.card)),
        Reach (crossingStepSys σ Q K) ∅ (s.image fun i => (kindOf K i).1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.image_empty]
        exact Relation.ReflTransGen.refl
      | @insert a s ha ih =>
        rw [Finset.image_insert]
        refine ih.tail ⟨a, ?_⟩
        apply crossingStepSys_step_eq_some_iff.mpr
        refine ⟨(kindOf K a).1, ?_, rfl⟩
        have hnot : (kindOf K a).1 ∉ s.image (fun i => (kindOf K i).1) := by
          intro hmem
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
          have hka : kindOf K b = kindOf K a := Subtype.ext hba
          exact ha (kindOf_injective K hka ▸ hb)
        have hidx : nextIdx σ Q (kindOf K a) (s.image fun i => (kindOf K i).1) = 0 := by
          apply Nat.eq_zero_of_le_zero
          exact Nat.find_min' (exists_not_in_reg σ Q (kindOf K a) _)
            (fun ⟨_, hmem⟩ => hnot (by simpa using hmem))
        unfold nextSite; dsimp only; rw [hidx]
        simp
    have heq : (Finset.univ : Finset (Fin K.card)).image (fun i => (kindOf K i).1) =
        oneStepSubset σ Q := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, oneStepSubset, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩; exact (kindOf K i).2
      · intro hq
        let c : Crossing σ Q := ⟨q, hq⟩
        refine ⟨(kindEquiv K).symm ⟨c, Finset.mem_univ _⟩, ?_⟩
        simp [kindOf, c]
    rw [← heq]
    exact hstep_all Finset.univ
  have hcard : (erasedFiber Q (oneStepSubset σ Q) m₀).card =
      (compatibleMem (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (ExchangeSpace.restrict Q)) m₀ (k + 1) o).card := by
    rw [card_erasedFiber, card_oneStepSubset, card_compat_exchange]
  have hbits : Real.logb 2 (erasedFiber Q (oneStepSubset σ Q) m₀).card =
      stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole
        (descRecord (ExchangeSpace.restrict Q)) m₀ (k + 1) := by
    rw [card_erasedFiber, card_oneStepSubset, stepMergedBits_exchange, Nat.cast_pow,
      Real.logb_pow]
  exact ⟨hreach, hcard, hbits⟩

/-- **Local two-way boundary swap**: swaps `(0, …, 0) ∈ box (d + 1) N` with `(-1, 0, …, 0) ∉ box`,
fixing all other sites. Witness that **thrift** (`unclosableSet` vs `crossingSet`) genuinely
filters out closable 2-way crossings (`k = 0` vs `crossCount = 1`). -/
def boundarySwap (d : ℕ) : Equiv.Perm (Fin (d + 1) → ℤ) :=
  Equiv.swap (0 : Fin (d + 1) → ℤ) (-e0 d)

theorem boundarySwap_local (d : ℕ) : Local (boundarySwap d) := by
  intro x j
  unfold boundarySwap
  by_cases hx0 : x = 0
  · subst hx0
    rw [Equiv.swap_apply_left]
    simp only [Pi.neg_apply, Pi.zero_apply, sub_zero, abs_neg, e0]
    by_cases hj : j = 0 <;> simp [hj]
  · by_cases hx1 : x = -e0 d
    · subst hx1
      rw [Equiv.swap_apply_right]
      simp only [Pi.zero_apply, Pi.neg_apply, zero_sub, neg_neg, e0]
      by_cases hj : j = 0 <;> simp [hj]
    · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      simp

theorem boundarySwap_involutive (d : ℕ) (x : Fin (d + 1) → ℤ) :
    (boundarySwap d)^[2] x = x := by
  change Equiv.swap (0 : Fin (d + 1) → ℤ) (-e0 d)
    (Equiv.swap (0 : Fin (d + 1) → ℤ) (-e0 d) x) = x
  exact Equiv.swap_apply_self _ _ x

theorem boundarySwap_crossCount (d N : ℕ) (hN : 1 ≤ N) :
    crossCount (boundarySwap d) (box (d + 1) N) = 1 := by
  rw [crossCount_eq]
  have hset : ((box (d + 1) N).filter fun x => boundarySwap d x ∉ box (d + 1) N) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hout⟩
      by_contra hx0
      apply hout
      by_cases hx1 : x = -e0 d
      · exfalso
        have h0 := (Fintype.mem_piFinset.mp hx 0)
        simp only [Finset.mem_Ico, hx1, Pi.neg_apply, e0, Pi.single_eq_same] at h0
        omega
      · rw [boundarySwap, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
        exact hx
    · rintro rfl
      refine ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨le_rfl, by simp; omega⟩,
        fun hin => ?_⟩
      have h0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin 0)
      simp only [boundarySwap, Equiv.swap_apply_left, Pi.neg_apply, e0, Pi.single_eq_same] at h0
      omega
  rw [hset, Finset.card_singleton]

theorem boundarySwap_unclosable_empty (d N : ℕ) :
    unclosableSet (boundarySwap d) (box (d + 1) N) = ∅ := by
  ext c
  simp only [unclosableSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro h
  have h2 := h 2 (by omega)
  rw [boundarySwap_involutive] at h2
  exact h2 c.1.2

omit [DecidableEq S] in
theorem boundarySwap_buffer_count_zero [Nonempty S] (d N : ℕ)
    (m₀ : (box (d + 1) N → S) × (box (d + 1) N → S)) (t : ℕ) :
    (cutCount (exchangeWhole (S := S) (boundarySwap d)).toForwardWhole
      (buffer (ExchangeSpace.restrict (box (d + 1) N))) m₀).count t = 0 := by
  refine twoWay_buffer_count_zero _ (fun w => ?_) _ m₀ t
  funext x
  change w ((boundarySwap d).symm ((boundarySwap d).symm x)) = w x
  have hsym : (boundarySwap d).symm = boundarySwap d := Equiv.symm_swap _ _
  rw [hsym]
  exact congrArg w (boundarySwap_involutive d x)

end HorizonMatch

/-! ## §4. Exchange Locality (`Local σ`) ⇒ Boundary-Link Map & Area Bound (Checks (a) & (b)) -/

section LatticeBoundary

/-- The boundary layer of the box `[0, N)^D`: sites in `box D N` not in `interior D N`. -/
def boundary (D N : ℕ) : Finset (Fin D → ℤ) :=
  box D N \ interior D N

theorem card_boundary (D N : ℕ) : (boundary D N).card = N ^ D - (N - 2) ^ D := by
  rw [boundary, Finset.card_sdiff_of_subset (interior_subset D N), card_box, card_interior]

theorem card_boundary_le_area {d N : ℕ} (hN : 2 ≤ N) :
    (boundary (d + 1) N).card ≤ 2 * (d + 1) * N ^ d := by
  rw [card_boundary]
  have hl := pow_succ_le_layer (N - 2) 2 d
  rw [show N - 2 + 2 = N by omega] at hl
  have := Nat.sub_le_of_le_add (by linarith [hl] : N ^ (d + 1) ≤ (d + 1) * N ^ d * 2 +
    (N - 2) ^ (d + 1))
  linarith

/-- Predicate: every crossing link of `σ` out of `box (d + 1) N` lies in the boundary layer
`boundary (d + 1) N` (i.e., the boundary-link map captures 100% of crossings). -/
def CrossingsInBoundary {d : ℕ} (σ : Equiv.Perm (Fin (d + 1) → ℤ)) (N : ℕ) : Prop :=
  ∀ c : Crossing σ (box (d + 1) N), c.1.1 ∈ boundary (d + 1) N

/-- Predicate: every unclosable crossing link lies in the boundary layer. -/
def UnclosableInBoundary {d : ℕ} (σ : Equiv.Perm (Fin (d + 1) → ℤ)) (N : ℕ) : Prop :=
  ∀ c ∈ unclosableSet σ (box (d + 1) N), c.1.1 ∈ boundary (d + 1) N

/-- **THEOREM (What `Local σ` actually proves)**: exchange locality guarantees that every
crossing link (and hence every thrifty kind) lies in `boundary (d + 1) N`, and bounds the
chain count `k` by the box area `2 (d + 1) N^d`. -/
theorem local_crossingsInBoundary {d N : ℕ} {σ : Equiv.Perm (Fin (d + 1) → ℤ)}
    (hσ : Local σ) : CrossingsInBoundary σ N ∧ UnclosableInBoundary σ N := by
  have h1 : CrossingsInBoundary σ N := fun c =>
    Finset.mem_sdiff.mpr ⟨c.1.2, fun hint => c.2 (local_interior_stays hσ hint)⟩
  exact ⟨h1, fun c _ => h1 c⟩

theorem local_chainCount_le_area {d N : ℕ} (hN : 2 ≤ N) {σ : Equiv.Perm (Fin (d + 1) → ℤ)}
    (hσ : Local σ) :
    (unclosableSet σ (box (d + 1) N)).card ≤ crossCount σ (box (d + 1) N) ∧
    crossCount σ (box (d + 1) N) ≤ 2 * (d + 1) * N ^ d :=
  ⟨card_unclosableSet_le σ (box (d + 1) N), crossCount_le_area hN hσ⟩

/-! ### Exact computation on `HorizonCollapse.conveyor d` -/

lemma conveyor_symm_apply (d : ℕ) (x : Fin (d + 1) → ℤ) :
    (conveyor d).symm x = x + e0 d :=
  (conveyor d).symm_apply_eq.mpr (by ext j; simp [conveyor, e0])

lemma conveyor_iterate_apply (d n : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    (conveyor d)^[n] x j = if j = 0 then x 0 - n else x j := by
  induction n generalizing x with
  | zero => by_cases hj : j = 0 <;> simp [hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [conveyor, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, e0]
    by_cases hj : j = 0
    · subst hj; simp; omega
    · simp [hj]

lemma conveyor_symm_iterate_apply (d n : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    (conveyor d).symm^[n] x j = if j = 0 then x 0 + n else x j := by
  induction n generalizing x with
  | zero => by_cases hj : j = 0 <;> simp [hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, conveyor_symm_apply]
    simp only [Pi.add_apply, e0]
    by_cases hj : j = 0
    · subst hj; simp; omega
    · simp [hj]

lemma conveyor_crossing_coord0 {d N : ℕ} (c : Crossing (conveyor d) (box (d + 1) N)) :
    c.1.1 0 = 0 := by
  have hx := Fintype.mem_piFinset.mp c.1.2
  by_contra h0
  apply c.2
  refine Fintype.mem_piFinset.mpr fun j => ?_
  have hj := Finset.mem_Ico.mp (hx j)
  simp only [conveyor, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, e0, Finset.mem_Ico]
  by_cases hj0 : j = 0
  · subst hj0; simp only [Pi.single_eq_same]; omega
  · simp [hj0, hj.1, hj.2]

theorem conveyor_unclosableSet_eq (d N : ℕ) :
    unclosableSet (conveyor d) (box (d + 1) N) = crossingSet (conveyor d) (box (d + 1) N) := by
  ext c
  simp only [unclosableSet, crossingSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro n hn hin
  have h0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin 0)
  rw [conveyor_iterate_apply] at h0
  simp only [↓reduceIte, conveyor_crossing_coord0 c] at h0
  omega

theorem conveyor_exitDepth (d N : ℕ) (hN : 1 ≤ N)
    (c : Crossing (conveyor d) (box (d + 1) N)) :
    exitDepth (conveyor d) (box (d + 1) N) c = N := by
  have hx := Fintype.mem_piFinset.mp c.1.2
  have hc0 := conveyor_crossing_coord0 c
  refine exitDepth_eq_of_spec (conveyor d) (box (d + 1) N) c hN ?_ ?_
  · intro r hr
    refine Fintype.mem_piFinset.mpr fun j => ?_
    rw [conveyor_symm_iterate_apply]
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, hc0, zero_add, Finset.mem_Ico]; omega
    · simp only [hj, ↓reduceIte]; exact hx j
  · intro hin
    have h0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin 0)
    rw [conveyor_symm_iterate_apply] at h0
    simp only [↓reduceIte, hc0] at h0
    omega

/-- **THEOREM (Conveyor dictionary — Required Check (b))**:
For `conveyor d` on `box (d + 1) N` (`N ≥ 1`):
* `Local (conveyor d)` holds and all crossings lie in `boundary (d + 1) N`.
* The thrifty chain count is `k = N ^ d` (exact **face area**, growing with `N` — NOT `d + 1`).
* Every chain has equal budget `exitDepth = N`, so the reachable order is the equal-chain grid
  `ProdGrid (fun _ : Fin (N ^ d) => N)` (total registrations `N^d · N = N^(d+1)`, matching
  `HorizonCollapse.conveyor_crossing_time`). -/
theorem conveyor_dictionary (d N : ℕ) (hN : 1 ≤ N) :
    Local (conveyor d) ∧
    CrossingsInBoundary (conveyor d) N ∧
    (unclosableSet (conveyor d) (box (d + 1) N)).card = N ^ d ∧
    (∀ c : Crossing (conveyor d) (box (d + 1) N),
      exitDepth (conveyor d) (box (d + 1) N) c = N) ∧
    (∑ i : Fin (unclosableSet (conveyor d) (box (d + 1) N)).card,
      exitDepth (conveyor d) (box (d + 1) N) (kindOf _ i)) = N ^ (d + 1) := by
  have hloc := conveyor_local d
  have hcard : (unclosableSet (conveyor d) (box (d + 1) N)).card = N ^ d := by
    rw [conveyor_unclosableSet_eq, card_crossingSet, crossCount_conveyor d N hN]
  refine ⟨hloc, (local_crossingsInBoundary hloc).1, hcard, conveyor_exitDepth d N hN, ?_⟩
  simp only [conveyor_exitDepth d N hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hcard]
  ring

/-! ## §5. Required Check (a): Non-Local `jump d N` -/

lemma jump_symm_apply (d N : ℕ) (x : Fin (d + 1) → ℤ) :
    (jump d N).symm x = x + (N : ℤ) • e0 d :=
  (jump d N).symm_apply_eq.mpr (by ext j; simp [jump, e0])

lemma jump_iterate_apply (d N n : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    (jump d N)^[n] x j = if j = 0 then x 0 - n * N else x j := by
  induction n generalizing x with
  | zero => by_cases hj : j = 0 <;> simp [hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [jump, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, e0,
      smul_eq_mul]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]

lemma jump_symm_iterate_apply (d N n : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    (jump d N).symm^[n] x j = if j = 0 then x 0 + n * N else x j := by
  induction n generalizing x with
  | zero => by_cases hj : j = 0 <;> simp [hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, jump_symm_apply]
    simp only [Pi.add_apply, Pi.smul_apply, e0, smul_eq_mul]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]

/-- `jump d N` violates `Local` for every `N ≥ 2`. -/
theorem jump_not_local (d N : ℕ) (hN : 2 ≤ N) : ¬ Local (jump d N) := by
  intro hloc
  have h := hloc 0 0
  simp only [jump, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, e0,
    Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply, sub_zero, zero_add, abs_neg] at h
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)] at h
  omega

theorem jump_unclosableSet_eq (d N : ℕ) :
    unclosableSet (jump d N) (box (d + 1) N) = crossingSet (jump d N) (box (d + 1) N) := by
  ext c
  simp only [unclosableSet, crossingSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro n hn hin
  have hx0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp c.1.2 0)
  have h0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin 0)
  rw [jump_iterate_apply] at h0
  simp only [↓reduceIte] at h0
  have hmul : (N : ℤ) ≤ (n : ℤ) * (N : ℤ) := by
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  omega

theorem jump_exitDepth (d N : ℕ) (c : Crossing (jump d N) (box (d + 1) N)) :
    exitDepth (jump d N) (box (d + 1) N) c = 1 := by
  refine exitDepth_eq_of_spec (jump d N) (box (d + 1) N) c le_rfl ?_ ?_
  · intro r hr
    have hr0 : r = 0 := by omega
    subst hr0; simp
  · intro hin
    have hx0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp c.1.2 0)
    have h0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin 0)
    rw [jump_symm_iterate_apply] at h0
    simp only [↓reduceIte, Nat.cast_one, one_mul] at h0
    omega

/-- **THEOREM (Check (a), Part 1 — `jump` FAILS the boundary-link map)**:
For every `N ≥ 3`, the interior site `(1, …, 1)` is an unclosable crossing of `jump d N`, so
`CrossingsInBoundary` and `UnclosableInBoundary` both fail, and the boundary layer has
strictly fewer sites than `crossCount (jump d N) (box (d + 1) N) = N^(d+1)` (missing all
`(N - 2)^(d+1) ≥ 1` interior crossings). -/
theorem jump_fails_boundaryMap (d N : ℕ) (hN : 3 ≤ N) :
    ¬ Local (jump d N) ∧
    ¬ CrossingsInBoundary (jump d N) N ∧
    ¬ UnclosableInBoundary (jump d N) N ∧
    (boundary (d + 1) N).card < crossCount (jump d N) (box (d + 1) N) := by
  let center : Fin (d + 1) → ℤ := fun _ => 1
  have hcenter_int : center ∈ interior (d + 1) N :=
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_Ico.mpr ⟨le_rfl, by simp only [center]; omega⟩
  have hcenter_box : center ∈ box (d + 1) N := interior_subset (d + 1) N hcenter_int
  have hcenter_out : jump d N center ∉ box (d + 1) N := by
    intro hin
    have h0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hin 0)
    simp only [jump, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, e0,
      Pi.single_eq_same, smul_eq_mul, mul_one, center] at h0
    omega
  let c : Crossing (jump d N) (box (d + 1) N) := ⟨⟨center, hcenter_box⟩, hcenter_out⟩
  have hc_not_bdry : c.1.1 ∉ boundary (d + 1) N := by
    intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 hcenter_int
  have hc_uncl : c ∈ unclosableSet (jump d N) (box (d + 1) N) := by
    rw [jump_unclosableSet_eq]; exact Finset.mem_univ _
  have hlt : (boundary (d + 1) N).card < crossCount (jump d N) (box (d + 1) N) := by
    rw [card_boundary, crossCount_jump]
    have hpos : 0 < (N - 2) ^ (d + 1) := pow_pos (by omega) _
    have hle : (N - 2) ^ (d + 1) ≤ N ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    omega
  exact ⟨jump_not_local d N (by omega),
    fun h => hc_not_bdry (h c),
    fun h => hc_not_bdry (h c hc_uncl),
    hlt⟩

/-- **THEOREM (Check (a), Part 2 — WHY `jump` still satisfies `ForwardDiamond` on unrestricted
crossings)**:
Because `jump d N` is still an `Equiv.Perm` (bijective sitewise exchange in `exchangeWhole`)
and there is no shared cross-link budget cap, its unrestricted step system STILL satisfies
`StrictAcyclic`, `ForwardDiamond`, and `BackwardDiamond`, yielding `k = N^(d+1)` (volume)
chains of length `1`. Thus `Local σ` is NOT what proves `ForwardDiamond`! -/
theorem jump_unrestricted_satisfies_diamonds (d N : ℕ) :
    StrictAcyclic (thriftyStepSys (jump d N) (box (d + 1) N)) ∧
    ForwardDiamond (thriftyStepSys (jump d N) (box (d + 1) N)) ∧
    BackwardDiamond (thriftyStepSys (jump d N) (box (d + 1) N)) ∧
    (unclosableSet (jump d N) (box (d + 1) N)).card = N ^ (d + 1) ∧
    (∀ c : Crossing (jump d N) (box (d + 1) N),
      exitDepth (jump d N) (box (d + 1) N) c = 1) := by
  refine ⟨crossingStepSys_strictAcyclic _ _ _,
    crossingStepSys_forwardDiamond _ _ _,
    crossingStepSys_backwardDiamond _ _ _, ?_, jump_exitDepth d N⟩
  rw [jump_unclosableSet_eq, card_crossingSet, crossCount_jump]

end LatticeBoundary

/-! ## §6. Isolating the Real Hypotheses: `Local σ` Does NOT Imply `ForwardDiamond` -/

section SeparationWitnesses

variable {ι : Type*} [DecidableEq ι]

/-- **Globally budget-capped step system**: identical to `crossingStepSys σ Q K`, except all
links share a single global registration ceiling `R.card < B`. -/
def cappedStepSys (σ : Equiv.Perm ι) (Q : Finset ι) (K : Finset (Crossing σ Q)) (B : ℕ) :
    StepSystem (Finset Q) K.card where
  init := ∅
  step i R :=
    if R.card < B then
      (nextSite σ Q (kindOf K i) R).map (fun x => insert x R)
    else
      none

lemma cappedStepSys_step_eq_some_iff {σ : Equiv.Perm ι} {Q : Finset ι}
    {K : Finset (Crossing σ Q)} {B : ℕ} {i : Fin K.card} {R R' : Finset Q} :
    (cappedStepSys σ Q K B).step i R = some R' ↔
      R.card < B ∧ (crossingStepSys σ Q K).step i R = some R' := by
  unfold cappedStepSys
  by_cases hlt : R.card < B
  · simp [hlt, crossingStepSys]
  · simp [hlt]

theorem cappedStepSys_strictAcyclic (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) (B : ℕ) :
    StrictAcyclic (cappedStepSys σ Q K B) := by
  have hlt : ∀ R₁ R₂ : Finset Q,
      Relation.TransGen (OneStep (cappedStepSys σ Q K B)) R₁ R₂ → R₁.card < R₂.card := by
    intro R₁ R₂ h
    induction h with
    | single h1 =>
      obtain ⟨i, hi⟩ := h1
      have := crossingStepSys_step_card (cappedStepSys_step_eq_some_iff.mp hi).2; omega
    | tail _ h2 ih =>
      obtain ⟨i, hi⟩ := h2
      have := crossingStepSys_step_card (cappedStepSys_step_eq_some_iff.mp hi).2; omega
  exact fun x hx => lt_irrefl _ (hlt x.1 x.1 hx)

/-- Even with a global shared ceiling `B`, `BackwardDiamond` STILL holds! (Only `ForwardDiamond`
breaks under a shared global ceiling.) -/
theorem cappedStepSys_backwardDiamond (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) (B : ℕ) :
    BackwardDiamond (cappedStepSys σ Q K B) := by
  have hreach_uncap : ∀ {A : Finset Q},
      Reach (cappedStepSys σ Q K B) ∅ A → Reach (crossingStepSys σ Q K) ∅ A := by
    intro A h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨a, ha⟩ := hbc
      exact ih.tail ⟨a, (cappedStepSys_step_eq_some_iff.mp ha).2⟩
  intro R i j hij y z h1 h2
  obtain ⟨hR, h1'⟩ := cappedStepSys_step_eq_some_iff.mp h1
  obtain ⟨hy, h2'⟩ := cappedStepSys_step_eq_some_iff.mp h2
  obtain ⟨y', hxy', hy'z⟩ :=
    crossingStepSys_backwardDiamond σ Q K ⟨R.1, hreach_uncap R.2⟩ i j hij y z h1' h2'
  have hy_card : y.card = R.1.card + 1 := crossingStepSys_step_card h1'
  have hy'_card : y'.card = R.1.card + 1 := crossingStepSys_step_card hxy'
  refine ⟨y', cappedStepSys_step_eq_some_iff.mpr ⟨hR, hxy'⟩,
    cappedStepSys_step_eq_some_iff.mpr ⟨by omega, hy'z⟩⟩

lemma reach_capped_iff (σ : Equiv.Perm ι) (Q : Finset ι) (K : Finset (Crossing σ Q)) (B : ℕ)
    (R₁ R₂ : Finset Q) (h2 : R₂.card ≤ B) :
    Reach (cappedStepSys σ Q K B) R₁ R₂ ↔ Reach (crossingStepSys σ Q K) R₁ R₂ := by
  constructor
  · intro h
    clear h2
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨a, ha⟩ := hbc
      exact ih.tail ⟨a, (cappedStepSys_step_eq_some_iff.mp ha).2⟩
  · intro h
    revert h2
    induction h with
    | refl => intro _; exact .refl
    | @tail b c hab hbc ih =>
      intro hc_le
      obtain ⟨a, ha⟩ := hbc
      have hc : c.card = b.card + 1 := crossingStepSys_step_card ha
      have hb_le : b.card ≤ B := by omega
      have hb_lt : b.card < B := by omega
      exact (ih hb_le).tail ⟨a, cappedStepSys_step_eq_some_iff.mpr ⟨hb_lt, ha⟩⟩

lemma card_le_of_reach_capped (σ : Equiv.Perm ι) (Q : Finset ι) (K : Finset (Crossing σ Q))
    (B : ℕ) {R : Finset Q} (h : Reach (cappedStepSys σ Q K B) ∅ R) : R.card ≤ B := by
  induction h with
  | refl => simp
  | @tail b c _ hbc _ =>
    obtain ⟨a, ha⟩ := hbc
    obtain ⟨hb, ha'⟩ := cappedStepSys_step_eq_some_iff.mp ha
    have := crossingStepSys_step_card ha'
    omega

/-- In `crossingStepSys`, the number of registered sites `R.card` equals the coordinate sum
`prodRank` under `crossingStepSys_orderIso_prodGrid`. -/
lemma card_eq_prodRank_of_crossingStepSys (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) (R : Reachable (crossingStepSys σ Q K)) :
    R.1.card = prodRank (crossingStepSys_orderIso_prodGrid σ Q K R) := by
  have hexec_card : ∀ (w : List (Fin K.card)) (A B : Finset Q),
      exec (crossingStepSys σ Q K) w A = some B → B.card = A.card + w.length := by
    intro w
    induction w with
    | nil =>
      intro A B h
      simp only [exec, Option.some.injEq] at h
      subst h; simp
    | cons a ws ih =>
      intro A B h
      simp only [exec] at h
      cases hA : (crossingStepSys σ Q K).step a A with
      | none => rw [hA] at h; simp at h
      | some A₁ =>
        rw [hA, Option.bind_some] at h
        have h1 := crossingStepSys_step_card hA
        have h2 := ih A₁ B h
        simp only [List.length_cons]; omega
  obtain ⟨w, hw⟩ := exists_exec_of_reach R.2
  have hcard : R.1.card = w.length := by
    have := hexec_card w ∅ R.1 hw
    simpa using this
  have hsum : prodRank (crossingStepSys_orderIso_prodGrid σ Q K R) = w.length := by
    have hrem : ∀ i : Fin K.card,
        ((crossingStepSys_orderIso_prodGrid σ Q K R) i : ℕ) = w.count i := by
      intro i
      have h1 := rem_exec (crossingStepSys σ Q K)
        (crossingStepSys_strictAcyclic σ Q K)
        (crossingStepSys_forwardDiamond σ Q K)
        (crossingStepSys_backwardDiamond σ Q K)
        w ⟨∅, .refl⟩ R.1 hw i
      have hcx : rem (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K) i
          ⟨R.1, (Relation.ReflTransGen.refl).trans (reach_of_exec_eq_some hw)⟩ =
          rem (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K) i R :=
        rem_congr _ _ i rfl
      have hval : ((crossingStepSys_orderIso_prodGrid σ Q K R) i : ℕ) =
          rem (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K) i ⟨∅, .refl⟩ -
            rem (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K) i R := rfl
      rw [hval]
      omega
    unfold prodRank
    simp_rw [hrem]
    clear hrem hcard hw hexec_card
    induction w with
    | nil => simp
    | cons a ws ih =>
      simp only [List.count_cons, List.length_cons]
      rw [Finset.sum_add_distrib, ih]
      have h1 : (∑ x : Fin K.card, if (a == x) = true then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [beq_eq_false_iff_ne.mpr hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      omega
  omega

/-- **General capped order isomorphism**: imposing a global budget cap `B` on
`crossingStepSys σ Q K` cuts the product grid down to the rank-bounded simplex
`{c : ProdGrid (exitDepth ∘ kindOf K) // prodRank c ≤ B}`. -/
def cappedStepSys_orderIso_truncProdGrid (σ : Equiv.Perm ι) (Q : Finset ι)
    (K : Finset (Crossing σ Q)) (B : ℕ) :
    letI := reachablePartialOrder (cappedStepSys σ Q K B) (cappedStepSys_strictAcyclic σ Q K B)
    Reachable (cappedStepSys σ Q K B) ≃o
      {c : ProdGrid (fun i => exitDepth σ Q (kindOf K i)) // prodRank c ≤ B} := by
  letI pCap := reachablePartialOrder (cappedStepSys σ Q K B) (cappedStepSys_strictAcyclic σ Q K B)
  letI pUncap := reachablePartialOrder (crossingStepSys σ Q K) (crossingStepSys_strictAcyclic σ Q K)
  let e := crossingStepSys_orderIso_prodGrid σ Q K
  let toUncap : Reachable (cappedStepSys σ Q K B) → Reachable (crossingStepSys σ Q K) :=
    fun R => ⟨R.1, (reach_capped_iff σ Q K B ∅ R.1 (card_le_of_reach_capped σ Q K B R.2)).mp R.2⟩
  refine
    { toFun := fun R =>
        ⟨e (toUncap R), by
          rw [← card_eq_prodRank_of_crossingStepSys σ Q K (toUncap R)]
          exact card_le_of_reach_capped σ Q K B R.2⟩
      invFun := fun c =>
        let R' := e.symm c.1
        have hle : R'.1.card ≤ B := by
          rw [card_eq_prodRank_of_crossingStepSys σ Q K R']
          simpa [R', e] using c.2
        ⟨R'.1, (reach_capped_iff σ Q K B ∅ R'.1 hle).mpr R'.2⟩
      left_inv := fun R => by
        dsimp only
        exact Subtype.ext
          (congrArg (fun x : Reachable (crossingStepSys σ Q K) => x.1) (e.symm_apply_apply (toUncap R)))
      right_inv := fun c => by
        dsimp only
        exact Subtype.ext (e.apply_symm_apply c.1)
      map_rel_iff' := by
        intro R₁ R₂
        have h2 := card_le_of_reach_capped σ Q K B R₂.2
        change e (toUncap R₁) ≤ e (toUncap R₂) ↔ Reach (cappedStepSys σ Q K B) R₁.1 R₂.1
        rw [@OrderIso.le_iff_le _ _ pUncap.toLE _ e (toUncap R₁) (toUncap R₂)]
        exact (reach_capped_iff σ Q K B R₁.1 R₂.1 h2).symm }

/-- `Tri2` (from `OrderDimProduct.lean`): the 6-element coupled-ceiling triangle
`{(a, b) ∈ Fin 3 × Fin 3 | a + b ≤ 2}`. -/
abbrev Tri2 := {p : Fin 3 × Fin 3 // (p.1 : ℕ) + (p.2 : ℕ) ≤ 2}

theorem Tri2_card : (univ : Finset Tri2).card = 6 := by decide

lemma prodGrid_card_six_height_ge_four {k : ℕ} {m : Fin k → ℕ}
    (hcard : (univ : Finset (ProdGrid m)).card = 6) :
    4 ≤ height (univ : Finset (ProdGrid m)) := by
  have hprod : ∏ i : Fin k, (m i + 1) = 6 := by rwa [card_prodGrid] at hcard
  have hsum : 3 ≤ ∑ i : Fin k, m i := by
    by_contra hlt
    push Not at hlt
    have hbound : ∀ (s : Finset (Fin k)), ∏ i ∈ s, (m i + 1) ≤ 2 ^ (∑ i ∈ s, m i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        have h1 : m a + 1 ≤ 2 ^ m a := by
          clear ih ha hlt hprod
          induction m a with
          | zero => simp
          | succ n ihn => rw [pow_succ]; omega
        exact Nat.mul_le_mul h1 ih
    have h6 := hbound Finset.univ
    rw [hprod] at h6
    have : 2 ^ (∑ i : Fin k, m i) ≤ 4 := by
      have : ∑ i : Fin k, m i ≤ 2 := by omega
      exact (Nat.pow_le_pow_right (by omega : 0 < 2) this).trans (by decide)
    omega
  -- Build a chain of length `(∑ i, m i) + 1 ≥ 4` by filling one coordinate at a time
  let pref : ℕ → ProdGrid m := fun t i =>
    let before := ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < i.1), m j
    ⟨min (m i) (t - before), Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hmono : Monotone pref := fun a b hab i =>
    Fin.le_def.mpr (min_le_min_left _ (Nat.sub_le_sub_right hab _))
  have hrank : ∀ t ≤ ∑ i : Fin k, m i, prodRank (pref t) = t := by
    intro t ht
    have haux : ∀ n (hn : n ≤ k),
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < n), (pref t i : ℕ) =
          min t (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < n), m i) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        let i₀ : Fin k := ⟨n, hn⟩
        have hsplit : Finset.univ.filter (fun i : Fin k => i.1 < n + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin k => i.1 < n)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀]
          constructor
          · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt)
            · simp
            · omega
        have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin k => i.1 < n) := by simp [i₀]
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (by omega)]
        change min (m i₀) (t - ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < n), m j) +
            min t (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < n), m j) =
          min t (m i₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < n), m j)
        generalize ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < n), m j = B
        omega
    have hfull : Finset.univ.filter (fun i : Fin k => i.1 < k) = Finset.univ := by
      ext i; simp
    have := haux k le_rfl
    rw [hfull] at this
    unfold prodRank
    rw [this, min_eq_left ht]
  let C := (Finset.range ((∑ i : Fin k, m i) + 1)).image pref
  have hC_mem : C ∈ chainSet (univ : Finset (ProdGrid m)) := by
    rw [mem_chainSet_iff]
    refine ⟨subset_univ _, fun x hx y hy _ => ?_⟩
    simp only [C, coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    rcases le_total a b with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono h)
  have hC_card : C.card = (∑ i : Fin k, m i) + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h := congrArg prodRank hab
    rw [hrank a (by omega), hrank b (by omega)] at h
    exact h
  calc 4 ≤ (∑ i : Fin k, m i) + 1 := by omega
    _ = C.card := hC_card.symm
    _ ≤ height (univ : Finset (ProdGrid m)) := Finset.le_sup (f := (·.card)) hC_mem

theorem Tri2_height : height (univ : Finset Tri2) = 3 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro c hc
    rw [mem_chainSet_iff] at hc
    let r : Tri2 → ℕ := fun x => (x.1.1 : ℕ) + (x.1.2 : ℕ)
    have hr_lt : ∀ x y : Tri2, x < y → r x < r y := by
      intro x y h
      obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
      obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hle
      have h1' : (x.1.1 : ℕ) ≤ y.1.1 := Fin.le_def.mp h1
      have h2' : (x.1.2 : ℕ) ≤ y.1.2 := Fin.le_def.mp h2
      have hnv : x.1 ≠ y.1 := fun heq => hne (Subtype.ext heq)
      have hneq : (x.1.1 : ℕ) ≠ y.1.1 ∨ (x.1.2 : ℕ) ≠ y.1.2 := by
        by_contra hall; push Not at hall
        exact hnv (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
      simp only [r]; omega
    have hinj : Set.InjOn r (c : Set Tri2) := by
      intro x hx y hy hxy
      by_contra hne
      rcases hc.2.total hx hy with h | h
      · exact (hr_lt x y (lt_of_le_of_ne h hne)).ne hxy
      · exact (hr_lt y x (lt_of_le_of_ne h (Ne.symm hne))).ne hxy.symm
    calc c.card = (c.image r).card := (card_image_of_injOn hinj).symm
      _ ≤ (range 3).card := by
          apply card_le_card
          intro t ht
          simp only [mem_image] at ht
          obtain ⟨x, _, rfl⟩ := ht
          simp only [mem_range, r]; have := x.2; omega
      _ = 3 := card_range 3
  · let p0 : Tri2 := ⟨(0, 0), by decide⟩
    let p1 : Tri2 := ⟨(1, 0), by decide⟩
    let p2 : Tri2 := ⟨(2, 0), by decide⟩
    let c : Finset Tri2 := {p0, p1, p2}
    have hc : c ∈ chainSet (univ : Finset Tri2) := by
      rw [mem_chainSet_iff]
      refine ⟨subset_univ _, ?_⟩
      intro x hx y hy _
      simp only [c, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact Or.inl (by decide) | exact Or.inr (by decide)
    have hcard : c.card = 3 := by decide
    exact le_trans (le_of_eq hcard.symm) (Finset.le_sup (f := (·.card)) hc)

lemma height_orderIso_le {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α] [PartialOrder β]
    (f : α ≃o β) :
    height (univ : Finset α) ≤ height (univ : Finset β) := by
  apply Finset.sup_le
  intro c hc
  rw [mem_chainSet_iff] at hc
  have himg : c.image f ∈ chainSet (univ : Finset β) := by
    rw [mem_chainSet_iff]
    refine ⟨subset_univ _, ?_⟩
    intro x hx y hy hne
    simp only [coe_image, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hne (by rw [h])
    rcases hc.2 ha hb hab with h | h
    · exact Or.inl (f.monotone h)
    · exact Or.inr (f.monotone h)
  have hcard : (c.image f).card = c.card := card_image_of_injective c f.injective
  rw [← hcard]
  exact Finset.le_sup (f := (·.card)) himg

lemma height_orderIso {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) :
    height (univ : Finset α) = height (univ : Finset β) :=
  le_antisymm (height_orderIso_le e) (height_orderIso_le e.symm)

theorem Tri2_not_iso_prodGrid (k : ℕ) (m : Fin k → ℕ) :
    IsEmpty (Tri2 ≃o ProdGrid m) := by
  refine ⟨fun e => ?_⟩
  have hcard : (univ : Finset (ProdGrid m)).card = 6 := by
    rw [Finset.card_univ, ← Fintype.card_congr e.toEquiv, ← Finset.card_univ, Tri2_card]
  have hge := prodGrid_card_six_height_ge_four hcard
  have heq : height (univ : Finset (ProdGrid m)) = 3 := by
    rw [← height_orderIso e, Tri2_height]
  omega

/-- **THEOREM (Sharp Separation Witness 1 — `Local σ` alone does NOT imply `ForwardDiamond`)**:
Take the completely local exchange `conveyor 1` on `box 2 2` (2 boundary links, each of depth 2).
Imposing a global shared budget cap `B = 2` yields a system that satisfies `Local`,
`StrictAcyclic`, and `BackwardDiamond`, yet **fails `ForwardDiamond`**, has reachable order
isomorphic to `Tri2`, and is NOT isomorphic to any `ProdGrid`. -/
def local_conveyor_capped_iso_tri2 :
    let K := unclosableSet (conveyor 1) (box 2 2)
    letI := reachablePartialOrder (cappedStepSys (conveyor 1) (box 2 2) K 2)
      (cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2)
    Reachable (cappedStepSys (conveyor 1) (box 2 2) K 2) ≃o Tri2 := by
  let K := unclosableSet (conveyor 1) (box 2 2)
  letI := reachablePartialOrder (cappedStepSys (conveyor 1) (box 2 2) K 2)
    (cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2)
  have hK : K.card = 2 := by
    have := (conveyor_dictionary 1 2 (by omega)).2.2.1
    simpa [K] using this
  have hdepth : ∀ i : Fin K.card, exitDepth (conveyor 1) (box 2 2) (kindOf K i) = 2 :=
    fun i => conveyor_exitDepth 1 2 (by omega) (kindOf K i)
  let e1 := cappedStepSys_orderIso_truncProdGrid (conveyor 1) (box 2 2) K 2
  let i0 : Fin K.card := ⟨0, by omega⟩
  let i1 : Fin K.card := ⟨1, by omega⟩
  have hpair_sum : ∀ c : ProdGrid (fun i : Fin K.card => exitDepth (conveyor 1) (box 2 2) (kindOf K i)),
      prodRank c = (c i0 : ℕ) + (c i1 : ℕ) := by
    intro c
    unfold prodRank
    have huniv : (Finset.univ : Finset (Fin K.card)) = {i0, i1} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, i0, i1]
      have hi := i.isLt
      rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    rw [huniv, Finset.sum_pair hne]
  let e2 : {c : ProdGrid (fun i : Fin K.card => exitDepth (conveyor 1) (box 2 2) (kindOf K i)) //
      prodRank c ≤ 2} ≃o Tri2 :=
    { toFun := fun c =>
        ⟨(Fin.cast (by dsimp only; rw [hdepth i0]) (c.1 i0),
          Fin.cast (by dsimp only; rw [hdepth i1]) (c.1 i1)), by
          simpa [hpair_sum c.1] using c.2⟩
      invFun := fun p =>
        ⟨fun i =>
          if hi : i = i0 then Fin.cast (by dsimp only; rw [hdepth i]) p.1.1
          else Fin.cast (by dsimp only; rw [hdepth i]) p.1.2, by
          rw [hpair_sum]
          have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
          simpa [hne] using p.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext i
        apply Fin.ext
        have hi := i.isLt
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
        · have hi0 : i = i0 := Fin.ext h; subst hi0; simp
        · have hi1 : i = i1 := Fin.ext h
          have hne : i ≠ i0 := by rw [hi1]; intro h; have := congrArg Fin.val h; simp [i0, i1] at this
          subst hi1; simp [hne]
      right_inv := fun p => by
        apply Subtype.ext
        have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        ext <;> simp [hne]
      map_rel_iff' := by
        intro a b
        constructor
        · intro h i
          have h1 : (a.1 i0 : ℕ) ≤ b.1 i0 := Fin.le_def.mp h.1
          have h2 : (a.1 i1 : ℕ) ≤ b.1 i1 := Fin.le_def.mp h.2
          have hi := i.isLt
          rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1'
          · have : i = i0 := Fin.ext h0; subst this; exact Fin.le_def.mpr h1
          · have : i = i1 := Fin.ext h1'; subst this; exact Fin.le_def.mpr h2
        · intro h
          exact ⟨Fin.le_def.mpr (Fin.le_def.mp (h i0)), Fin.le_def.mpr (Fin.le_def.mp (h i1))⟩ }
  exact e1.trans e2

theorem local_conveyor_capped_witness :
    let K := unclosableSet (conveyor 1) (box 2 2)
    let sys := cappedStepSys (conveyor 1) (box 2 2) K 2
    Local (conveyor 1) ∧
    StrictAcyclic sys ∧
    BackwardDiamond sys ∧
    ¬ ForwardDiamond sys ∧
    (∀ (k : ℕ) (m : Fin k → ℕ),
      letI := reachablePartialOrder sys (cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2)
      IsEmpty (Reachable sys ≃o ProdGrid m)) := by
  let K := unclosableSet (conveyor 1) (box 2 2)
  let sys := cappedStepSys (conveyor 1) (box 2 2) K 2
  have hnotIso : ∀ (k : ℕ) (m : Fin k → ℕ),
      letI := reachablePartialOrder sys (cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2)
      IsEmpty (Reachable sys ≃o ProdGrid m) := fun k m => by
    let _ := reachablePartialOrder sys (cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2)
    exact ⟨fun e => (Tri2_not_iso_prodGrid k m).elim (local_conveyor_capped_iso_tri2.symm.trans e)⟩
  have hnotFD : ¬ ForwardDiamond sys := fun hfd =>
    (hnotIso K.card _).elim
      (commutingSteps_orderIso_prodGrid sys
        (cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2)
        hfd
        (cappedStepSys_backwardDiamond (conveyor 1) (box 2 2) K 2))
  exact ⟨conveyor_local 1,
    cappedStepSys_strictAcyclic (conveyor 1) (box 2 2) K 2,
    cappedStepSys_backwardDiamond (conveyor 1) (box 2 2) K 2,
    hnotFD,
    hnotIso⟩

/-- **THEOREM (Sharp Separation Witness 2 — non-bijective shared-feeder local conflict fails
`ForwardDiamond` even with NO global budget cap)**:
If two distinct boundary links both draw from the same site `x` (which `σ : Equiv.Perm` rules
out by `feeder_disjoint`), registering `x` at link `0` disables link `1`, directly violating
`ForwardDiamond`. -/
def sharedFeederStepSys : StepSystem (Finset (Fin 1)) 2 where
  init := ∅
  step _ R := if (0 : Fin 1) ∉ R then some (insert 0 R) else none

theorem sharedFeeder_fails_forwardDiamond :
    StrictAcyclic sharedFeederStepSys ∧ ¬ ForwardDiamond sharedFeederStepSys := by
  have hacyc : StrictAcyclic sharedFeederStepSys := by
    have hlt : ∀ R₁ R₂ : Finset (Fin 1),
        Relation.TransGen (OneStep sharedFeederStepSys) R₁ R₂ → R₁.card < R₂.card := by
      intro R₁ R₂ h
      induction h with
      | single h1 =>
        obtain ⟨i, hi⟩ := h1
        simp only [sharedFeederStepSys] at hi
        split_ifs at hi with hnot
        · have := (Option.some.inj hi).symm; subst this
          rw [Finset.card_insert_of_notMem hnot]; omega
      | tail _ h2 ih =>
        obtain ⟨i, hi⟩ := h2
        simp only [sharedFeederStepSys] at hi
        split_ifs at hi with hnot
        · have := (Option.some.inj hi).symm; subst this
          rw [Finset.card_insert_of_notMem hnot]; omega
    exact fun x hx => lt_irrefl _ (hlt x.1 x.1 hx)
  refine ⟨hacyc, fun hfd => ?_⟩
  obtain ⟨z, hz1, _⟩ := hfd ⟨∅, .refl⟩ 0 1 (by decide) {0} {0} (by decide) (by decide)
  simp [sharedFeederStepSys] at hz1

end SeparationWitnesses

end

end Unification.RecordDimension.Chains

#print axioms Unification.RecordDimension.Chains.feeder_disjoint
#print axioms Unification.RecordDimension.Chains.crossingStepSys_strictAcyclic
#print axioms Unification.RecordDimension.Chains.crossingStepSys_forwardDiamond
#print axioms Unification.RecordDimension.Chains.crossingStepSys_backwardDiamond
#print axioms Unification.RecordDimension.Chains.crossingStepSys_rem_init
#print axioms Unification.RecordDimension.Chains.crossingStepSys_orderIso_prodGrid
#print axioms Unification.RecordDimension.Chains.card_erasedFiber
#print axioms Unification.RecordDimension.Chains.oneStepSubset_matches_horizonCollapse
#print axioms Unification.RecordDimension.Chains.boundarySwap_local
#print axioms Unification.RecordDimension.Chains.boundarySwap_crossCount
#print axioms Unification.RecordDimension.Chains.boundarySwap_unclosable_empty
#print axioms Unification.RecordDimension.Chains.boundarySwap_buffer_count_zero
#print axioms Unification.RecordDimension.Chains.local_crossingsInBoundary
#print axioms Unification.RecordDimension.Chains.local_chainCount_le_area
#print axioms Unification.RecordDimension.Chains.conveyor_dictionary
#print axioms Unification.RecordDimension.Chains.jump_not_local
#print axioms Unification.RecordDimension.Chains.jump_fails_boundaryMap
#print axioms Unification.RecordDimension.Chains.jump_unrestricted_satisfies_diamonds
#print axioms Unification.RecordDimension.Chains.cappedStepSys_strictAcyclic
#print axioms Unification.RecordDimension.Chains.cappedStepSys_backwardDiamond
#print axioms Unification.RecordDimension.Chains.cappedStepSys_orderIso_truncProdGrid
#print axioms Unification.RecordDimension.Chains.local_conveyor_capped_iso_tri2
#print axioms Unification.RecordDimension.Chains.local_conveyor_capped_witness
#print axioms Unification.RecordDimension.Chains.sharedFeeder_fails_forwardDiamond
