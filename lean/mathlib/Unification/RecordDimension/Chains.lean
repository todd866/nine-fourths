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
/-! ## Shared-feeder counterexample (no shared crossing budget) -/

section SharedFeederWitness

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

end SharedFeederWitness

end

end Unification.RecordDimension.Chains

#print axioms Unification.RecordDimension.Chains.crossingStepSys_orderIso_prodGrid
#print axioms Unification.RecordDimension.Chains.sharedFeeder_fails_forwardDiamond
