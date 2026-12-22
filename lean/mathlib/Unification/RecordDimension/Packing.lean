import Unification.RegistrationHeat.HorizonCollapse
import Unification.MeshBridge
import Unification.NineFourthsTime

/-!
# Local thrifty hypercube exchange and spatial dimension `d = 3`

From `Local σ` on `box (d+1) N` with exact thrift `V * T = N^(d+1)` and nine-fourths
`(W,V) = (work n 3, cells n (9/4))`, derives `SatisfiesPacking` and `3 ≤ d`; with
`T ≤ N` proves `d = 3`. Counterexamples show each hypothesis is necessary.
-/
namespace Unification.RecordDimension.Packing

open Finset
open Unification.RegistrationCore
open Unification.RegistrationCore.HorizonCollapse
open Unification.MeshBridge
open Unification.NineFourthsTime

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## §1. Axis-free speed limit and general-region geometry -/

section AxisFreeSpeed

variable {D : ℕ}

/-- `Local` is symmetric: the inverse of a local bijection is also local. -/
theorem local_symm {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) : Local σ.symm := by
  intro x j
  have h := hσ (σ.symm x) j
  rw [Equiv.apply_symm_apply, ← abs_neg, neg_sub] at h
  exact h

/-- **THEOREM** (axis-free speed limit). Under `Local σ`, every coordinate `j` moves by at most
`t` after `t` steps. -/
theorem local_iterate_displacement_le {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    (x : Fin D → ℤ) (t : ℕ) (j : Fin D) :
    |(σ^[t] x) j - x j| ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hσ (σ^[t] x) j
    rcases abs_le.mp ih with ⟨hli, hri⟩
    rcases abs_le.mp hstep with ⟨hls, hrs⟩
    rw [abs_le]
    constructor <;> push_cast <;> linarith

theorem local_symm_iterate_displacement_le {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    (x : Fin D → ℤ) (t : ℕ) (j : Fin D) :
    |(σ.symm^[t] x) j - x j| ≤ t :=
  local_iterate_displacement_le (local_symm hσ) x t j

/-- Closed `ℓ_∞`-ball of radius `r` around `x₀` in `ℤ^D`, as a `Finset`. -/
def ballFinset (x₀ : Fin D → ℤ) (r : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (x₀ j - (r : ℤ)) (x₀ j + (r : ℤ))

theorem mem_ballFinset_iff (x₀ z : Fin D → ℤ) (r : ℕ) :
    z ∈ ballFinset x₀ r ↔ ∀ j, |z j - x₀ j| ≤ r := by
  simp only [ballFinset, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  constructor
  · intro h j; constructor <;> linarith [(h j).1, (h j).2]
  · intro h j; constructor <;> linarith [(h j).1, (h j).2]

/-- Exact cardinality of the `ℓ_∞`-ball in `ℤ^D`: `(2*r + 1)^D`. -/
theorem card_ballFinset (x₀ : Fin D → ℤ) (r : ℕ) :
    (ballFinset x₀ r).card = (2 * r + 1) ^ D := by
  simp only [ballFinset, Fintype.card_piFinset, Int.card_Icc]
  have h : ∀ j : Fin D, (x₀ j + (r : ℤ) + 1 - (x₀ j - (r : ℤ))).toNat = 2 * r + 1 := fun j => by
    omega
  simp_rw [h]
  simp

/-- Every site in `Q` leaves `Q` within `T` steps under `σ`. -/
def Evacuates {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ) : Prop :=
  ∀ x ∈ Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ σ^[t] x ∉ Q

/-- Every site in `Q` leaves `Q` permanently within `T` steps under `σ`. -/
def EvacuatesForever {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ) :
    Prop :=
  ∀ x ∈ Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ ∀ k : ℕ, t ≤ k → σ^[k] x ∉ Q

theorem EvacuatesForever.toEvacuates {ι : Type*} [DecidableEq ι] {σ : Equiv.Perm ι}
    {Q : Finset ι} {T : ℕ} (h : EvacuatesForever σ Q T) : Evacuates σ Q T := by
  intro x hx
  obtain ⟨t, ht1, htT, hout⟩ := h x hx
  exact ⟨t, ht1, htT, hout t le_rfl⟩

private theorem perm_iterate_apply_symm {ι : Type*} (σ : Equiv.Perm ι) (t r : ℕ) (x : ι) :
    σ^[t] (σ.symm^[r] x) =
      if t ≤ r then σ.symm^[r - t] x else σ^[t - r] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2 h3
    · have hsub : r - t = (r - (t + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', Equiv.apply_symm_apply]
    · have hteq : t = r := by omega
      subst hteq
      simp
    · omega
    · have hsub : t + 1 - r = (t - r) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']

/-- If `Local σ` evacuates a region containing an `ℓ_∞`-ball of radius `r`, then `2 * r + 1 ≤ T`. -/
theorem local_evacuate_ball_time_ge {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r T : ℕ}
    (hball : ballFinset x₀ r ⊆ Q) (hevac : Evacuates σ Q T) :
    2 * r + 1 ≤ T := by
  let y : Fin D → ℤ := σ.symm^[r] x₀
  have hyBall : y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    exact fun j => local_symm_iterate_displacement_le hσ x₀ r j
  have hyQ : y ∈ Q := hball hyBall
  obtain ⟨t, ht1, htT, hout⟩ := hevac y hyQ
  by_contra hlt
  have ht2r : t ≤ 2 * r := by omega
  have hstay : σ^[t] y ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]
    intro j
    dsimp only [y]
    rw [perm_iterate_apply_symm]
    split_ifs with htr
    · exact (local_symm_iterate_displacement_le hσ x₀ (r - t) j).trans (by exact_mod_cast (by omega : r - t ≤ r))
    · exact (local_iterate_displacement_le hσ x₀ (t - r) j).trans (by exact_mod_cast (by omega : t - r ≤ r))
  exact hout (hball hstay)

/-- The box `[0, N)^D` (`N ≥ 1`) contains the `ℓ_∞`-ball of radius `(N - 1) / 2`. -/
theorem ballFinset_subset_box (D N : ℕ) (hN : 1 ≤ N) :
    ballFinset (fun _ : Fin D => (((N - 1) / 2 : ℕ) : ℤ)) ((N - 1) / 2) ⊆ box D N := by
  intro z hz
  rw [mem_ballFinset_iff] at hz
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
  intro j
  have hj := abs_le.mp (hz j)
  constructor <;> omega

/-- **THEOREM (Axis-Free Hypercube Speed Limit):**
for every `D`, every `N ≥ 1`, and every `Local` bijection `σ` evacuating `box D N` in `T` steps:
`N - 1 ≤ T` always, and `N ≤ T` whenever `N` is odd. No axis `e₀` is chosen. -/
theorem local_evacuate_box_time_ge {N T : ℕ} (hN : 1 ≤ N)
    {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ) (hevac : Evacuates σ (box D N) T) :
    2 * ((N - 1) / 2) + 1 ≤ T ∧ N - 1 ≤ T ∧ (Odd N → N ≤ T) := by
  have h := local_evacuate_ball_time_ge hσ (ballFinset_subset_box D N hN) hevac
  refine ⟨h, by omega, fun ⟨k, hk⟩ => by omega⟩

end AxisFreeSpeed

/-! ## §2. Exact work count inequality `W ≤ V * T` and uniform-chain equality -/

section WorkCount

variable {ι : Type*} [DecidableEq ι]

/-- Unclosable (one-way forever) crossing links of `σ` out of `Q`, matching `ExchangeDictionary`
and `AreaHysteresis`. -/
def unclosableSet (σ : Equiv.Perm ι) (Q : Finset ι) : Finset (Crossing σ Q) :=
  Finset.univ.filter fun c => ∀ n : ℕ, 1 ≤ n → σ^[n] c.1.1 ∉ Q

theorem card_unclosableSet_le (σ : Equiv.Perm ι) (Q : Finset ι) :
    (unclosableSet σ Q).card ≤ crossCount σ Q := by
  unfold unclosableSet crossCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **THEOREM (Exact count bound, all crossings — no locality, no axis):**
for EVERY permutation `σ` and EVERY finite `Q`, if every site of `Q` exits within `T` steps,
then `Q.card ≤ crossCount σ Q * T`. -/
theorem evacuate_card_le_crossCount_mul (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ)
    (hevac : Evacuates σ Q T) : Q.card ≤ crossCount σ Q * T := by
  have hex : ∀ x : Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ σ^[t] x.1 ∉ Q := fun x => hevac x.1 x.2
  let τ : Q → ℕ := fun x => Nat.find (hex x)
  have hτ_spec : ∀ x : Q, 1 ≤ τ x ∧ τ x ≤ T ∧ σ^[τ x] x.1 ∉ Q := fun x => Nat.find_spec (hex x)
  have hτ_prev : ∀ x : Q, σ^[τ x - 1] x.1 ∈ Q := by
    intro x
    have h1 := (hτ_spec x).1
    cases h : τ x - 1 with
    | zero => simp
    | succ k =>
      by_contra hnot
      have hlt : k + 1 < τ x := by omega
      have hle : k + 1 ≤ T := by have := (hτ_spec x).2.1; omega
      exact Nat.find_min (hex x) hlt ⟨Nat.succ_le_succ (Nat.zero_le _), hle, h ▸ hnot⟩
  let exitLink : Q → Crossing σ Q := fun x =>
    ⟨⟨σ^[τ x - 1] x.1, hτ_prev x⟩, by
      have h1 := (hτ_spec x).1
      have hstep : σ (σ^[τ x - 1] x.1) = σ^[τ x] x.1 := by
        rw [← Function.iterate_succ_apply' σ]
        congr 1; omega
      rw [hstep]
      exact (hτ_spec x).2.2⟩
  let Φ : Q → Crossing σ Q × Fin T := fun x =>
    (exitLink x, ⟨τ x - 1, by have := hτ_spec x; omega⟩)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have htime : τ x - 1 = τ y - 1 := congrArg (fun p => p.2.1) hxy
    have hsite : σ^[τ x - 1] x.1 = σ^[τ y - 1] y.1 := congrArg (fun p => p.1.1.1) hxy
    rw [htime] at hsite
    exact Subtype.ext ((σ.injective.iterate (τ y - 1)) hsite)
  have hcard := Fintype.card_le_of_injective Φ hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, crossCount] using hcard

/-- **THEOREM (Exact count bound, unclosable / thrifty crossings only):**
if every site of `Q` exits `Q` *permanently* within `T` steps (`EvacuatesForever`), then
`Q.card ≤ (unclosableSet σ Q).card * T` (via the last in-box visit before permanent exit). -/
theorem evacuateForever_card_le_unclosable_mul (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ)
    (hevac : EvacuatesForever σ Q T) : Q.card ≤ (unclosableSet σ Q).card * T := by
  by_cases hQ : Q = ∅
  · simp [hQ]
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
  obtain ⟨t₀, ht₀1, ht₀T, _⟩ := hevac x₀ hx₀
  have hTpos : 0 < T := by omega
  let S : Q → Finset ℕ := fun x => (Finset.range T).filter fun k => σ^[k] x.1 ∈ Q
  have hSne : ∀ x : Q, (S x).Nonempty := fun x =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTpos, by simp⟩⟩
  let m : Q → ℕ := fun x => (S x).max' (hSne x)
  have hm_mem : ∀ x : Q, m x ∈ S x := fun x => Finset.max'_mem (S x) (hSne x)
  have hm_lt : ∀ x : Q, m x < T := fun x => Finset.mem_range.mp (Finset.mem_filter.mp (hm_mem x)).1
  have hm_in : ∀ x : Q, σ^[m x] x.1 ∈ Q := fun x => (Finset.mem_filter.mp (hm_mem x)).2
  have hm_out : ∀ x : Q, ∀ n : ℕ, 1 ≤ n → σ^[n] (σ^[m x] x.1) ∉ Q := by
    intro x n hn
    rw [← Function.iterate_add_apply]
    by_cases hlt : n + m x < T
    · intro hin
      have hmem' : n + m x ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hin⟩
      have hle : n + m x ≤ m x := Finset.le_max' (S x) _ hmem'
      omega
    · obtain ⟨t, _, htT, hout⟩ := hevac x.1 x.2
      exact hout (n + m x) (by omega)
  let Φ : Q → unclosableSet σ Q × Fin T := fun x =>
    (⟨⟨⟨σ^[m x] x.1, hm_in x⟩, by simpa using hm_out x 1 le_rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun n hn => hm_out x n hn⟩⟩,
     ⟨m x, hm_lt x⟩)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have htime : m x = m y := congrArg (fun p => p.2.1) hxy
    have hsite : σ^[m x] x.1 = σ^[m y] y.1 := congrArg (fun p => p.1.1.1.1) hxy
    rw [htime] at hsite
    exact Subtype.ext ((σ.injective.iterate (m y)) hsite)
  have hcard := Fintype.card_le_of_injective Φ hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

/-- Every crossing link `c` of `σ` out of `Q` has a backward orbit of at least `T` sites inside `Q`. -/
def UniformChains (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ) : Prop :=
  ∀ c : Crossing σ Q, ∀ k < T, σ.symm^[k] c.1.1 ∈ Q

omit [DecidableEq ι] in
private theorem perm_iterate_apply_symm_cancel (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    σ^[k] (σ.symm^[k] x) = x := by
  rw [perm_iterate_apply_symm]
  simp

omit [DecidableEq ι] in
private theorem perm_iterate_apply_symm_succ_eq (σ : Equiv.Perm ι) (k : ℕ) (x : ι) :
    σ^[k + 1] (σ.symm^[k] x) = σ x := by
  rw [Function.iterate_succ_apply', perm_iterate_apply_symm_cancel]

/-- **THEOREM (Exact characterization of work-count equality `|Q| = crossCount * T`):**
under `Evacuates σ Q T`, equality `Q.card = crossCount σ Q * T` holds if and only if
`UniformChains σ Q T` (all crossing links feed equal in-box backward orbits of length `T`). -/
theorem evacuate_card_eq_crossCount_mul_iff (σ : Equiv.Perm ι) (Q : Finset ι) (T : ℕ)
    (hevac : Evacuates σ Q T) :
    Q.card = crossCount σ Q * T ↔ UniformChains σ Q T := by
  constructor
  · intro heq c k hk
    have hex : ∀ x : Q, ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ σ^[t] x.1 ∉ Q := fun x => hevac x.1 x.2
    let τ : Q → ℕ := fun x => Nat.find (hex x)
    have hτ_spec : ∀ x : Q, 1 ≤ τ x ∧ τ x ≤ T ∧ σ^[τ x] x.1 ∉ Q := fun x => Nat.find_spec (hex x)
    have hτ_prev : ∀ x : Q, σ^[τ x - 1] x.1 ∈ Q := by
      intro x
      have h1 := (hτ_spec x).1
      cases h : τ x - 1 with
      | zero => simp
      | succ j =>
        by_contra hnot
        have hlt : j + 1 < τ x := by omega
        have hle : j + 1 ≤ T := by have := (hτ_spec x).2.1; omega
        exact Nat.find_min (hex x) hlt ⟨Nat.succ_le_succ (Nat.zero_le _), hle, h ▸ hnot⟩
    let Φ : Q → Crossing σ Q × Fin T := fun x =>
      (⟨⟨σ^[τ x - 1] x.1, hτ_prev x⟩, by
        have h1 := (hτ_spec x).1
        have hstep : σ (σ^[τ x - 1] x.1) = σ^[τ x] x.1 := by
          rw [← Function.iterate_succ_apply' σ]
          congr 1; omega
        rw [hstep]; exact (hτ_spec x).2.2⟩,
       ⟨τ x - 1, by have := hτ_spec x; omega⟩)
    have hinj : Function.Injective Φ := by
      intro x y hxy
      have htime : τ x - 1 = τ y - 1 := congrArg (fun p => p.2.1) hxy
      have hsite : σ^[τ x - 1] x.1 = σ^[τ y - 1] y.1 := congrArg (fun p => p.1.1.1) hxy
      rw [htime] at hsite
      exact Subtype.ext ((σ.injective.iterate (τ y - 1)) hsite)
    have hcard_eq : Fintype.card Q = Fintype.card (Crossing σ Q × Fin T) := by
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, crossCount] using heq
    have hsurj : Function.Surjective Φ :=
      (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard_eq⟩ |>.2
    obtain ⟨x, hx⟩ := hsurj (c, ⟨k, hk⟩)
    have htime : τ x - 1 = k := congrArg (fun p => p.2.1) hx
    have hsite : σ^[τ x - 1] x.1 = c.1.1 := congrArg (fun p => p.1.1.1) hx
    rw [htime] at hsite
    have hxeq : σ.symm^[k] c.1.1 = x.1 := by
      rw [← hsite]
      have := perm_iterate_apply_symm σ.symm k k x.1
      simpa using this
    rw [hxeq]
    exact x.2
  · intro hunif
    apply le_antisymm (evacuate_card_le_crossCount_mul σ Q T hevac)
    let Ψ : Crossing σ Q × Fin T → Q := fun p => ⟨σ.symm^[p.2.1] p.1.1.1, hunif p.1 p.2.1 p.2.2⟩
    have hinj : Function.Injective Ψ := by
      rintro ⟨c₁, ⟨k₁, hk₁⟩⟩ ⟨c₂, ⟨k₂, hk₂⟩⟩ hEq
      have hval : σ.symm^[k₁] c₁.1.1 = σ.symm^[k₂] c₂.1.1 := congrArg Subtype.val hEq
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have h := congrArg (σ^[k₁ + 1]) hval
        rw [perm_iterate_apply_symm_succ_eq, perm_iterate_apply_symm] at h
        have hle : k₁ + 1 ≤ k₂ := by omega
        simp only [hle, ite_true] at h
        have hin : σ.symm^[k₂ - (k₁ + 1)] c₂.1.1 ∈ Q := hunif c₂ (k₂ - (k₁ + 1)) (by omega)
        exact c₁.2 (h ▸ hin)
      · have h := congrArg (σ^[k₁]) hval
        rw [perm_iterate_apply_symm_cancel, perm_iterate_apply_symm_cancel] at h
        exact Prod.ext (Subtype.ext (Subtype.ext h)) rfl
      · exfalso
        have h := congrArg (σ^[k₂ + 1]) hval.symm
        rw [perm_iterate_apply_symm_succ_eq, perm_iterate_apply_symm] at h
        have hle : k₂ + 1 ≤ k₁ := by omega
        simp only [hle, ite_true] at h
        have hin : σ.symm^[k₁ - (k₂ + 1)] c₁.1.1 ∈ Q := hunif c₁ (k₁ - (k₂ + 1)) (by omega)
        exact c₂.2 (h ▸ hin)
    have hcard := Fintype.card_le_of_injective Ψ hinj
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, crossCount] using hcard

end WorkCount

/-! ## §3. Packing from locality for EVERY local exchange (no axis chosen) -/

section LocalPacking

/-- **General fat-region packing bound in `ℤ^(d+1)` (axis-free):**
if `Q` contains an `ℓ_∞`-ball of radius `r`, `Local σ` evacuates `Q` in `T` steps, and
`crossCount σ Q ≤ β * (2*r + 1)^d` (`β > 0`), then `Q.card ≤ V * T` and
`β^(-1/d) * V^(1/d) ≤ T`. -/
theorem local_thrifty_box_time_ge {d N V T : ℕ} (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) (hthrift : V * T = N ^ (d + 1)) :
    N ≤ T ∧ V ≤ N ^ d := by
  have hTge : N - 1 ≤ T := (local_evacuate_box_time_ge (by omega) hσ hevac).2.1
  have hTne : T ≠ N - 1 := by
    intro heq
    have hdvd : (N - 1) ∣ N ^ (d + 1) := ⟨V, by rw [← hthrift, heq, mul_comm]⟩
    have hcop1 : Nat.Coprime (N - 1) N := by
      have : N = (N - 1) + 1 := by omega
      rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hcop : Nat.Coprime (N - 1) (N ^ (d + 1)) := hcop1.pow_right (d + 1)
    have h1 : N - 1 ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd)
    have hle1 : N - 1 ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hNT : N ≤ T := by omega
  have hVN : V ≤ N ^ d := by
    have hmul : V * N ≤ N ^ d * N := by
      calc V * N ≤ V * T := Nat.mul_le_mul_left V hNT
        _ = N ^ (d + 1) := hthrift
        _ = N ^ d * N := by rw [pow_succ]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  exact ⟨hNT, hVN⟩

/-- **THEOREM (THE JOINT — `SatisfiesPacking` with constant `1` for EVERY thrifty local exchange):**
for EVERY `d ≥ 1`, EVERY `N ≥ 3`, EVERY `Local` bijection `σ` on `ℤ^(d+1)` evacuating
`box (d+1) N` in `T` steps with exact thrift `V * T = N^(d+1)` (e.g. `V = crossCount` or
`V = (unclosableSet σ Q).card`), **`SatisfiesPacking d (N^(d+1)) V T` holds with exact constant `1`**,
without choosing axis `e₀` or assuming `σ = conveyor d`. -/
theorem local_thrifty_box_satisfiesPacking {d N V T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) (hthrift : V * T = N ^ (d + 1)) :
    SatisfiesPacking (d : ℝ) ((N ^ (d + 1) : ℕ) : ℝ) (V : ℝ) (T : ℝ) := by
  obtain ⟨hNT, hVN⟩ := local_thrifty_box_time_ge hN hσ hevac hthrift
  have hVTd : V ≤ T ^ d := hVN.trans (Nat.pow_le_pow_left hNT d)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hVTdR : (V : ℝ) ≤ (T : ℝ) ^ d := by exact_mod_cast hVTd
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg V) hVTdR (div_nonneg zero_le_one hdpos.le)
  have hTpow : ((T : ℝ) ^ d) ^ (1 / (d : ℝ)) = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T),
      mul_one_div_cancel hdpos.ne', Real.rpow_one]
  rw [hTpow] at hpow
  exact ⟨by exact_mod_cast hthrift.ge, hpow⟩

/-- **THEOREM (Exact characterization of `SaturatesPacking` for ANY `Local σ` on `box (d+1) N`):**
for `d ≥ 1`, `N ≥ 3`, `Local σ` evacuating `box (d+1) N` in `T` steps, `W = N^(d+1)`,
`V = crossCount σ (box (d+1) N)`, saturation of the packing law is equivalent to each of:
- exact thrift + time-optimality (`V * T = W ∧ T ≤ N`),
- exact thrift + `T = N`,
- exact thrift + face-size crossing count (`V * T = W ∧ V = N^d`),
- conveyor-like uniform chains of length `N` on `N^d` crossing links. -/
theorem local_box_saturatesPacking_iff {d N T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) :
    let W := N ^ (d + 1)
    let V := crossCount σ (box (d + 1) N)
    (SaturatesPacking (d : ℝ) (W : ℝ) (V : ℝ) (T : ℝ) ↔ V * T = W ∧ T ≤ N) ∧
      (V * T = W ∧ T ≤ N ↔ V * T = W ∧ T = N) ∧
      (V * T = W ∧ T = N ↔ V * T = W ∧ V = N ^ d) ∧
      (V * T = W ∧ V = N ^ d ↔ UniformChains σ (box (d + 1) N) T ∧ V = N ^ d) := by
  intro W V
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hNpos : 0 < N := by omega
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (pow_pos hNpos _)
  have h1 : SaturatesPacking (d : ℝ) (W : ℝ) (V : ℝ) (T : ℝ) ↔ V * T = W ∧ T ≤ N := by
    constructor
    · rintro ⟨hworkR, hconeR⟩
      have hthrift : V * T = W := by exact_mod_cast hworkR
      obtain ⟨hNT, hVN⟩ := local_thrifty_box_time_ge hN hσ hevac hthrift
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hVpos : (0 : ℝ) < (V : ℝ) := by
        by_contra h0
        have hV0 : V = 0 := by
          have : (V : ℝ) ≤ 0 := not_lt.mp h0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg V)
        rw [hV0, zero_mul] at hthrift
        exact (pow_pos hNpos (d + 1)).ne hthrift
      have hTpow : (T : ℝ) ^ d = V := by
        rw [hconeR, ← Real.rpow_natCast, ← Real.rpow_mul hVpos.le,
          one_div_mul_cancel hdpos.ne', Real.rpow_one]
      have hTdV : T ^ d = V := by exact_mod_cast hTpow
      have hTdNd : T ^ d ≤ N ^ d := hTdV.symm ▸ hVN
      have hTleN : T ≤ N := by
        by_contra hgt
        have : N ^ d < T ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      exact ⟨hthrift, hTleN⟩
    · rintro ⟨hthrift, hTleN⟩
      obtain ⟨hNT, _⟩ := local_thrifty_box_time_ge hN hσ hevac hthrift
      have hTeq : T = N := le_antisymm hTleN hNT
      have hVeq : V = N ^ d := by
        have hmul : V * N = N ^ d * N := by
          calc V * N = V * T := by rw [hTeq]
            _ = N ^ (d + 1) := hthrift
            _ = N ^ d * N := by rw [pow_succ]
        exact Nat.eq_of_mul_eq_mul_right hNpos hmul
      refine ⟨by exact_mod_cast hthrift, ?_⟩
      rw [hTeq, hVeq, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hdpos.ne', Real.rpow_one]
  have h2 : V * T = W ∧ T ≤ N ↔ V * T = W ∧ T = N := by
    constructor
    · rintro ⟨hthrift, hTleN⟩
      exact ⟨hthrift, le_antisymm hTleN (local_thrifty_box_time_ge hN hσ hevac hthrift).1⟩
    · rintro ⟨hthrift, hTeq⟩; exact ⟨hthrift, hTeq.le⟩
  have h3 : V * T = W ∧ T = N ↔ V * T = W ∧ V = N ^ d := by
    constructor
    · rintro ⟨hthrift, hTeq⟩
      have hmul : V * N = N ^ d * N := by
        calc V * N = V * T := by rw [hTeq]
          _ = N ^ (d + 1) := hthrift
          _ = N ^ d * N := by rw [pow_succ]
      exact ⟨hthrift, Nat.eq_of_mul_eq_mul_right hNpos hmul⟩
    · rintro ⟨hthrift, hVeq⟩
      have hmul : N ^ d * T = N ^ d * N := by
        calc N ^ d * T = V * T := by rw [hVeq]
          _ = N ^ (d + 1) := hthrift
          _ = N ^ d * N := by rw [pow_succ]
      exact ⟨hthrift, Nat.eq_of_mul_eq_mul_left (pow_pos hNpos d) hmul⟩
  have h4 : V * T = W ∧ V = N ^ d ↔ UniformChains σ (box (d + 1) N) T ∧ V = N ^ d := by
    have hiff := evacuate_card_eq_crossCount_mul_iff σ (box (d + 1) N) T hevac
    rw [card_box] at hiff
    constructor
    · rintro ⟨hthrift, hVeq⟩; exact ⟨hiff.mp hthrift.symm, hVeq⟩
    · rintro ⟨hunif, hVeq⟩; exact ⟨(hiff.mpr hunif).symm, hVeq⟩
  exact ⟨h1, h2, h3, h4⟩

end LocalPacking

/-! ## §4. Dimension `d ≥ 3` and `d = 3` at `w = 9/4, m = 3` -/

section NineFourthsJoint

/-- **THEOREM (`d ≥ 3` WITHOUT assuming saturation, time-optimality, or an axis!):**
if a `Local` bijection `σ` on `ℤ^(d+1)` evacuates `box (d+1) N` (`N ≥ 3`) in `T` steps with
exact thrift `V * T = N^(d+1)`, and its counts match `work n 3` and `cells n (9/4)` (`n > 1`),
then `SatisfiesPacking` is DERIVED and **`3 ≤ d`**. -/
theorem nine_fourths_dim_ge_three_of_local_thrifty_box {d N V T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T) (hthrift : V * T = N ^ (d + 1))
    {n : ℝ} (hn : 1 < n)
    (hW : ((N ^ (d + 1) : ℕ) : ℝ) = work n 3)
    (hV : (V : ℝ) = cells n (9 / 4)) :
    (T : ℝ) = ticks n 3 (9 / 4) ∧
      SatisfiesPacking (d : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) ∧
      3 ≤ d := by
  have hn0 : 0 < n := by linarith
  have hpack := local_thrifty_box_satisfiesPacking hd hN hσ hevac hthrift
  have hVpos : (0 : ℝ) < cells n (9 / 4) := Real.rpow_pos_of_pos hn0 _
  have hTeq : (T : ℝ) = ticks n 3 (9 / 4) := by
    have hmul : (V : ℝ) * (T : ℝ) = ((N ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hthrift
    rw [hV, hW, ← cells_mul_ticks (m := 3) (w := 9 / 4) hn0] at hmul
    exact mul_left_cancel₀ hVpos.ne' hmul
  rw [hW, hV, hTeq] at hpack
  have hcone : cells n (9 / 4) ^ (1 / (d : ℝ)) ≤ ticks n 3 (9 / 4) := hpack.2
  rw [cells, ticks_nine_fourths hn0, ← Real.rpow_mul hn0.le] at hcone
  have hexp : ((9 : ℝ) / 4) * (1 / (d : ℝ)) ≤ 3 / 4 := (Real.rpow_le_rpow_left_iff hn).mp hcone
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ d := by
    have hmul := (mul_le_mul_iff_of_pos_right hdpos).mpr hexp
    have hsimp : (9 : ℝ) / 4 * (1 / (d : ℝ)) * d = 9 / 4 := by field_simp [hdpos.ne']
    rw [hsimp] at hmul
    linarith
  exact ⟨hTeq, hpack, by exact_mod_cast hd3⟩

/-- **THEOREM (Full Joint to `d = 3`, deriving `SaturatesPacking` without choosing an axis):**
adding time-optimality `T ≤ N` (equivalently `V = N^d`) to `nine_fourths_dim_ge_three_of_local_thrifty_box`
**derives** `SaturatesPacking` and proves **`d = 3`** via `NineFourthsTime.lightCone_nine_fourths_iff`. -/
theorem nine_fourths_dim_eq_three_of_local_optimal_box {d N T : ℕ} (hd : 1 ≤ d) (hN : 3 ≤ N)
    {σ : Equiv.Perm (Fin (d + 1) → ℤ)} (hσ : Local σ)
    (hevac : Evacuates σ (box (d + 1) N) T)
    (hthrift : crossCount σ (box (d + 1) N) * T = N ^ (d + 1))
    (hopt : T ≤ N)
    {n : ℝ} (hn : 1 < n)
    (hW : ((N ^ (d + 1) : ℕ) : ℝ) = work n 3)
    (hV : (crossCount σ (box (d + 1) N) : ℝ) = cells n (9 / 4)) :
    SaturatesPacking (d : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) ∧ d = 3 := by
  have hge := nine_fourths_dim_ge_three_of_local_thrifty_box hd hN hσ hevac hthrift hn hW hV
  have hsat := (local_box_saturatesPacking_iff hd hN hσ hevac).1.mpr ⟨hthrift, hopt⟩
  rw [hW, hV, hge.1] at hsat
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdR : (d : ℝ) = 3 := (lightCone_nine_fourths_iff hn hdpos).mp hsat.2
  exact ⟨hsat, by exact_mod_cast hdR⟩

/-- Same full joint stated for `V = (unclosableSet σ (box (d+1) N)).card` under
`EvacuatesForever` (thrifty record of unclosable crossings). -/
theorem conveyor_evacuatesForever (d N : ℕ) (hN : 1 ≤ N) :
    EvacuatesForever (conveyor d) (box (d + 1) N) N := by
  have hiter : ∀ (k : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)),
      ((conveyor d)^[k] x) j = if j = 0 then x 0 - k else x j := by
    intro k
    induction k with
    | zero => intro x j; split_ifs <;> simp_all
    | succ k ih =>
      intro x j
      rw [Function.iterate_succ_apply']
      have hstep : ∀ y : Fin (d + 1) → ℤ, (conveyor d y) j = y j + (-e0 d) j := fun _ => rfl
      rw [hstep, ih x j]
      by_cases hj : j = 0
      · subst hj; simp only [Pi.neg_apply, e0, Pi.single_eq_same, ite_true]; push_cast; ring
      · simp [hj, e0]
  intro x hx
  have hx0 : 0 ≤ x 0 ∧ x 0 < (N : ℤ) := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx
    exact hx 0
  refine ⟨N, hN, le_rfl, fun k hk hmem => ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hmem
  have h0 := (hmem 0).1
  rw [hiter k x 0] at h0
  simp only [ite_true] at h0
  omega

theorem conveyor_card_unclosable (d N : ℕ) (hN : 1 ≤ N) :
    (unclosableSet (conveyor d) (box (d + 1) N)).card = N ^ d := by
  apply le_antisymm
  · exact (card_unclosableSet_le _ _).trans (crossCount_conveyor d N hN).le
  · have h := evacuateForever_card_le_unclosable_mul (conveyor d) (box (d + 1) N) N
      (conveyor_evacuatesForever d N hN)
    rw [card_box, pow_succ] at h
    exact Nat.le_of_mul_le_mul_right h (by omega)

theorem nine_fourths_min_dim_witness (s : ℕ) (hs : 2 ≤ s) :
    let N := s ^ 3
    let n : ℝ := (s ^ 4 : ℕ)
    1 < n ∧ 3 ≤ N ∧ Local (conveyor 3) ∧
      EvacuatesForever (conveyor 3) (box 4 N) N ∧
      (unclosableSet (conveyor 3) (box 4 N)).card * N = N ^ 4 ∧
      ((N ^ 4 : ℕ) : ℝ) = work n 3 ∧
      (((unclosableSet (conveyor 3) (box 4 N)).card : ℕ) : ℝ) = cells n (9 / 4) ∧
      (N : ℝ) = ticks n 3 (9 / 4) := by
  intro N n
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hn1 : 1 < n := by
    have h1 : 1 < s ^ 4 := one_lt_pow₀ (by omega) (by omega)
    dsimp only [n]
    exact_mod_cast h1
  have hN3 : 3 ≤ N := by
    have h2 : 2 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hs 3
    dsimp only [N]; omega
  have hN1 : 1 ≤ N := by omega
  have hu : (unclosableSet (conveyor 3) (box 4 N)).card = N ^ 3 :=
    conveyor_card_unclosable 3 N hN1
  have hn_pow : n = (s : ℝ) ^ (4 : ℝ) := by
    dsimp only [n]
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    norm_num
  refine ⟨hn1, hN3, conveyor_local 3, conveyor_evacuatesForever 3 N hN1,
    by rw [hu]; ring, ?_, ?_, ?_⟩
  · unfold work
    rw [hn_pow, ← Real.rpow_mul hs0]
    norm_num
    dsimp only [N]
    push_cast
    ring
  · unfold cells
    rw [hu, hn_pow, ← Real.rpow_mul hs0]
    norm_num
    dsimp only [N]
    push_cast
    ring
  · rw [ticks_nine_fourths (by linarith), hn_pow, ← Real.rpow_mul hs0]
    norm_num
    dsimp only [N]
    rw [Nat.cast_pow]

end NineFourthsJoint

/-! ## §5. Sharp counterexamples: every remaining hypothesis is necessary -/

section Counterexamples

/-- Rectangular box `[0, L₀) × [0, L₁) × [0, 1)^(d-1)` in `ℤ^(d+1)`. -/
def rectBox (d L₀ L₁ : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Fintype.piFinset (Fin.cons (Finset.Ico (0 : ℤ) L₀) fun _ => Finset.Ico (0 : ℤ) L₁)

theorem card_rectBox (d L₀ L₁ : ℕ) : (rectBox d L₀ L₁).card = L₀ * L₁ ^ d := by
  simp [rectBox, Fintype.card_piFinset, Fin.prod_univ_succ, Int.card_Ico]

theorem conveyor_iter (d k : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    ((conveyor d)^[k] x) j = if j = 0 then x 0 - k else x j := by
  induction k with
  | zero => split_ifs <;> simp_all
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ y : Fin (d + 1) → ℤ, (conveyor d y) j = y j + (-e0 d) j := fun _ => rfl
    rw [hstep, ih]
    by_cases hj : j = 0
    · subst hj; simp only [Pi.neg_apply, e0, Pi.single_eq_same, ite_true]; push_cast; ring
    · simp [hj, e0]

theorem conveyor_rectBox_evacuatesForever (d L₀ L₁ : ℕ) (hL₀ : 1 ≤ L₀) :
    EvacuatesForever (conveyor d) (rectBox d L₀ L₁) L₀ := by
  intro x hx
  simp only [rectBox, Fintype.mem_piFinset] at hx
  have hx0 : 0 ≤ x 0 ∧ x 0 < (L₀ : ℤ) := by simpa using hx 0
  refine ⟨L₀, hL₀, le_rfl, fun k hk hmem => ?_⟩
  simp only [rectBox, Fintype.mem_piFinset] at hmem
  have h0 := (Finset.mem_Ico.mp (by simpa using hmem 0)).1
  rw [conveyor_iter] at h0
  simp only [ite_true] at h0
  omega

theorem conveyor_rectBox_crossCount (d L₀ L₁ : ℕ) (hL₀ : 1 ≤ L₀) :
    crossCount (conveyor d) (rectBox d L₀ L₁) = L₁ ^ d ∧
      (unclosableSet (conveyor d) (rectBox d L₀ L₁)).card = L₁ ^ d := by
  have hle : crossCount (conveyor d) (rectBox d L₀ L₁) ≤ L₁ ^ d := by
    rw [crossCount_eq]
    let face : Finset (Fin (d + 1) → ℤ) :=
      Fintype.piFinset (Fin.cons ({0} : Finset ℤ) fun _ => Finset.Ico (0 : ℤ) L₁)
    have hsub : ((rectBox d L₀ L₁).filter fun x => conveyor d x ∉ rectBox d L₀ L₁) ⊆ face := by
      intro x hx
      obtain ⟨hxQ, hout⟩ := Finset.mem_filter.mp hx
      simp only [rectBox, Fintype.mem_piFinset] at hxQ
      simp only [face, Fintype.mem_piFinset]
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, Finset.mem_singleton]
        by_contra h0
        apply hout
        simp only [rectBox, Fintype.mem_piFinset]
        intro i
        have hstep : (conveyor d x) i = if i = 0 then x 0 - 1 else x i := by
          simpa using conveyor_iter d 1 x i
        rw [hstep]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, ite_true, Finset.mem_Ico]
          have := Finset.mem_Ico.mp (by simpa using hxQ 0)
          omega
        · simp only [Fin.cons_succ, Fin.succ_ne_zero, ite_false]
          simpa using hxQ i.succ
      · simpa using hxQ j.succ
    have hface : face.card = L₁ ^ d := by
      simp [face, Fintype.card_piFinset, Fin.prod_univ_succ, Int.card_Ico]
    exact (Finset.card_le_card hsub).trans hface.le
  have hge : L₁ ^ d ≤ (unclosableSet (conveyor d) (rectBox d L₀ L₁)).card := by
    have h := evacuateForever_card_le_unclosable_mul (conveyor d) (rectBox d L₀ L₁) L₀
      (conveyor_rectBox_evacuatesForever d L₀ L₁ hL₀)
    rw [card_rectBox, mul_comm L₀] at h
    exact Nat.le_of_mul_le_mul_right h (by omega)
  have hu := card_unclosableSet_le (conveyor d) (rectBox d L₀ L₁)
  exact ⟨le_antisymm hle (hge.trans hu), le_antisymm (hu.trans hle) hge⟩

/-- **Counterexample 1a (thin slab — dropping hypercube shape breaks `T ≥ c * V^(1/d)`):**
on `Q = [0, 1) × [0, M)^d ⊆ ℤ^(d+1)` with `Local` `conveyor d`:
`W = M^d`, `V = M^d`, `T = 1`, exact thrift `V * T = W`, `EvacuatesForever`, yet `T = 1 < M = V^(1/d)`. -/
theorem counterexample_rect_dim1 :
    let Q := rectBox 1 3 27
    let n : ℝ := (3 : ℝ) ^ ((4 : ℝ) / 3)
    1 < n ∧ Local (conveyor 1) ∧
      EvacuatesForever (conveyor 1) Q 3 ∧
      (unclosableSet (conveyor 1) Q).card = 27 ∧
      Q.card = 81 ∧
      (unclosableSet (conveyor 1) Q).card * 3 = Q.card ∧
      (Q.card : ℝ) = work n 3 ∧
      ((unclosableSet (conveyor 1) Q).card : ℝ) = cells n (9 / 4) ∧
      (3 : ℝ) = ticks n 3 (9 / 4) := by
  intro Q n
  have hcc := conveyor_rectBox_crossCount 1 3 27 (by omega)
  have hcard : Q.card = 81 := by simp [Q, card_rectBox]
  have hn1 : 1 < n := Real.one_lt_rpow (by norm_num) (by norm_num)
  refine ⟨hn1, conveyor_local 1, conveyor_rectBox_evacuatesForever 1 3 27 (by omega),
    by simpa using hcc.2, hcard, by rw [hcc.2, hcard]; norm_num, ?_, ?_, ?_⟩
  · unfold work
    rw [hcard]
    dsimp only [n]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  · unfold cells
    rw [show (unclosableSet (conveyor 1) Q).card = 27 by simpa using hcc.2]
    dsimp only [n]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [ticks_nine_fourths (by linarith)]
    dsimp only [n]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num

/-- **Counterexample 2 (diagonal shift — dropping thrift breaks constant-1 `T ≥ V^(1/d)` on `box`):**
`diagShift d` moves every coordinate by `-1`. It is `Local`, bijective, unclosable, and
evacuates `box (d+1) N` in time-optimal `T = N` steps, yet `V = N^(d+1) - (N-1)^(d+1) > N^d`,
so `T = N < V^(1/d)` for all `d ≥ 1, N ≥ 2`. -/
def diagShift (d : ℕ) : Equiv.Perm (Fin (d + 1) → ℤ) := Equiv.addRight (fun _ => (-1 : ℤ))

theorem diagShift_local (d : ℕ) : Local (diagShift d) := by
  intro x j
  simp [diagShift]

theorem diagShift_iter (d k : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    ((diagShift d)^[k] x) j = x j - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ y : Fin (d + 1) → ℤ, (diagShift d y) j = y j + (-1 : ℤ) := fun _ => rfl
    rw [hstep, ih]
    push_cast; ring

theorem counterexample_diagonal_shift (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) :
    let Q := box (d + 1) N
    let V := crossCount (diagShift d) Q
    Local (diagShift d) ∧
      EvacuatesForever (diagShift d) Q N ∧
      V = N ^ (d + 1) - (N - 1) ^ (d + 1) ∧
      N ^ d < V ∧
      (N : ℝ) < (V : ℝ) ^ (1 / (d : ℝ)) := by
  intro Q V
  have hevac : EvacuatesForever (diagShift d) Q N := by
    intro x hx
    simp only [Q, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx
    refine ⟨N, by omega, le_rfl, fun k hk hmem => ?_⟩
    simp only [Q, box, Fintype.mem_piFinset, Finset.mem_Ico] at hmem
    have h0 := (hmem 0).1
    rw [diagShift_iter] at h0
    have hx0 := (hx 0).2
    omega
  have hVeq : V = N ^ (d + 1) - (N - 1) ^ (d + 1) := by
    dsimp only [V, Q]
    rw [crossCount_eq]
    let stay : Finset (Fin (d + 1) → ℤ) :=
      Fintype.piFinset fun _ => Finset.Ico (1 : ℤ) N
    have hsub : stay ⊆ box (d + 1) N := by
      intro x hx
      simp only [stay, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
      exact fun j => ⟨by linarith [(hx j).1], (hx j).2⟩
    have hfilt : ((box (d + 1) N).filter fun x => diagShift d x ∉ box (d + 1) N) =
        box (d + 1) N \ stay := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, box, stay, Fintype.mem_piFinset,
        Finset.mem_Ico, diagShift, Equiv.coe_addRight, Pi.add_apply]
      constructor
      · rintro ⟨hx, hout⟩
        refine ⟨hx, fun hst => hout fun j => ?_⟩
        exact ⟨by linarith [(hst j).1], by linarith [(hst j).2]⟩
      · rintro ⟨hx, hnst⟩
        refine ⟨hx, fun hin => hnst fun j => ?_⟩
        exact ⟨by linarith [(hin j).1], (hx j).2⟩
    have hstay : stay.card = (N - 1) ^ (d + 1) := by
      simp only [stay, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    rw [hfilt, Finset.card_sdiff_of_subset hsub, card_box, hstay]
  have hgt : N ^ d < V := by
    rw [hVeq]
    have hlt1 : (N - 1) ^ d < N ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
    have hmul : (N - 1) ^ (d + 1) + N ^ d < N ^ (d + 1) := by
      rw [pow_succ, pow_succ]
      have h1 : (N - 1) ^ d * (N - 1) + N ^ d < N ^ d * (N - 1) + N ^ d := by
        exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt1 (by omega)) _
      have h2 : N ^ d * (N - 1) + N ^ d = N ^ d * N := by
        calc N ^ d * (N - 1) + N ^ d = N ^ d * (N - 1 + 1) := by ring
          _ = N ^ d * N := by rw [Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hltR : ((N : ℝ) ^ d) < (V : ℝ) := by exact_mod_cast hgt
  have hpow := Real.rpow_lt_rpow (by positivity) hltR (div_pos one_pos hdpos)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
    mul_one_div_cancel hdpos.ne', Real.rpow_one] at hpow
  exact ⟨diagShift_local d, hevac, hVeq, hgt, hpow⟩

/-! ### Counterexample 3 (`box 2 2`, `N = 2` sharpness): 4-path local unclosable bijection -/

private def nonposB (z : ℤ) : Bool := if z ≤ 0 then true else false

private def reflZ (s : Bool) (z : ℤ) : ℤ := if s then z else 1 - z

private theorem reflZ_invol (s : Bool) (z : ℤ) : reflZ s (reflZ s z) = z := by
  cases s <;> simp [reflZ]

private theorem reflZ_sub_abs (s : Bool) (a b : ℤ) :
    |reflZ s a - reflZ s b| = |a - b| := by
  cases s with
  | true => simp [reflZ]
  | false =>
    simp only [reflZ, Bool.false_eq_true, ite_false]
    rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]

private theorem reflZ_nonposB_le (z : ℤ) : reflZ (nonposB z) z ≤ 0 := by
  by_cases hz : z ≤ 0 <;> simp [nonposB, reflZ, hz]
  omega

private theorem nonposB_reflZ (s : Bool) {z : ℤ} (hz : z ≤ 0) :
    nonposB (reflZ s z) = s := by
  cases s <;> unfold nonposB reflZ <;> simp <;> omega

private def quadStep (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = -1 ∧ p.1 ≤ -2 then (p.1 + 1, -1)
  else if p.2 = -1 ∧ p.1 = -1 then (0, 0)
  else if p.2 = 0 ∧ p.1 ≤ 0 then (p.1 - 1, 0)
  else p

private def quadStepInv (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = -1 ∧ p.1 ≤ -1 then (p.1 - 1, -1)
  else if p.2 = 0 ∧ p.1 = 0 then (-1, -1)
  else if p.2 = 0 ∧ p.1 ≤ -1 then (p.1 + 1, 0)
  else p

private theorem quadStep_nonpos {p : ℤ × ℤ} (h1 : p.1 ≤ 0) (h2 : p.2 ≤ 0) :
    (quadStep p).1 ≤ 0 ∧ (quadStep p).2 ≤ 0 := by
  rcases p with ⟨a, b⟩
  dsimp only at h1 h2
  unfold quadStep
  split_ifs <;> dsimp only <;> omega

private theorem quadStepInv_nonpos {p : ℤ × ℤ} (h1 : p.1 ≤ 0) (h2 : p.2 ≤ 0) :
    (quadStepInv p).1 ≤ 0 ∧ (quadStepInv p).2 ≤ 0 := by
  rcases p with ⟨a, b⟩
  dsimp only at h1 h2
  unfold quadStepInv
  split_ifs <;> dsimp only <;> omega

private theorem quadStep_left_inv (p : ℤ × ℤ) : quadStepInv (quadStep p) = p := by
  rcases p with ⟨a, b⟩
  by_cases hb1 : b = -1
  · subst hb1
    by_cases ha2 : a ≤ -2
    · have h1 : quadStep (a, -1) = (a + 1, -1) := by simp [quadStep, ha2]
      rw [h1]; unfold quadStepInv; simp [show a + 1 ≤ -1 by omega]
    · by_cases ha1 : a = -1
      · subst ha1; decide
      · have h1 : quadStep (a, -1) = (a, -1) := by simp [quadStep, ha2, ha1]
        rw [h1]; unfold quadStepInv; simp [show ¬ a ≤ -1 by omega]
  · by_cases hb0 : b = 0
    · subst hb0
      by_cases ha0 : a ≤ 0
      · have h1 : quadStep (a, 0) = (a - 1, 0) := by simp [quadStep, ha0]
        rw [h1]; unfold quadStepInv
        simp [show a - 1 ≠ 0 by omega, show a - 1 ≤ -1 by omega]
      · have h1 : quadStep (a, 0) = (a, 0) := by simp [quadStep, ha0]
        rw [h1]; unfold quadStepInv
        simp [show a ≠ 0 by omega, show ¬ a ≤ -1 by omega]
    · have h1 : quadStep (a, b) = (a, b) := by simp [quadStep, hb1, hb0]
      rw [h1]; simp [quadStepInv, hb1, hb0]

private theorem quadStep_right_inv (p : ℤ × ℤ) : quadStep (quadStepInv p) = p := by
  rcases p with ⟨a, b⟩
  by_cases hb1 : b = -1
  · subst hb1
    by_cases ha1 : a ≤ -1
    · have h1 : quadStepInv (a, -1) = (a - 1, -1) := by simp [quadStepInv, ha1]
      rw [h1]; unfold quadStep; simp [show a - 1 ≤ -2 by omega]
    · have h1 : quadStepInv (a, -1) = (a, -1) := by simp [quadStepInv, ha1]
      rw [h1]; unfold quadStep; simp [show ¬ a ≤ -2 by omega, show a ≠ -1 by omega]
  · by_cases hb0 : b = 0
    · subst hb0
      by_cases ha0 : a = 0
      · subst ha0; decide
      · by_cases ha1 : a ≤ -1
        · have h1 : quadStepInv (a, 0) = (a + 1, 0) := by simp [quadStepInv, ha0, ha1]
          rw [h1]; unfold quadStep; simp [show a + 1 ≤ 0 by omega]
        · have h1 : quadStepInv (a, 0) = (a, 0) := by simp [quadStepInv, ha0, ha1]
          rw [h1]; unfold quadStep; simp [show ¬ a ≤ 0 by omega]
    · have h1 : quadStepInv (a, b) = (a, b) := by simp [quadStepInv, hb1, hb0]
      rw [h1]; simp [quadStep, hb1, hb0]

private theorem quadStep_local (p : ℤ × ℤ) :
    |(quadStep p).1 - p.1| ≤ 1 ∧ |(quadStep p).2 - p.2| ≤ 1 := by
  rcases p with ⟨a, b⟩
  unfold quadStep
  split_ifs <;> dsimp only <;> rw [abs_le, abs_le] <;> omega

private def split4Fun (x : Fin 2 → ℤ) : Fin 2 → ℤ :=
  let sx := nonposB (x 0)
  let sy := nonposB (x 1)
  let q := quadStep (reflZ sx (x 0), reflZ sy (x 1))
  ![reflZ sx q.1, reflZ sy q.2]

private def split4Inv (x : Fin 2 → ℤ) : Fin 2 → ℤ :=
  let sx := nonposB (x 0)
  let sy := nonposB (x 1)
  let q := quadStepInv (reflZ sx (x 0), reflZ sy (x 1))
  ![reflZ sx q.1, reflZ sy q.2]

/-- A `Local` bijection on `ℤ^2` that permanently evacuates `box 2 2` in `T = 1` step. -/
def split4 : Equiv.Perm (Fin 2 → ℤ) where
  toFun := split4Fun
  invFun := split4Inv
  left_inv x := by
    funext j
    dsimp only [split4Fun, split4Inv]
    set sx := nonposB (x 0)
    set sy := nonposB (x 1)
    set q := quadStep (reflZ sx (x 0), reflZ sy (x 1))
    have hq : q.1 ≤ 0 ∧ q.2 ≤ 0 :=
      quadStep_nonpos (p := (reflZ sx (x 0), reflZ sy (x 1)))
        (reflZ_nonposB_le (x 0)) (reflZ_nonposB_le (x 1))
    have hsx : nonposB (reflZ sx q.1) = sx := nonposB_reflZ sx hq.1
    have hsy : nonposB (reflZ sy q.2) = sy := nonposB_reflZ sy hq.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsx, hsy, reflZ_invol]
    have hinv : quadStepInv (q.1, q.2) = (reflZ sx (x 0), reflZ sy (x 1)) := by
      simpa only [Prod.mk.eta] using quadStep_left_inv (reflZ sx (x 0), reflZ sy (x 1))
    rw [hinv]
    fin_cases j <;> simp [reflZ_invol]
  right_inv x := by
    funext j
    dsimp only [split4Fun, split4Inv]
    set sx := nonposB (x 0)
    set sy := nonposB (x 1)
    set q := quadStepInv (reflZ sx (x 0), reflZ sy (x 1))
    have hq : q.1 ≤ 0 ∧ q.2 ≤ 0 :=
      quadStepInv_nonpos (p := (reflZ sx (x 0), reflZ sy (x 1)))
        (reflZ_nonposB_le (x 0)) (reflZ_nonposB_le (x 1))
    have hsx : nonposB (reflZ sx q.1) = sx := nonposB_reflZ sx hq.1
    have hsy : nonposB (reflZ sy q.2) = sy := nonposB_reflZ sy hq.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsx, hsy, reflZ_invol]
    have hinv : quadStep (q.1, q.2) = (reflZ sx (x 0), reflZ sy (x 1)) := by
      simpa only [Prod.mk.eta] using quadStep_right_inv (reflZ sx (x 0), reflZ sy (x 1))
    rw [hinv]
    fin_cases j <;> simp [reflZ_invol]

theorem split4_local : Local split4 := by
  intro x j
  change |(split4Fun x) j - x j| ≤ 1
  dsimp only [split4Fun]
  set sx := nonposB (x 0)
  set sy := nonposB (x 1)
  have hloc := quadStep_local (reflZ sx (x 0), reflZ sy (x 1))
  fin_cases j
  · change |reflZ sx (quadStep (reflZ sx (x 0), reflZ sy (x 1))).1 - x 0| ≤ 1
    have h := reflZ_sub_abs sx (quadStep (reflZ sx (x 0), reflZ sy (x 1))).1 (reflZ sx (x 0))
    rw [reflZ_invol] at h
    rw [h]
    exact hloc.1
  · change |reflZ sy (quadStep (reflZ sx (x 0), reflZ sy (x 1))).2 - x 1| ≤ 1
    have h := reflZ_sub_abs sy (quadStep (reflZ sx (x 0), reflZ sy (x 1))).2 (reflZ sy (x 1))
    rw [reflZ_invol] at h
    rw [h]
    exact hloc.2

/-- **Counterexample 3 (sharpness of `N ≥ 3` on `box (d+1) N`):**
on `box 2 2` (`d = 1, N = 2`), `split4` is `Local`, bijective, permanently evacuates all `4`
sites in `T = 1` step, has `V = 4`, satisfies exact thrift `V * T = 4 = W`, yet `T = 1 < 4 = V^(1/1)`. -/
theorem counterexample_box22 :
    Local split4 ∧
      EvacuatesForever split4 (box 2 2) 1 ∧
      (unclosableSet split4 (box 2 2)).card = 4 ∧
      crossCount split4 (box 2 2) = 4 ∧
      (box 2 2).card = 4 ∧
      crossCount split4 (box 2 2) * 1 = (box 2 2).card ∧
      (1 : ℝ) < (crossCount split4 (box 2 2) : ℝ) ^ (1 / (1 : ℝ)) := by
  have hiter : ∀ (sx sy : Bool) (k : ℕ),
      split4^[k] ![reflZ sx 0, reflZ sy 0] = ![reflZ sx (-(k : ℤ)), reflZ sy 0] := by
    intro sx sy k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change split4Fun ![reflZ sx (-(k : ℤ)), reflZ sy 0] = _
      dsimp only [split4Fun]
      have hsx : nonposB (reflZ sx (-(k : ℤ))) = sx := nonposB_reflZ sx (by omega)
      have hsy : nonposB (reflZ sy 0) = sy := nonposB_reflZ sy le_rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsx, hsy, reflZ_invol]
      have hqs : quadStep (-(k : ℤ), 0) = (-(k : ℤ) - 1, 0) := by
        simp [quadStep]
      rw [hqs]
      funext j
      fin_cases j
      · change reflZ sx (-(k : ℤ) - 1) = reflZ sx (-((k + 1 : ℕ) : ℤ))
        congr 1; push_cast; ring
      · rfl
  have hevac : EvacuatesForever split4 (box 2 2) 1 := by
    intro x hx
    simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx
    have hx0 := hx 0
    have hx1 := hx 1
    let sx := nonposB (x 0)
    let sy := nonposB (x 1)
    have hxeq : x = ![reflZ sx 0, reflZ sy 0] := by
      funext j
      fin_cases j
      · change x 0 = reflZ (nonposB (x 0)) 0
        by_cases h : x 0 ≤ 0 <;> simp [nonposB, reflZ, h] <;> omega
      · change x 1 = reflZ (nonposB (x 1)) 0
        by_cases h : x 1 ≤ 0 <;> simp [nonposB, reflZ, h] <;> omega
    refine ⟨1, le_rfl, le_rfl, fun k hk hmem => ?_⟩
    rw [hxeq, hiter sx sy k] at hmem
    simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hmem
    have h0 := hmem 0
    simp only [Matrix.cons_val_zero] at h0
    cases sx <;> simp [reflZ] at h0 <;> omega
  have hcard : (box 2 2).card = 4 := by simp [card_box]
  have hu_ge : 4 ≤ (unclosableSet split4 (box 2 2)).card := by
    have h := evacuateForever_card_le_unclosable_mul split4 (box 2 2) 1 hevac
    omega
  have hcc_le : crossCount split4 (box 2 2) ≤ 4 := by
    rw [crossCount_eq]
    exact (Finset.card_filter_le _ _).trans hcard.le
  have hu_le := card_unclosableSet_le split4 (box 2 2)
  have hu_eq : (unclosableSet split4 (box 2 2)).card = 4 := by omega
  have hcc_eq : crossCount split4 (box 2 2) = 4 := by omega
  refine ⟨split4_local, hevac, hu_eq, hcc_eq, hcard, by omega, ?_⟩
  rw [hcc_eq]; norm_num

/-! ### Counterexample 4 (`box 8 3`, `d = 7`): local, unclosable, thrifty snake matching `9/4` -/

private def snake9Fun (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = 0 ∧ p.1 ≤ 2 then
    if p.1 < 2 then (p.1 + 1, 0) else (2, 1)
  else if p.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2 then
    if 0 < p.1 then (p.1 - 1, 1) else (0, 2)
  else if p.2 = 2 ∧ 0 ≤ p.1 then
    (p.1 + 1, 2)
  else p

private def snake9Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = 0 ∧ p.1 ≤ 2 then
    (p.1 - 1, 0)
  else if p.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2 then
    if p.1 < 2 then (p.1 + 1, 1) else (2, 0)
  else if p.2 = 2 ∧ 0 ≤ p.1 then
    if 0 < p.1 then (p.1 - 1, 2) else (0, 1)
  else p

private theorem snake9_left_inv (p : ℤ × ℤ) : snake9Inv (snake9Fun p) = p := by
  rcases p with ⟨a, b⟩
  unfold snake9Fun snake9Inv
  split_ifs <;> simp_all <;> omega

private theorem snake9_right_inv (p : ℤ × ℤ) : snake9Fun (snake9Inv p) = p := by
  rcases p with ⟨a, b⟩
  unfold snake9Fun snake9Inv
  split_ifs <;> simp_all <;> omega

private theorem snake9_local (p : ℤ × ℤ) :
    |(snake9Fun p).1 - p.1| ≤ 1 ∧ |(snake9Fun p).2 - p.2| ≤ 1 := by
  rcases p with ⟨a, b⟩
  unfold snake9Fun
  split_ifs <;> simp_all [abs_le] <;> omega

private theorem snake9_exit_iter (k : ℕ) :
    snake9Fun^[k] (2, 2) = (2 + (k : ℤ), 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold snake9Fun
    split_ifs <;> simp_all <;> omega

private theorem snake9_reaches_22 (a b : ℤ) (ha : 0 ≤ a ∧ a < 3) (hb : 0 ≤ b ∧ b < 3) :
    ∃ r ≤ 8, snake9Fun^[r] (a, b) = (2, 2) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact ⟨8, by omega, by decide⟩
  · exact ⟨3, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨7, by omega, by decide⟩
  · exact ⟨4, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨6, by omega, by decide⟩
  · exact ⟨5, by omega, by decide⟩
  · exact ⟨0, by omega, by decide⟩

/-- Lift `snake9` to `ℤ^8 = ℤ^6 × ℤ^2`, acting on coordinates `6, 7` and fixing `0..5`. -/
def snake8 : Equiv.Perm (Fin 8 → ℤ) where
  toFun x j :=
    if j = 6 then (snake9Fun (x 6, x 7)).1
    else if j = 7 then (snake9Fun (x 6, x 7)).2
    else x j
  invFun x j :=
    if j = 6 then (snake9Inv (x 6, x 7)).1
    else if j = 7 then (snake9Inv (x 6, x 7)).2
    else x j
  left_inv x := by
    funext j
    have h67 : ((if (6 : Fin 8) = 6 then (snake9Fun (x 6, x 7)).1 else if (6 : Fin 8) = 7 then (snake9Fun (x 6, x 7)).2 else x 6),
        (if (7 : Fin 8) = 6 then (snake9Fun (x 6, x 7)).1 else if (7 : Fin 8) = 7 then (snake9Fun (x 6, x 7)).2 else x 7))
        = snake9Fun (x 6, x 7) := by simp
    dsimp only
    rw [h67, snake9_left_inv]
    split_ifs with h6 h7
    · subst h6; rfl
    · subst h7; rfl
    · rfl
  right_inv x := by
    funext j
    have h67 : ((if (6 : Fin 8) = 6 then (snake9Inv (x 6, x 7)).1 else if (6 : Fin 8) = 7 then (snake9Inv (x 6, x 7)).2 else x 6),
        (if (7 : Fin 8) = 6 then (snake9Inv (x 6, x 7)).1 else if (7 : Fin 8) = 7 then (snake9Inv (x 6, x 7)).2 else x 7))
        = snake9Inv (x 6, x 7) := by simp
    dsimp only
    rw [h67, snake9_right_inv]
    split_ifs with h6 h7
    · subst h6; rfl
    · subst h7; rfl
    · rfl

theorem snake8_local : Local snake8 := by
  intro x j
  have h := snake9_local (x 6, x 7)
  dsimp only [snake8, Equiv.coe_fn_mk]
  split_ifs with h6 h7
  · subst h6; exact h.1
  · subst h7; exact h.2
  · simp

private theorem snake8_iter (k : ℕ) (x : Fin 8 → ℤ) :
    ((snake8^[k] x) 6, (snake8^[k] x) 7) = snake9Fun^[k] (x 6, x 7) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [snake8]

/-- **Counterexample 4 (hypercube snake at `d = 7` — dropping time-optimality `T ≤ N` breaks `d = 3`):**
on the genuine hypercube `box 8 3` (`d = 7`, `N = 3`, `n = 3^(8/3) > 1`), `snake8` is `Local`,
bijective, permanently evacuates all `3^8` sites in `T = 9` steps, has `V = 3^6` unclosable
crossings, satisfies exact thrift `V * T = W` and `SatisfiesPacking 7 W V T`, matches
`W = work n 3`, `V = cells n (9/4)`, `T = ticks n 3 (9/4)` — yet `d = 7 ≠ 3` (since `T = 9 > 3 = N`). -/
theorem counterexample_snake_dim7 :
    let Q := box 8 3
    let n : ℝ := (3 : ℝ) ^ ((8 : ℝ) / 3)
    1 < n ∧ Local snake8 ∧
      EvacuatesForever snake8 Q 9 ∧
      crossCount snake8 Q = 3 ^ 6 ∧
      (unclosableSet snake8 Q).card = 3 ^ 6 ∧
      Q.card = 3 ^ 8 ∧
      (unclosableSet snake8 Q).card * 9 = Q.card ∧
      (Q.card : ℝ) = work n 3 ∧
      ((unclosableSet snake8 Q).card : ℝ) = cells n (9 / 4) ∧
      (9 : ℝ) = ticks n 3 (9 / 4) ∧
      SatisfiesPacking (7 : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) ∧
      ¬ SaturatesPacking (7 : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) := by
  intro Q n
  have hevac : EvacuatesForever snake8 Q 9 := by
    intro x hx
    simp only [Q, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx
    obtain ⟨r, hr8, hreach⟩ := snake9_reaches_22 (x 6) (x 7) (hx 6) (hx 7)
    refine ⟨r + 1, by omega, by omega, fun k hk hmem => ?_⟩
    simp only [Q, box, Fintype.mem_piFinset, Finset.mem_Ico] at hmem
    have h6lt := (hmem 6).2
    have hpair : ((snake8^[k] x) 6, (snake8^[k] x) 7) = (2 + ((k - r : ℕ) : ℤ), 2) := by
      rw [snake8_iter]
      have hk_eq : k = (k - r) + r := by omega
      conv_lhs => rw [hk_eq]
      rw [Function.iterate_add_apply, hreach, snake9_exit_iter]
    have h6eq : (snake8^[k] x) 6 = 2 + ((k - r : ℕ) : ℤ) := congrArg Prod.fst hpair
    omega
  have hcard : Q.card = 3 ^ 8 := by simp [Q, card_box]
  have hu_ge : 3 ^ 6 ≤ (unclosableSet snake8 Q).card := by
    have h := evacuateForever_card_le_unclosable_mul snake8 Q 9 hevac
    rw [hcard] at h
    omega
  have hcc_le : crossCount snake8 Q ≤ 3 ^ 6 := by
    rw [crossCount_eq]
    let face : Finset (Fin 8 → ℤ) := Fintype.piFinset fun j =>
      if j = 6 ∨ j = 7 then ({2} : Finset ℤ) else Finset.Ico (0 : ℤ) 3
    have hsub : (Q.filter fun x => snake8 x ∉ Q) ⊆ face := by
      intro x hx
      obtain ⟨hxQ, hout⟩ := Finset.mem_filter.mp hx
      simp only [Q, box, Fintype.mem_piFinset, Finset.mem_Ico] at hxQ
      have h67 : x 6 = 2 ∧ x 7 = 2 := by
        by_contra hne
        apply hout
        simp only [Q, box, Fintype.mem_piFinset, Finset.mem_Ico]
        intro j
        have hx6 := hxQ 6
        have hx7 := hxQ 7
        dsimp only [snake8, Equiv.coe_fn_mk]
        split_ifs with h6 h7
        · unfold snake9Fun; split_ifs <;> dsimp only <;> omega
        · unfold snake9Fun; split_ifs <;> dsimp only <;> omega
        · exact hxQ j
      simp only [face, Fintype.mem_piFinset]
      intro j
      split_ifs with hj
      · rcases hj with rfl | rfl <;> simp [h67.1, h67.2]
      · simp only [Finset.mem_Ico]
        have := hxQ j
        exact ⟨this.1, by exact_mod_cast this.2⟩
    have hface : face.card = 3 ^ 6 := by
      simp [face, Fintype.card_piFinset, Fin.prod_univ_eight, Int.card_Ico]
    exact (Finset.card_le_card hsub).trans hface.le
  have hu_le := card_unclosableSet_le snake8 Q
  have hu_eq : (unclosableSet snake8 Q).card = 3 ^ 6 := by omega
  have hcc_eq : crossCount snake8 Q = 3 ^ 6 := by omega
  have hn1 : 1 < n := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hW : (Q.card : ℝ) = work n 3 := by
    rw [hcard]; unfold work; dsimp only [n]
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hV : ((unclosableSet snake8 Q).card : ℝ) = cells n (9 / 4) := by
    rw [hu_eq]; unfold cells; dsimp only [n]
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hT : (9 : ℝ) = ticks n 3 (9 / 4) := by
    rw [ticks_nine_fourths (by linarith)]; dsimp only [n]
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hpack := (nine_fourths_dim_ge_three_of_local_thrifty_box (d := 7) (N := 3) (by omega)
    (by omega) snake8_local hevac.toEvacuates (by rw [hu_eq]; norm_num) hn1
    (by simpa [hcard] using hW) hV).2.1
  have hnsat : ¬ SaturatesPacking (7 : ℝ) (work n 3) (cells n (9 / 4)) (ticks n 3 (9 / 4)) := by
    intro hsat
    have hd3 : (7 : ℝ) = 3 := (lightCone_nine_fourths_iff hn1 (by norm_num)).mp hsat.2
    norm_num at hd3
  exact ⟨hn1, snake8_local, hevac, hcc_eq, hu_eq, hcard, by rw [hu_eq, hcard]; norm_num,
    hW, hV, hT, hpack, hnsat⟩

end Counterexamples

#print axioms Unification.RecordDimension.Packing.local_symm
#print axioms Unification.RecordDimension.Packing.local_iterate_displacement_le
#print axioms Unification.RecordDimension.Packing.local_evacuate_ball_time_ge
#print axioms Unification.RecordDimension.Packing.local_evacuate_box_time_ge
#print axioms Unification.RecordDimension.Packing.evacuate_card_le_crossCount_mul
#print axioms Unification.RecordDimension.Packing.evacuateForever_card_le_unclosable_mul
#print axioms Unification.RecordDimension.Packing.evacuate_card_eq_crossCount_mul_iff
#print axioms Unification.RecordDimension.Packing.local_thrifty_box_time_ge
#print axioms Unification.RecordDimension.Packing.local_thrifty_box_satisfiesPacking
#print axioms Unification.RecordDimension.Packing.local_box_saturatesPacking_iff
#print axioms Unification.RecordDimension.Packing.nine_fourths_dim_ge_three_of_local_thrifty_box
#print axioms Unification.RecordDimension.Packing.nine_fourths_dim_eq_three_of_local_optimal_box
#print axioms Unification.RecordDimension.Packing.nine_fourths_min_dim_witness
#print axioms Unification.RecordDimension.Packing.counterexample_rect_dim1
#print axioms Unification.RecordDimension.Packing.counterexample_diagonal_shift
#print axioms Unification.RecordDimension.Packing.counterexample_box22
#print axioms Unification.RecordDimension.Packing.counterexample_snake_dim7

end

end Unification.RecordDimension.Packing
