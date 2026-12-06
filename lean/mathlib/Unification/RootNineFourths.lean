import Whole.ZeitlinHardness
import Unification.OmegaMoves
import Unification.BlackHole
import Unification.Turbulence

/-!
# Re-rooting `turbulent_record_exceeds_horizon` from the `9/4` Matrix Exponent

`Unification.Spine.turbulent_record_exceeds_horizon` previously took `K41RecordAdequacy`
(`Re^(9/4) ≤ |record|`, embedded inside `Hinge.H1`) as an input and chained it in three
lines into `BlackHole.horizon_capacity_cap`.

This module re-roots that derivation from four explicit root premises:

- **(a) `LinearContains`**: the fluid bracket bilinear law linearly contains `n × n` matrix
  multiplication (mathlib-side counterpart of `WholeAndCuts.LinearContains`; discharged
  unconditionally below for the `N × N` matrix commutator whenever `2 * n ≤ N` via
  `OmegaMoves.matrixMul_restricts_commutator` and for the streamfunction-polarized
  Euler–Zeitlin bracket via `OmegaMoves.matrixMul_restricts_streamPolar`).
- **(b) `ExternalOmegaNineFourths`**: the matrix-multiplication bilinear rank lower bound
  `c * n^(9/4) ≤ Whole.separatedRank ℝ n` for `n ≥ n₀` (as used in `Whole.zeitlin_corollary_A`
  and `Unification.ZeitlinExcess.SquareNineFourths`).
- **(c) `PremiseP`**: each scalar product of a faithful bilinear algorithm for the fluid
  bracket is recorded as a distinct event in the finite spacetime record
  `record : Registration.Record Cell`.
- **(d) `ModeDictionary`**: one explicit dictionary relating the matrix side `n` to the
  Reynolds number `Re` via a general monotone function `n = f(Re)` (without hard-coding
  `f(Re) = Re`).

## Main results

1. **From (a)–(c) alone (no Reynolds number)**:
   `c * n^(9/4) ≤ Whole.separatedRank ℝ n ≤ record.card`
   (`record_card_ge_nine_fourths_of_root`).
2. **Adding (d) `ModeDictionary`**:
   `c * (dict.f Re)^(9/4) ≤ record.card` (`record_card_ge_of_modeDictionary`).
   Under `ModeDictionary` with `f(Re) = Re` (or `f(Re) = ⌈Re⌉₊`) and `1 ≤ c`,
   `K41RecordAdequacy` (`scaling.recordCells ≤ record.card`) is proved as a **theorem**
   (`k41RecordAdequacy_of_root`, `k41RecordAdequacy_of_ceilIdentity`) rather than assumed.
3. **Feeding into `BlackHole.horizon_capacity_cap`**:
   `turbulent_record_exceeds_horizon_of_root`, `turbulent_record_exceeds_horizon_of_identity`,
   and `commutator_turbulent_record_exceeds_horizon` derive the Bekenstein–Hawking entropy
   and Smarr heat exceedance from the root premises plus black-hole thermodynamics.
4. **Converse-direction honesty lemmas**:
   - Under `f(Re) = a * Re^α` (or any `f` with asymptotic exponent `α`), the derived
     `Re`-exponent is `(9/4) * α`, which equals `9/4` if and only if `α = 1`
     (`modeDictionary_power_bound`, `re_exponent_eq_nine_fourths_mul`,
     `re_exponent_eq_nine_fourths_iff`, `nat_re_exponent_eq_nine_fourths_mul`).
   - Without (d), no `Re`-power lower bound (and in particular not `K41RecordAdequacy`)
     follows from (a)–(c) (`no_re_bound_without_modeDictionary`,
     `no_k41_without_modeDictionary`).
   - Even with a strictly monotone unbounded power-law dictionary `f(Re) = ⌈Re^α⌉₊`,
     whenever `0 < α < 3/4`, an explicit faithful commutator step satisfies (a)–(d)
     with `record.card < Re^(9/4)` for all sufficiently large `Re`
     (`countermodel_under_subcritical_dictionary`).
-/

namespace Unification.RootNineFourths

open Filter Matrix Topology Whole
open Unification.Registration Unification.BlackHole Unification.Turbulence

/-! ## Section 1: Bilinear Algorithms and the Four Root Premises (a)–(d) -/

/-- A separated-product bilinear algorithm computing a bilinear law `law : A → B → C`
over a commutative ring `K` using `Fintype.card ι` scalar products `u i a * v i b`. -/
structure BilinearAlg (K : Type*) [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (law : A → B → C) (ι : Type) [Fintype ι] where
  /-- Left linear forms feeding each scalar product channel `i : ι`. -/
  u : ι → A →ₗ[K] K
  /-- Right linear forms feeding each scalar product channel `i : ι`. -/
  v : ι → B →ₗ[K] K
  /-- Output vectors recombining the `Fintype.card ι` scalar products. -/
  w : ι → C
  /-- Faithfulness: the algorithm computes `law a b` identically. -/
  sound : ∀ a b, law a b = ∑ i, (u i a * v i b) • w i

/-- Every `BilinearAlg` witnesses `Whole.Separated`. -/
theorem BilinearAlg.toSeparated {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {ι : Type} [Fintype ι]
    (alg : BilinearAlg K law ι) : Whole.Separated K law ι :=
  ⟨alg.u, alg.v, alg.w, alg.sound⟩

/-- **(a) Linear containment of bilinear laws** (mathlib-side counterpart of
`WholeAndCuts.LinearContains`): `law : A → B → C` linearly contains `sub : A' → B' → C'`
via linear encoders `encA`, `encB` and linear decoder `decC`. -/
structure LinearContains (K : Type*) [CommRing K]
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A']
    [AddCommGroup B'] [Module K B']
    [AddCommGroup C'] [Module K C']
    (law : A → B → C) (sub : A' → B' → C') where
  /-- Linear encoder on the left input space. -/
  encA : A' →ₗ[K] A
  /-- Linear encoder on the right input space. -/
  encB : B' →ₗ[K] B
  /-- Linear decoder on the output space. -/
  decC : C →ₗ[K] C'
  /-- Exact recovery of `sub` from `law` through `(encA, encB, decC)`. -/
  sound : ∀ a b, decC (law (encA a) (encB b)) = sub a b

/-- Linear containment of `n × n` matrix multiplication inside a bilinear law `law`. -/
abbrev LinearContainsMatMul (K : Type*) [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (law : A → B → C) (n : ℕ) :=
  LinearContains K law (Whole.matMul n K)

/-- Discharging premise (a) for the `N × N` matrix commutator `(A, B) ↦ A * B - B * A`:
whenever `2 * n ≤ N`, it linearly contains `n × n` matrix multiplication
(proved from `OmegaMoves.matrixMul_restricts_commutator`). -/
theorem commutator_linearContains_matMul {K : Type*} [CommRing K] {N n : ℕ} (hN : 2 * n ≤ N) :
    Nonempty (LinearContainsMatMul K (fun A B : Whole.Square N K => A * B - B * A) n) := by
  let I : Fin n ↪ Fin N :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by
      have hv := congrArg Fin.val h
      simpa using hv)⟩
  let J : Fin n ↪ Fin N :=
    ⟨fun j => ⟨n + j.val, by omega⟩, fun i j h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega)⟩
  have apart : ∀ i j, I i ≠ J j := fun i j h => by
    have hv : i.val = n + j.val := congrArg Fin.val h
    omega
  obtain ⟨L, R, D, hLRD⟩ := OmegaMoves.matrixMul_restricts_commutator (K := K) I J apart
  let U : Matrix (Fin n) (Fin N) K := Whole.rowSelector (R := K) I
  have hUU : U * Uᵀ = 1 := by
    ext i j
    rw [show U = Whole.rowSelector I from rfl, Whole.selected_rows]
    simp [Whole.rowSelector, I.injective.eq_iff, Matrix.one_apply, eq_comm]
  let padL : Whole.Square n K →ₗ[K] Matrix (Fin n) (Fin N) K :=
    { toFun := fun A => A * U
      map_add' := by intros; simp [Matrix.add_mul]
      map_smul' := by intros; simp }
  let padR : Whole.Square n K →ₗ[K] Matrix (Fin N) (Fin n) K :=
    { toFun := fun B => Uᵀ * B
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
  refine ⟨⟨L.comp padL, R.comp padR, D, fun A B => ?_⟩⟩
  change D (L (A * U) * R (Uᵀ * B) - R (Uᵀ * B) * L (A * U)) = A * B
  rw [hLRD (A * U) (Uᵀ * B)]
  calc
    (A * U) * (Uᵀ * B) = A * (U * Uᵀ) * B := by simp only [Matrix.mul_assoc]
    _ = A * B := by rw [hUU, Matrix.mul_one]

/-- Discharging premise (a) for the streamfunction-polarized Euler–Zeitlin fluid bracket
`(X, Y) ↦ [Δ X, Y] + [Δ Y, X]`: any `Whole.SideLift Δ I J` of side `m` yields a linear
containment of `m × m` matrix multiplication (via `OmegaMoves.matrixMul_restricts_streamPolar`). -/
theorem streamPolar_linearContains_matMul {K : Type*} [CommRing K] {N m : ℕ}
    (Δ : Whole.Square N K →ₗ[K] Whole.Square N K) (I J : Fin m → Fin N)
    (apart : ∀ i j, I i ≠ J j) (hj : Function.Injective J) (H : Whole.SideLift Δ I J) :
    Nonempty (LinearContainsMatMul K
      (fun X Y : Whole.Square N K =>
        Δ X * Y - Y * Δ X + (Δ Y * X - X * Δ Y)) m) := by
  obtain ⟨E, F, D, hEFD⟩ := OmegaMoves.matrixMul_restricts_streamPolar Δ I J apart hj H
  exact ⟨⟨E, F, D, hEFD⟩⟩

/-- **(b) External matrix-multiplication exponent lower bound (`ω = 9/4`)**:
every separated bilinear algorithm for `n × n` real matrix multiplication uses at least
`c * n^(9/4)` scalar products for all `n ≥ n₀` (external input matching
`Whole.zeitlin_corollary_A` at `c = 1, n₀ = 2` or OpenAI Thm 1.1 at `c = 1/2`). -/
structure ExternalOmegaNineFourths where
  /-- Leading positive constant `c > 0` in the `9/4` bilinear-rank floor. -/
  c : ℝ
  /-- Positivity of the leading constant. -/
  hc : 0 < c
  /-- Threshold matrix side `n₀` beyond which the lower bound holds. -/
  n₀ : ℕ
  /-- Matrix-multiplication bilinear rank lower bound `c * n^(9/4) ≤ R(MM_n)`. -/
  rankLower : ∀ n : ℕ, n₀ ≤ n → c * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (Whole.separatedRank ℝ n : ℝ)

/-- Unit-constant constructor matching `Whole.zeitlin_corollary_A` (`c = 1, n₀ = 2`). -/
def ExternalOmegaNineFourths.of_unit
    (h : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (Whole.separatedRank ℝ n : ℝ)) :
    ExternalOmegaNineFourths where
  c := 1
  hc := one_pos
  n₀ := 2
  rankLower n hn := by simpa only [one_mul] using h n hn

/-- **(c) Premise P (recording of scalar products)**:
each scalar product channel `i : ι` of a faithful bilinear algorithm `alg` for `law`
is mapped injectively into a distinct recorded event in `record : Registration.Record Cell`. -/
structure PremiseP {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {ι : Type} [Fintype ι]
    (alg : BilinearAlg K law ι) {Cell : Type*} (record : Registration.Record Cell) where
  /-- Recorded spacetime event associated with scalar product `i : ι`. -/
  event : ι → Cell
  /-- Every product's event is contained in the finite record. -/
  mem_record : ∀ i : ι, event i ∈ record
  /-- Distinct scalar products register distinct events. -/
  injective : Function.Injective event

/-- **(d) Mode dictionary** relating the matrix side `n : ℕ` of the fluid bracket to the
Reynolds number `Re : ℝ` via a general monotone map `f : ℝ → ℝ` on `(0, ∞)`: `n = f(Re)`.
The identity `f(Re) = Re` is NOT assumed here; it is one explicit specialization below. -/
structure ModeDictionary (n : ℕ) (Re : ℝ) where
  /-- Dictionary map `f` from Reynolds number `Re` to matrix side scale. -/
  f : ℝ → ℝ
  /-- Monotonicity of `f` on positive Reynolds numbers. -/
  f_mono : MonotoneOn f (Set.Ioi 0)
  /-- Nonnegativity of `f` on positive Reynolds numbers. -/
  f_nonneg : ∀ {r : ℝ}, 0 < r → 0 ≤ f r
  /-- Identification of the matrix side `n` with `f(Re)`. -/
  side_eq : (n : ℝ) = f Re

/-- Exact identity mode dictionary `f(Re) = Re` (when `(n : ℝ) = Re`). -/
def ModeDictionary.identity {n : ℕ} {Re : ℝ} (h : (n : ℝ) = Re) : ModeDictionary n Re where
  f := id
  f_mono := fun _ _ _ _ hle => hle
  f_nonneg := fun hr => hr.le
  side_eq := h

/-- Integer-ceiling identity mode dictionary `f(Re) = ⌈Re⌉₊`, valid at every real `Re > 0`
and satisfying `Re ≤ f(Re)`. -/
noncomputable def ModeDictionary.ceilIdentity (Re : ℝ) : ModeDictionary ⌈Re⌉₊ Re where
  f := fun r => (⌈r⌉₊ : ℝ)
  f_mono := fun _ _ _ _ hle => Nat.cast_le.mpr (Nat.ceil_mono hle)
  f_nonneg := fun _ => Nat.cast_nonneg _
  side_eq := rfl

/-- Power-law mode dictionary `f(Re) = Re^α` (`α > 0`), when `(n : ℝ) = Re^α`. -/
noncomputable def ModeDictionary.power {n : ℕ} {Re α : ℝ} (hα : 0 < α)
    (h : (n : ℝ) = Re ^ α) : ModeDictionary n Re where
  f := fun r => r ^ α
  f_mono := fun _ hx _ _ hle => Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hle hα.le
  f_nonneg := fun hr => Real.rpow_nonneg hr.le α
  side_eq := h

/-- Integer-ceiling power-law mode dictionary `f(Re) = ⌈Re^α⌉₊` (`α > 0`), valid at every
real `Re > 0`. -/
noncomputable def ModeDictionary.ceilPower (Re α : ℝ) (hα : 0 < α) :
    ModeDictionary ⌈Re ^ α⌉₊ Re where
  f := fun r => (⌈r ^ α⌉₊ : ℝ)
  f_mono := fun _ hx _ _ hle =>
    Nat.cast_le.mpr (Nat.ceil_mono (Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hle hα.le))
  f_nonneg := fun _ => Nat.cast_nonneg _
  side_eq := rfl

/-! ## Section 2: From (a)–(c) to `|record| ≥ R(MM_n) ≥ c · n^(9/4)` -/

/-- Pulling back a `BilinearAlg` along a `LinearContains` witness preserves the exact
product index type `ι` (and hence the scalar product count `Fintype.card ι`). -/
def BilinearAlg.pullback {K : Type*} [CommRing K]
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A']
    [AddCommGroup B'] [Module K B']
    [AddCommGroup C'] [Module K C']
    {law : A → B → C} {sub : A' → B' → C'} {ι : Type} [Fintype ι]
    (r : LinearContains K law sub) (alg : BilinearAlg K law ι) :
    BilinearAlg K sub ι where
  u i := (alg.u i).comp r.encA
  v i := (alg.v i).comp r.encB
  w i := r.decC (alg.w i)
  sound a b := by
    rw [← r.sound a b, alg.sound (r.encA a) (r.encB b), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl

/-- From (a) `LinearContainsMatMul`, every faithful bilinear algorithm for `law` uses at
least `Whole.separatedRank K n` scalar products. -/
theorem separatedRank_le_card_of_linearContains {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul K law n) (alg : BilinearAlg K law ι) :
    Whole.separatedRank K n ≤ Fintype.card ι :=
  Nat.sInf_le ⟨ι, inferInstance, rfl, (alg.pullback r).toSeparated⟩

/-- From (c) `PremiseP`, the finite record holds at least `Fintype.card ι` events. -/
theorem PremiseP.card_le {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {ι : Type} [Fintype ι]
    {alg : BilinearAlg K law ι} {Cell : Type*} {record : Registration.Record Cell}
    (P : PremiseP alg record) :
    Fintype.card ι ≤ record.card := by
  let f : ι → {c : Cell // c ∈ record} := fun i => ⟨P.event i, P.mem_record i⟩
  have hf : Function.Injective f := fun i j hij => P.injective (congrArg Subtype.val hij)
  calc
    Fintype.card ι ≤ Fintype.card {c : Cell // c ∈ record} := Fintype.card_le_of_injective f hf
    _ = record.card := Fintype.card_coe record

/-- Combining (a) and (c): every finite record capturing the scalar products of a faithful
bilinear step for `law` has cardinality at least `Whole.separatedRank K n`. -/
theorem record_card_ge_separatedRank {K : Type*} [CommRing K]
    {A B C : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul K law n) (alg : BilinearAlg K law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record) :
    Whole.separatedRank K n ≤ record.card :=
  (separatedRank_le_card_of_linearContains r alg).trans P.card_le

/-- **Root lower bound from (a)–(c) alone (no Reynolds number yet):**
`|record| ≥ R(MM_n) ≥ c · n^(9/4)`. -/
theorem record_card_ge_nine_fourths_of_root
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record) :
    ω.c * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (Whole.separatedRank ℝ n : ℝ) ∧
      (Whole.separatedRank ℝ n : ℝ) ≤ (record.card : ℝ) :=
  ⟨ω.rankLower n hn, Nat.cast_le.mpr (record_card_ge_separatedRank r alg P)⟩

/-- Combined inequality from (a)–(c): `c · n^(9/4) ≤ |record|`. -/
theorem record_card_ge_side_nine_fourths
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record) :
    ω.c * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (record.card : ℝ) :=
  let h := record_card_ge_nine_fourths_of_root r ω hn alg P
  h.1.trans h.2

/-! ## Section 3: Bringing in (d) `ModeDictionary`, `K41RecordAdequacy` as a Theorem, and the Horizon Inequality -/

/-- **Record count in terms of `Re` under a general `ModeDictionary`:**
from (a)–(d), `c · (f Re)^(9/4) ≤ |record|`. -/
theorem record_card_ge_of_modeDictionary
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {Re : ℝ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re) :
    ω.c * (dict.f Re) ^ ((9 : ℝ) / 4) ≤ (record.card : ℝ) := by
  rw [← dict.side_eq]
  exact record_card_ge_side_nine_fourths r ω hn alg P

/-- Monotonicity of the `ModeDictionary` lower bound in `Re`: for `0 < Re₁ ≤ Re₂`,
any faithful record at `Re₂` has size at least `c · (f Re₁)^(9/4)`. -/
theorem record_card_ge_of_modeDictionary_mono
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {Re₁ Re₂ : ℝ} {ι : Type} [Fintype ι]
    (hRe₁ : 0 < Re₁) (hle : Re₁ ≤ Re₂)
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re₂) :
    ω.c * (dict.f Re₁) ^ ((9 : ℝ) / 4) ≤ (record.card : ℝ) := by
  have hRe₂ : 0 < Re₂ := lt_of_lt_of_le hRe₁ hle
  have hf_le : dict.f Re₁ ≤ dict.f Re₂ :=
    dict.f_mono (Set.mem_Ioi.mpr hRe₁) (Set.mem_Ioi.mpr hRe₂) hle
  have hpow : (dict.f Re₁) ^ ((9 : ℝ) / 4) ≤ (dict.f Re₂) ^ ((9 : ℝ) / 4) :=
    Real.rpow_le_rpow (dict.f_nonneg hRe₁) hf_le (by norm_num)
  exact (mul_le_mul_of_nonneg_left hpow ω.hc.le).trans
    (record_card_ge_of_modeDictionary r ω hn alg P dict)

/-- Scaled `K41RecordAdequacy` from (a)–(d) for arbitrary `ω.c > 0`, whenever
`scaling.Re ≤ dict.f scaling.Re`: `c · N_K41(Re) ≤ |record|`. -/
theorem scaled_k41RecordAdequacy_of_root
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (scaling : Turbulence.KolmogorovScaling)
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n scaling.Re)
    (hdict : scaling.Re ≤ dict.f scaling.Re) :
    ω.c * scaling.recordCells ≤ (record.card : ℝ) := by
  rw [scaling.recordCells_eq_rpow]
  have hpow : scaling.Re ^ ((9 : ℝ) / 4) ≤ (dict.f scaling.Re) ^ ((9 : ℝ) / 4) :=
    Real.rpow_le_rpow scaling.hRe.le hdict (by norm_num)
  exact (mul_le_mul_of_nonneg_left hpow ω.hc.le).trans
    (record_card_ge_of_modeDictionary r ω hn alg P dict)

/-- **`K41RecordAdequacy` as a THEOREM (not an input):**
under premises (a)–(d) with `1 ≤ ω.c` (e.g. `ExternalOmegaNineFourths.of_unit`) and the
identity dictionary `f(Re) = Re`, every faithful step's record resolves at least the
Kolmogorov cell count `scaling.recordCells = Re^(9/4)`. -/
theorem k41RecordAdequacy_of_root
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (scaling : Turbulence.KolmogorovScaling)
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hc1 : 1 ≤ ω.c) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n scaling.Re)
    (hdict : dict.f scaling.Re = scaling.Re) :
    scaling.recordCells ≤ (record.card : ℝ) := by
  have hscaled := scaled_k41RecordAdequacy_of_root scaling r ω hn alg P dict hdict.ge
  have hpos : 0 ≤ scaling.recordCells := scaling.recordCells_pos.le
  nlinarith

/-- **`K41RecordAdequacy` as a THEOREM for any real `scaling.Re`:**
using the ceiling-identity dictionary `ModeDictionary.ceilIdentity scaling.Re`
(`n = ⌈Re⌉₊`, `f(Re) = ⌈Re⌉₊`) without requiring `Re ∈ ℕ`. -/
theorem k41RecordAdequacy_of_ceilIdentity
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {ι : Type} [Fintype ι]
    (scaling : Turbulence.KolmogorovScaling)
    (r : LinearContainsMatMul ℝ law ⌈scaling.Re⌉₊)
    (ω : ExternalOmegaNineFourths) (hc1 : 1 ≤ ω.c) (hn : ω.n₀ ≤ ⌈scaling.Re⌉₊)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record) :
    scaling.recordCells ≤ (record.card : ℝ) := by
  have hscaled :=
    scaled_k41RecordAdequacy_of_root scaling r ω hn alg P
      (ModeDictionary.ceilIdentity scaling.Re) (Nat.le_ceil scaling.Re)
  have hpos : 0 ≤ scaling.recordCells := scaling.recordCells_pos.le
  nlinarith

/-- **Re-rooted `turbulent_record_exceeds_horizon` (general `ModeDictionary`):**
derives the Schwarzschild horizon entropy and Smarr heat exceedance directly from the four
root premises (a)–(d) and `BlackHole.horizon_capacity_cap`, without assuming
`K41RecordAdequacy`. -/
theorem turbulent_record_exceeds_horizon_of_root
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {Re : ℝ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re)
    (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < ω.c * (dict.f Re) ^ ((9 : ℝ) / 4)) :
    BlackHole.bhEntropy pc M < (record.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < reg.recordHeat record :=
  (BlackHole.horizon_capacity_cap pc hM reg hTemp record).1
    (hcap.trans_le (record_card_ge_of_modeDictionary r ω hn alg P dict))

/-- **Re-rooted `turbulent_record_exceeds_horizon` under the identity dictionary `f(Re) = Re`:**
matches the exact conclusion and capacity threshold `bhBits < Re^(9/4)` of
`Spine.turbulent_record_exceeds_horizon`, with `K41RecordAdequacy` proved from (a)–(d)
rather than supplied as an input. -/
theorem turbulent_record_exceeds_horizon_of_identity
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {ι : Type} [Fintype ι]
    (scaling : Turbulence.KolmogorovScaling)
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hc1 : 1 ≤ ω.c) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n scaling.Re)
    (hdict : dict.f scaling.Re = scaling.Re)
    (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < scaling.Re ^ ((9 : ℝ) / 4)) :
    BlackHole.bhEntropy pc M < (record.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < reg.recordHeat record := by
  have hk41 : scaling.Re ^ ((9 : ℝ) / 4) ≤ (record.card : ℝ) := by
    rw [← scaling.recordCells_eq_rpow]
    exact k41RecordAdequacy_of_root scaling r ω hc1 hn alg P dict hdict
  exact (BlackHole.horizon_capacity_cap pc hM reg hTemp record).1 (hcap.trans_le hk41)

/-- **Concrete fluid-bracket specialization (matrix commutator):**
discharges premise (a) unconditionally via `commutator_linearContains_matMul` for the
`N × N` matrix commutator (`2 * n ≤ N`), leaving only (b) `ExternalOmegaNineFourths`,
(c) `PremiseP`, (d) `ModeDictionary`, and Schwarzschild horizon thermodynamics. -/
theorem commutator_turbulent_record_exceeds_horizon
    {N n : ℕ} (hN : 2 * n ≤ N) {Re : ℝ} {ι : Type} [Fintype ι]
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ (fun A B : Whole.Square N ℝ => A * B - B * A) ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re)
    (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < ω.c * (dict.f Re) ^ ((9 : ℝ) / 4)) :
    BlackHole.bhEntropy pc M < (record.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < reg.recordHeat record := by
  obtain ⟨r⟩ := commutator_linearContains_matMul (K := ℝ) hN
  exact turbulent_record_exceeds_horizon_of_root r ω hn alg P dict pc hM reg hTemp hcap

/-- **Contrapositive horizon cap on the mode dictionary:**
any faithful step registered within the Smarr thermal budget `reg.recordHeat record ≤ M c² / 2`
obeys `c · (f Re)^(9/4) ≤ bhBits pc M`. -/
theorem horizon_cap_bounds_modeDictionary
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {Re : ℝ} {ι : Type} [Fintype ι]
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re)
    (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hbudget : reg.recordHeat record ≤ BlackHole.massEnergy pc M / 2) :
    ω.c * (dict.f Re) ^ ((9 : ℝ) / 4) ≤ BlackHole.bhBits pc M :=
  (record_card_ge_of_modeDictionary r ω hn alg P dict).trans
    ((BlackHole.horizon_capacity_cap pc hM reg hTemp record).2 hbudget)

/-! ## Section 4: Converse-Direction Honesty Lemmas (Dependence on `ModeDictionary`) -/

/-- The composed `Re`-exponent `(9/4) * α` equals `9/4` if and only if `α = 1`. -/
theorem nine_fourths_mul_eq_iff (α : ℝ) :
    ((9 : ℝ) / 4) * α = (9 : ℝ) / 4 ↔ α = 1 := by
  constructor
  · intro h; linarith
  · rintro rfl; ring

/-- **Explicit power-law dependence on `ModeDictionary`:**
when `f(Re) = a * Re^α` (`a > 0`, `Re > 0`), the derived record lower bound has
`Re`-exponent `(9/4) * α` (not `9/4` unless `α = 1`). -/
theorem modeDictionary_power_bound
    {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    {law : A → B → C} {n : ℕ} {Re a α : ℝ} {ι : Type} [Fintype ι]
    (hRe : 0 < Re) (ha : 0 < a)
    (r : LinearContainsMatMul ℝ law n)
    (ω : ExternalOmegaNineFourths) (hn : ω.n₀ ≤ n)
    (alg : BilinearAlg ℝ law ι)
    {Cell : Type*} {record : Registration.Record Cell} (P : PremiseP alg record)
    (dict : ModeDictionary n Re)
    (hf : dict.f Re = a * Re ^ α) :
    ω.c * a ^ ((9 : ℝ) / 4) * Re ^ (((9 : ℝ) / 4) * α) ≤ (record.card : ℝ) := by
  have hbase := record_card_ge_of_modeDictionary r ω hn alg P dict
  rw [hf, Real.mul_rpow ha.le (Real.rpow_nonneg hRe.le α),
    ← Real.rpow_mul hRe.le, mul_comm α ((9 : ℝ) / 4), ← mul_assoc] at hbase
  exact hbase

/-- **Asymptotic exponent composition (real `Re → ∞`):**
if the mode dictionary `f` has `Re`-exponent `α` (`log (f Re) / log Re → α` with `f → ∞`)
and the matrix-side record/rank count `R` has side-exponent `9/4`
(`log (R s) / log s → 9/4`), then `Re ↦ R (f Re)` has `Re`-exponent `(9/4) * α`. -/
theorem re_exponent_eq_nine_fourths_mul {f R : ℝ → ℝ} {α : ℝ}
    (hf_top : Tendsto f atTop atTop)
    (hf_exp : Tendsto (fun Re : ℝ => Real.log (f Re) / Real.log Re) atTop (𝓝 α))
    (hR_exp : Tendsto (fun s : ℝ => Real.log (R s) / Real.log s) atTop (𝓝 ((9 : ℝ) / 4))) :
    Tendsto (fun Re : ℝ => Real.log (R (f Re)) / Real.log Re) atTop
      (𝓝 (((9 : ℝ) / 4) * α)) := by
  have hprod : Tendsto
      (fun Re : ℝ => (Real.log (R (f Re)) / Real.log (f Re)) * (Real.log (f Re) / Real.log Re))
      atTop (𝓝 (((9 : ℝ) / 4) * α)) :=
    (hR_exp.comp hf_top).mul hf_exp
  refine hprod.congr' ?_
  filter_upwards [hf_top.eventually (eventually_gt_atTop (1 : ℝ))] with Re hgt
  have hlog_ne : Real.log (f Re) ≠ 0 := (Real.log_pos hgt).ne'
  field_simp [hlog_ne]

/-- Under the hypotheses of `re_exponent_eq_nine_fourths_mul`, the asymptotic `Re`-exponent
equals `9/4` if and only if the dictionary `f` has exponent `α = 1`. -/
theorem re_exponent_eq_nine_fourths_iff {f R : ℝ → ℝ} {α : ℝ}
    (hf_top : Tendsto f atTop atTop)
    (hf_exp : Tendsto (fun Re : ℝ => Real.log (f Re) / Real.log Re) atTop (𝓝 α))
    (hR_exp : Tendsto (fun s : ℝ => Real.log (R s) / Real.log s) atTop (𝓝 ((9 : ℝ) / 4))) :
    Tendsto (fun Re : ℝ => Real.log (R (f Re)) / Real.log Re) atTop (𝓝 ((9 : ℝ) / 4)) ↔
      α = 1 := by
  have hlim := re_exponent_eq_nine_fourths_mul hf_top hf_exp hR_exp
  constructor
  · intro h94
    have heq : ((9 : ℝ) / 4) * α = (9 : ℝ) / 4 := tendsto_nhds_unique hlim h94
    exact (nine_fourths_mul_eq_iff α).mp heq
  · rintro rfl
    simpa only [mul_one] using hlim

/-- **Discrete `ℕ`-indexed exponent composition for `Whole.separatedRank ℝ`:**
if a matrix-side dictionary `n : ℕ → ℕ` grows with `Re`-exponent `α` (`log (n k) / log k → α`)
and `Whole.separatedRank ℝ` has exponent `9/4`, then `k ↦ Whole.separatedRank ℝ (n k)` has
`Re`-exponent `(9/4) * α` (which equals `9/4` iff `α = 1`). -/
theorem nat_re_exponent_eq_nine_fourths_mul {n : ℕ → ℕ} {α : ℝ}
    (hn_top : Tendsto n atTop atTop)
    (hn_exp : Tendsto (fun k : ℕ => Real.log (n k : ℝ) / Real.log (k : ℝ)) atTop (𝓝 α))
    (hR_exp : Tendsto (fun m : ℕ => Real.log (Whole.separatedRank ℝ m : ℝ) / Real.log (m : ℝ))
      atTop (𝓝 ((9 : ℝ) / 4))) :
    Tendsto (fun k : ℕ => Real.log (Whole.separatedRank ℝ (n k) : ℝ) / Real.log (k : ℝ))
      atTop (𝓝 (((9 : ℝ) / 4) * α)) := by
  have hprod : Tendsto
      (fun k : ℕ =>
        (Real.log (Whole.separatedRank ℝ (n k) : ℝ) / Real.log (n k : ℝ)) *
          (Real.log (n k : ℝ) / Real.log (k : ℝ)))
      atTop (𝓝 (((9 : ℝ) / 4) * α)) :=
    (hR_exp.comp hn_top).mul hn_exp
  refine hprod.congr' ?_
  filter_upwards [hn_top.eventually (eventually_ge_atTop 2)] with k hk
  have hgt : (1 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 1 < n k)
  have hlog_ne : Real.log (n k : ℝ) ≠ 0 := (Real.log_pos hgt).ne'
  field_simp [hlog_ne]

/-- Schoolbook bilinear algorithm for the `N × N` matrix commutator `(A, B) ↦ A * B - B * A`
using `2 * N ^ 3` scalar products (`(Fin N × Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)`). -/
def commutatorNaiveAlg (K : Type*) [CommRing K] (N : ℕ) :
    BilinearAlg K (fun A B : Whole.Square N K => A * B - B * A)
      ((Fin N × Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)) where
  u := Sum.elim
    (fun t => Matrix.entryLinearMap K K t.1 t.2.1)
    (fun t => Matrix.entryLinearMap K K t.2.1 t.2.2)
  v := Sum.elim
    (fun t => Matrix.entryLinearMap K K t.2.1 t.2.2)
    (fun t => Matrix.entryLinearMap K K t.1 t.2.1)
  w := Sum.elim
    (fun t => Matrix.single t.1 t.2.2 (1 : K))
    (fun t => -(Matrix.single t.1 t.2.2 (1 : K)))
  sound A B := by
    have hmul : ∀ X Y : Whole.Square N K,
        X * Y = ∑ t : Fin N × Fin N × Fin N,
          (Matrix.entryLinearMap K K t.1 t.2.1 X * Matrix.entryLinearMap K K t.2.1 t.2.2 Y) •
            Matrix.single t.1 t.2.2 (1 : K) := by
      intro X Y
      ext i j
      simp only [Matrix.mul_apply, Matrix.entryLinearMap_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
        Fintype.sum_prod_type, ite_and]
      symm
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp only [eq_self, ite_true]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp only [eq_self, ite_true]
        · intro c _ hc; simp only [hc, ite_false]
      · intro r _ hr; simp only [hr, ite_false, Finset.sum_const_zero]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have h1 := hmul A B
    have h2 := hmul B A
    have h2' : B * A = ∑ t : Fin N × Fin N × Fin N,
        (Matrix.entryLinearMap K K t.2.1 t.2.2 A * Matrix.entryLinearMap K K t.1 t.2.1 B) •
          Matrix.single t.1 t.2.2 (1 : K) := by
      rw [h2]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm]
    rw [← h1, ← h2']

/-- Cardinality of the schoolbook commutator algorithm's product set is `2 * N ^ 3`. -/
theorem commutatorNaiveAlg_card (N : ℕ) :
    Fintype.card ((Fin N × Fin N × Fin N) ⊕ (Fin N × Fin N × Fin N)) = 2 * N ^ 3 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Helper: construct a valid `Turbulence.KolmogorovScaling` at any `Re > 0`. -/
noncomputable def witnessKolmogorovScaling {Re : ℝ} (hRe : 0 < Re) :
    Turbulence.KolmogorovScaling where
  L := Re ^ ((3 : ℝ) / 4)
  η := 1
  Re := Re
  hL := Real.rpow_pos_of_pos hRe _
  hη := one_pos
  hRe := hRe
  k41_scale := div_one _

/-- **Converse-direction honesty (non-derivability without `ModeDictionary`):**
given ANY `ω : ExternalOmegaNineFourths`, ANY positive exponent `β > 0`, and ANY positive
constant `κ > 0`, there exist a matrix side `n ≥ ω.n₀`, a concrete fluid bracket (the
`(2 * n) × (2 * n)` commutator) satisfying (a) `LinearContainsMatMul`, a faithful
`BilinearAlg`, a finite record satisfying (c) `PremiseP`, and a valid
`Turbulence.KolmogorovScaling` such that `(record.card : ℝ) < κ * scaling.Re ^ β`.

Thus (a)–(c) alone cannot prove ANY positive-power `Re`-lower bound without (d). -/
theorem no_re_bound_without_modeDictionary
    (ω : ExternalOmegaNineFourths) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    ∃ (n : ℕ) (_ : ω.n₀ ≤ n)
      (ι : Type) (_ : Fintype ι)
      (alg : BilinearAlg ℝ (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) ι)
      (record : Registration.Record ι)
      (scaling : Turbulence.KolmogorovScaling),
      Nonempty (LinearContainsMatMul ℝ (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) n) ∧
      Nonempty (PremiseP alg record) ∧
      (record.card : ℝ) < κ * scaling.Re ^ β := by
  let n : ℕ := max ω.n₀ 2
  have hn : ω.n₀ ≤ n := le_max_left _ _
  let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
    (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
  let alg := commutatorNaiveAlg ℝ (2 * n)
  let record : Registration.Record ι := Finset.univ
  have hP : PremiseP alg record := ⟨id, fun i => Finset.mem_univ i, Function.injective_id⟩
  let target : ℝ := ((record.card : ℝ) + 1) / κ
  have htarget_pos : 0 < target := div_pos (by positivity) hκ
  let Re : ℝ := target ^ β⁻¹
  have hRe_pos : 0 < Re := Real.rpow_pos_of_pos htarget_pos _
  refine ⟨n, hn, ι, inferInstance, alg, record, witnessKolmogorovScaling hRe_pos,
    commutator_linearContains_matMul (K := ℝ) (le_refl (2 * n)), ⟨hP⟩, ?_⟩
  change (record.card : ℝ) < κ * Re ^ β
  have hpow : Re ^ β = target := by
    dsimp [Re]
    rw [← Real.rpow_mul htarget_pos.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  rw [hpow]
  have hmul : κ * target = (record.card : ℝ) + 1 := by
    dsimp [target]
    field_simp [hκ.ne']
  linarith

/-- **Honesty corollary (`K41RecordAdequacy` is unprovable from (a)–(c) alone):**
for any `ω : ExternalOmegaNineFourths`, there is a faithful commutator step satisfying
(a), (b), (c) and a valid `Turbulence.KolmogorovScaling` with `record.card < scaling.recordCells`. -/
theorem no_k41_without_modeDictionary (ω : ExternalOmegaNineFourths) :
    ∃ (n : ℕ) (_ : ω.n₀ ≤ n)
      (ι : Type) (_ : Fintype ι)
      (alg : BilinearAlg ℝ (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) ι)
      (record : Registration.Record ι)
      (scaling : Turbulence.KolmogorovScaling),
      Nonempty (LinearContainsMatMul ℝ (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) n) ∧
      Nonempty (PremiseP alg record) ∧
      (record.card : ℝ) < scaling.recordCells := by
  obtain ⟨n, hn, ι, hι, alg, record, scaling, hr, hP, hlt⟩ :=
    no_re_bound_without_modeDictionary ω (κ := 1) (β := (9 : ℝ) / 4) one_pos (by norm_num)
  refine ⟨n, hn, ι, hι, alg, record, scaling, hr, hP, ?_⟩
  rw [scaling.recordCells_eq_rpow]
  simpa only [one_mul] using hlt

/-- **Subcritical-dictionary countermodel:**
even WITH a strictly monotone unbounded power-law dictionary `f(Re) = ⌈Re^α⌉₊`, whenever
`0 < α < 3/4`, there is a threshold `Re₀ > 0` such that at every `Re ≥ Re₀`, the naive
faithful `(2 * ⌈Re^α⌉₊) × (2 * ⌈Re^α⌉₊)` commutator step satisfies ALL FOUR premises
(a), (b), (c), and (d) (`ModeDictionary ⌈Re^α⌉₊ Re`), yet `record.card < Re^(9/4)`. -/
theorem countermodel_under_subcritical_dictionary
    (ω : ExternalOmegaNineFourths) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < (3 : ℝ) / 4) :
    ∃ Re₀ : ℝ, 0 < Re₀ ∧ ∀ Re : ℝ, Re₀ ≤ Re →
      let n := ⌈Re ^ α⌉₊
      let ι := (Fin (2 * n) × Fin (2 * n) × Fin (2 * n)) ⊕
        (Fin (2 * n) × Fin (2 * n) × Fin (2 * n))
      let alg := commutatorNaiveAlg ℝ (2 * n)
      let record : Registration.Record ι := Finset.univ
      ω.n₀ ≤ n ∧
      Nonempty (LinearContainsMatMul ℝ (fun A B : Whole.Square (2 * n) ℝ => A * B - B * A) n) ∧
      Nonempty (PremiseP alg record) ∧
      Nonempty (ModeDictionary n Re) ∧
      (record.card : ℝ) < Re ^ ((9 : ℝ) / 4) := by
  have hgap : 0 < (9 : ℝ) / 4 - 3 * α := by linarith
  let B₁ : ℝ := (max (ω.n₀ : ℝ) 1) ^ α⁻¹
  let B₂ : ℝ := (129 : ℝ) ^ (((9 : ℝ) / 4 - 3 * α)⁻¹)
  let Re₀ : ℝ := max (max B₁ B₂) 1
  have hRe₀_pos : 0 < Re₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Re₀, hRe₀_pos, fun Re hRe => ?_⟩
  have hRe_ge1 : (1 : ℝ) ≤ Re := le_trans (le_max_right _ _) hRe
  have hRe_pos : 0 < Re := lt_of_lt_of_le one_pos hRe_ge1
  have hRe_geB₁ : B₁ ≤ Re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRe
  have hRe_geB₂ : B₂ ≤ Re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRe
  have hpow_ge : max (ω.n₀ : ℝ) 1 ≤ Re ^ α := by
    have hm_pos : 0 < max (ω.n₀ : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hB₁_pos : 0 ≤ B₁ := Real.rpow_nonneg hm_pos.le _
    calc
      max (ω.n₀ : ℝ) 1 = B₁ ^ α := by
        dsimp [B₁]
        rw [← Real.rpow_mul hm_pos.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
      _ ≤ Re ^ α := Real.rpow_le_rpow hB₁_pos hRe_geB₁ hα_pos.le
  have hpow_ge1 : (1 : ℝ) ≤ Re ^ α := le_trans (le_max_right _ _) hpow_ge
  have hn_ge : ω.n₀ ≤ ⌈Re ^ α⌉₊ :=
    Nat.cast_le.mp ((le_max_left (ω.n₀ : ℝ) 1).trans (hpow_ge.trans (Nat.le_ceil (Re ^ α))))
  have hceil_le : (⌈Re ^ α⌉₊ : ℝ) ≤ 2 * Re ^ α := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hRe_pos.le α)
    linarith
  have h129_le : (129 : ℝ) ≤ Re ^ ((9 : ℝ) / 4 - 3 * α) := by
    have hB₂_nonneg : 0 ≤ B₂ := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 129) _
    calc
      (129 : ℝ) = B₂ ^ ((9 : ℝ) / 4 - 3 * α) := by
        dsimp [B₂]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 129),
          inv_mul_cancel₀ hgap.ne', Real.rpow_one]
      _ ≤ Re ^ ((9 : ℝ) / 4 - 3 * α) := Real.rpow_le_rpow hB₂_nonneg hRe_geB₂ hgap.le
  refine ⟨hn_ge,
    commutator_linearContains_matMul (K := ℝ) (le_refl (2 * ⌈Re ^ α⌉₊)),
    ⟨⟨id, fun i => Finset.mem_univ i, Function.injective_id⟩⟩,
    ⟨ModeDictionary.ceilPower Re α hα_pos⟩, ?_⟩
  have hcard :
      ((Finset.univ : Registration.Record
        ((Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊)) ⊕
         (Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊) × Fin (2 * ⌈Re ^ α⌉₊)))).card : ℝ) =
        16 * (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) := by
    rw [Finset.card_univ, commutatorNaiveAlg_card (2 * ⌈Re ^ α⌉₊)]
    push_cast
    ring
  rw [hcard]
  have hcube : (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) ≤ 8 * Re ^ (3 * α) := by
    have h1 : (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) ≤ (2 * Re ^ α) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le 3
    have h2 : (2 * Re ^ α) ^ (3 : ℕ) = 8 * (Re ^ α) ^ (3 : ℕ) := by ring
    have h3 : (Re ^ α) ^ (3 : ℕ) = Re ^ (3 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRe_pos.le]
      congr 1
      ring
    linarith
  have h3α_pos : 0 < Re ^ (3 * α) := Real.rpow_pos_of_pos hRe_pos _
  have hsplit : Re ^ ((9 : ℝ) / 4) = Re ^ ((9 : ℝ) / 4 - 3 * α) * Re ^ (3 * α) := by
    rw [← Real.rpow_add hRe_pos]
    congr 1
    ring
  calc
    16 * (⌈Re ^ α⌉₊ : ℝ) ^ (3 : ℕ) ≤ 16 * (8 * Re ^ (3 * α)) := by linarith
    _ = 128 * Re ^ (3 * α) := by ring
    _ < 129 * Re ^ (3 * α) := by linarith
    _ ≤ Re ^ ((9 : ℝ) / 4 - 3 * α) * Re ^ (3 * α) :=
      mul_le_mul_of_nonneg_right h129_le h3α_pos.le
    _ = Re ^ ((9 : ℝ) / 4) := hsplit.symm

end Unification.RootNineFourths

-- Foundation audit for every theorem proved in Unification.RootNineFourths
#print axioms Unification.RootNineFourths.BilinearAlg.toSeparated
#print axioms Unification.RootNineFourths.commutator_linearContains_matMul
#print axioms Unification.RootNineFourths.streamPolar_linearContains_matMul
#print axioms Unification.RootNineFourths.separatedRank_le_card_of_linearContains
#print axioms Unification.RootNineFourths.PremiseP.card_le
#print axioms Unification.RootNineFourths.record_card_ge_separatedRank
#print axioms Unification.RootNineFourths.record_card_ge_nine_fourths_of_root
#print axioms Unification.RootNineFourths.record_card_ge_side_nine_fourths
#print axioms Unification.RootNineFourths.record_card_ge_of_modeDictionary
#print axioms Unification.RootNineFourths.record_card_ge_of_modeDictionary_mono
#print axioms Unification.RootNineFourths.scaled_k41RecordAdequacy_of_root
#print axioms Unification.RootNineFourths.k41RecordAdequacy_of_root
#print axioms Unification.RootNineFourths.k41RecordAdequacy_of_ceilIdentity
#print axioms Unification.RootNineFourths.turbulent_record_exceeds_horizon_of_root
#print axioms Unification.RootNineFourths.turbulent_record_exceeds_horizon_of_identity
#print axioms Unification.RootNineFourths.commutator_turbulent_record_exceeds_horizon
#print axioms Unification.RootNineFourths.horizon_cap_bounds_modeDictionary
#print axioms Unification.RootNineFourths.nine_fourths_mul_eq_iff
#print axioms Unification.RootNineFourths.modeDictionary_power_bound
#print axioms Unification.RootNineFourths.re_exponent_eq_nine_fourths_mul
#print axioms Unification.RootNineFourths.re_exponent_eq_nine_fourths_iff
#print axioms Unification.RootNineFourths.nat_re_exponent_eq_nine_fourths_mul
#print axioms Unification.RootNineFourths.commutatorNaiveAlg_card
#print axioms Unification.RootNineFourths.no_re_bound_without_modeDictionary
#print axioms Unification.RootNineFourths.no_k41_without_modeDictionary
#print axioms Unification.RootNineFourths.countermodel_under_subcritical_dictionary
