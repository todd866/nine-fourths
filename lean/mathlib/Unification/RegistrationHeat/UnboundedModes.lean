import Unification.RegistrationHeat.CutStationarity
import Unification.RegistrationHeat.FoldThermo
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Unboundedly many modes: the whole-link equation with its remainder

Section AH of `docs/REGISTRATION_HEAT.md`. Rung: finite matter sectors (density matrices on finite
index types), taken along a family whose charge grows without bound; the family is Y's prime cuts
(`FoldThermo.Config S N`: primes in `S`, occupations up to `N`, energy `Σ n_p log p`). The infinite
object is not built here.

**§1. The matter sector as a prime cut, with its boost charge.** `gibbsBoost`: the cut's state at
`β = 2πu/ħ` satisfies `ModularIsBoost` with boost charge `B = u H` (`u` the boost charge per unit of
`log p`, an action). `modEnergy_moved`: the modular energy a change moves is `β Δ⟨H⟩`.

**§2. The charge grows without bound (step 1).** For every state the energy lies between the least
and the greatest configuration energy (`energy_le_of_le`, `le_energy_of_le`); every value from the
reference up to the top is reached by a diagonal state (`reach`). On the prime cut the top is
`N Σ_{p∈S} log p` (`cutEnergy_top`) and, for `β ≥ 0`, the reference sits at most half way
(`meanE_le_half`, from the reflection `n_p ↦ N − n_p` and `d⟨H⟩/dβ = −Var ≤ 0`), so the charge the
cut can take on is at least `(N/2) Σ_{p∈S} log p ≥ (N/2)|S| log 2` (`capacity_cut`). A rest frame
with time component `u⁰ ≤ γ` asks at most `γ² Σ|T_ab| + |X|` (`restFrame_quad_le`), so a member with
`N ≥ 2 coef (γ² Σ|T_ab| + |X|) / (u Σ log p)` carries every such frame (`carries_frames`). Every rest
frame at once needs `N = ∞` (`CutStationarity.finite_charge_forces_vacuum`).

**§3. The whole-link equation (step 2).** `WholeLinkBall`: a ball whose link sector starts maximally
mixed and whose matter sector changes by a reversible change of the ball from a product state to a
product state, in each rest frame. THEOREMS: `whole_link_equation` (`E k = (2π/ħ) Δ⟨B⟩ − D` exactly,
`k` the links lost, under `SectorIsArea`); `links_only_lost`; `energy_condition` (`T_ab u^a u^b + X ≥
0` in every rest frame); `einstein_remainder`: `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ (τ + 4ħG D)/coef`;
`einstein_of_uniform_remainder`: with `D` bounded over all rest frames, Einstein's equation holds
exactly with `Λ` fixed to within `(τ + 4ħG D_max)/coef`; `whole_link_finite_vacuum`: for a finite
matter sector, `BallModularEnergy` in every rest frame forces `T ∝ g`.

**§4. The remainder (step 3).** `tilt_regime`: on any finite cut, for `0 ≤ Q` inside an explicit
window there is a state moving modular energy `Q` with `0 ≤ D ≤ Q²/C`, `C = β² Var_β(H)` the heat
capacity: the remainder is small exactly where `Q ≪ C`. `relEnt_ge`, `remainder_needs_room`: for
any cut with energies `≥ 0` and `Z(β) ≥ 1`, and any hotter `β₁ ≤ β`,
`β₁ D ≥ (β − β₁) ΔS − β ln Z(β₁)`: a small remainder needs `ln Z(β₁)` of the order of the entropy
moved. `prime_cold_obstruction`: on the prime cuts, for `1 < β₁ ≤ β`, `ln Z(β₁) ≤ ln ζ(β₁)` uniformly
in `N` and `S`, so on the cold side the remainder is bounded below by a fixed fraction of the
entropy moved. `two_pi_obstruction`, `two_pi_third`: at `β = 2π`, whenever the matter takes at
least `ln 2`, `D ≥ ΔS/3`, for every prime cut. `prime_ball_obstruction`: in the whole-link ball,
`D ≥ E k / 3`. OBSTRUCTION, reported as such.

**§5. The unit (step 4).** `gibbsBoost` at `u = ħ` (one unit of the oscillators' parameter per
radian of boost) is `β = 2π`, on the cold side (`two_pi_cold`); at `u = ħ/2π` it is `β = 1`, the
transition (`unit_turn_transition`). Both are arithmetic; which unit is right is a READING, not
derived.
-/

namespace Unification.RegistrationCore.UnboundedModes

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.FoldThermo
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The matter sector: a cut's state with its boost charge -/

section Boost

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem ham_isHermitian (E : ι → ℝ) : (ham E).IsHermitian := by
  rw [ham, isHermitian_diagonal_iff]; intro c; exact Complex.conj_ofReal _

/-- **THEOREM** (`ModularIsBoost` for a cut's state). The state at `β = 2πu/ħ` has modular
Hamiltonian `(2π/ħ) B + ln Z`, with boost charge `B = H_u := diag(u E)`: `u` is the boost charge
(an action) per unit of energy `E`. The clock rate `κ` is set to `1`; nothing here uses it. -/
def gibbsBoost (E : ι → ℝ) {ħ : ℝ} (hħ : 0 < ħ) (u : ℝ) :
    ModularIsBoost (gibbs E (2 * Real.pi * u / ħ)) where
  ħ := ħ
  ħ_pos := hħ
  κ := 1
  κ_pos := one_pos
  boost := ham fun c => u * E c
  boost_isHermitian := ham_isHermitian _
  shift := Real.log (partition E (2 * Real.pi * u / ħ))
  modHam_eq := by
    rw [modHam_gibbs]
    congr 1
    ext c c'
    by_cases h : c = c'
    · subst h; simp [ham]; field_simp
    · simp [ham, h]

theorem boostCharge_gibbsBoost (E : ι → ℝ) {ħ : ℝ} (hħ : 0 < ħ) (u : ℝ) (σ : DensityMatrix ι) :
    boostCharge (gibbsBoost E hħ u) σ = u * energy E σ := by
  have : (gibbsBoost E hħ u).boost = (u : ℂ) • ham E := by
    ext c c'
    by_cases h : c = c'
    · subst h; simp [gibbsBoost, ham]
    · simp [gibbsBoost, ham, h]
  rw [boostCharge, this, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    energy]

/-- **THEOREM**. The modular energy a change moves, `Q = (2π/ħ) Δ⟨B⟩`, is `β Δ⟨H⟩`. -/
theorem modEnergy_moved (E : ι → ℝ) {ħ : ℝ} (hħ : 0 < ħ) (u : ℝ) (σ : DensityMatrix ι) :
    2 * Real.pi / ħ * (boostCharge (gibbsBoost E hħ u) σ -
        boostCharge (gibbsBoost E hħ u) (gibbs E (2 * Real.pi * u / ħ))) =
      2 * Real.pi * u / ħ * (energy E σ - energy E (gibbs E (2 * Real.pi * u / ħ))) := by
  rw [boostCharge_gibbsBoost, boostCharge_gibbsBoost]; ring

end Boost

/-! ## §2. The charge a cut can take on -/

section Charge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The diagonal state with weights `q`. -/
def diagState (q : ι → ℝ) (hq : ∀ c, 0 ≤ q c) (hs : ∑ c, q c = 1) : DensityMatrix ι where
  mat := diagonal fun c => ((q c : ℝ) : ℂ)
  posSemidef := posSemidef_diagonal_iff.mpr fun c => Complex.zero_le_real.mpr (hq c)
  trace_eq_one := by rw [trace_diagonal, ← Complex.ofReal_sum, hs, Complex.ofReal_one]

theorem energy_diagState (E : ι → ℝ) (q : ι → ℝ) (hq : ∀ c, 0 ≤ q c) (hs : ∑ c, q c = 1) :
    energy E (diagState q hq hs) = ∑ c, q c * E c := by
  rw [energy, diagState, ham, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem energy_eq_sum_diag (E : ι → ℝ) (σ : DensityMatrix ι) :
    energy E σ = ∑ c, (σ.mat c c).re * E c := by
  simp only [energy, ham, Matrix.trace, Matrix.diag, mul_diagonal, Complex.re_sum,
    Complex.re_mul_ofReal]

theorem diag_re_nonneg (σ : DensityMatrix ι) (c : ι) : 0 ≤ (σ.mat c c).re :=
  (Complex.nonneg_iff.mp σ.posSemidef.diag_nonneg).1

theorem sum_diag_re (σ : DensityMatrix ι) : ∑ c, (σ.mat c c).re = 1 := by
  have := congrArg Complex.re σ.trace_eq_one
  rwa [trace, Complex.re_sum, Complex.one_re] at this

/-- **THEOREM** (the charge range, sharp form of `CutStationarity.charge_bound`). No state of a cut
has energy above the greatest configuration energy. -/
theorem energy_le_of_le (E : ι → ℝ) {M : ℝ} (hM : ∀ c, E c ≤ M) (σ : DensityMatrix ι) :
    energy E σ ≤ M := by
  rw [energy_eq_sum_diag]
  calc ∑ c, (σ.mat c c).re * E c ≤ ∑ c, (σ.mat c c).re * M :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hM c) (diag_re_nonneg σ c)
    _ = M := by rw [← Finset.sum_mul, sum_diag_re, one_mul]

/-- **THEOREM**. No state of a cut has energy below the least configuration energy. -/
theorem le_energy_of_le (E : ι → ℝ) {m : ℝ} (hm : ∀ c, m ≤ E c) (σ : DensityMatrix ι) :
    m ≤ energy E σ := by
  rw [energy_eq_sum_diag]
  calc m = ∑ c, (σ.mat c c).re * m := by rw [← Finset.sum_mul, sum_diag_re, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hm c) (diag_re_nonneg σ c)

/-- **THEOREM** (every charge up to the top is reached). For a configuration `c⋆` and every
`0 ≤ t ≤ E(c⋆) − ⟨H⟩_β`, some diagonal state (a mixture of the cut's state with `c⋆`) has energy
`⟨H⟩_β + t`. -/
theorem reach (E : ι → ℝ) (β : ℝ) (cs : ι) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ E cs - meanE E β) :
    ∃ σ : DensityMatrix ι, energy E σ - meanE E β = t := by
  set D := E cs - meanE E β
  set lam := t / D
  have hD : 0 ≤ D := ht0.trans ht
  have hl0 : 0 ≤ lam := div_nonneg ht0 hD
  have hl1 : lam ≤ 1 := by
    rcases hD.eq_or_lt with h | h
    · simp [lam, ← h]
    · exact (div_le_one h).mpr ht
  let q : ι → ℝ := fun c => (1 - lam) * prob E β c + lam * (if c = cs then 1 else 0)
  have hq : ∀ c, 0 ≤ q c := fun c => by
    have := prob_pos E β c
    have : 0 ≤ (if c = cs then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    simp only [q]; nlinarith
  have hs : ∑ c, q c = 1 := by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  refine ⟨diagState q hq hs, ?_⟩
  rw [energy_diagState]
  simp only [q, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← meanE]
  rcases hD.eq_or_lt with h | h
  · have : t = 0 := le_antisymm (h ▸ ht) ht0
    simp [lam, this]
  · have : lam * D = t := by simp only [lam]; field_simp
    linear_combination this

/-! ### The prime cut -/

open Unification.Primes

variable (S : Finset Nat.Primes) (N : ℕ)

/-- The top configuration: every oscillator at occupation `N`. -/
def top : Config S N := fun _ => Fin.last N

/-- `θ(S) = Σ_{p ∈ S} log p`. -/
def logSum : ℝ := ∑ p ∈ S, Real.log (p : ℕ)

theorem logSum_ge : (S.card : ℝ) * Real.log 2 ≤ logSum S := by
  rw [logSum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ => Real.log_le_log (by norm_num) ?_
  exact_mod_cast p.prop.two_le

theorem cutEnergy_top : cutEnergy S N (top S N) = N * logSum S := by
  rw [cutEnergy, logSum, Finset.mul_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [top, modeEnergy]

theorem cutEnergy_nonneg (c : Config S N) : 0 ≤ cutEnergy S N c :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (modeEnergy_pos p.1).le

theorem cutEnergy_le_top (c : Config S N) : cutEnergy S N c ≤ N * logSum S := by
  rw [← cutEnergy_top, cutEnergy, cutEnergy]
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (modeEnergy_pos p.1).le
  simp only [top, Fin.val_last]
  exact_mod_cast Nat.lt_succ_iff.mp (c p).isLt

/-- The reflection `n_p ↦ N − n_p`. -/
def flipEquiv : Config S N ≃ Config S N := Equiv.piCongrRight fun _ => Fin.revPerm

theorem cutEnergy_flip (c : Config S N) :
    cutEnergy S N (flipEquiv S N c) = N * logSum S - cutEnergy S N c := by
  rw [← cutEnergy_top, cutEnergy, cutEnergy, cutEnergy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hle : (c p : ℕ) ≤ N := Nat.lt_succ_iff.mp (c p).isLt
  simp only [flipEquiv, Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply, Fin.val_rev,
    top, Fin.val_last]
  rw [show N + 1 - ((c p : ℕ) + 1) = N - (c p : ℕ) by omega, Nat.cast_sub hle]
  ring

/-- **THEOREM**. With every configuration equally weighted (`β = 0`, the unfolded state), the mean
energy is half the top: `⟨H⟩₀ = (N/2) Σ_{p∈S} log p`. -/
theorem meanE_zero : meanE (cutEnergy S N) 0 = N * logSum S / 2 := by
  have hsum : ∑ c, cutEnergy S N c = Fintype.card (Config S N) * (N * logSum S) / 2 := by
    have h1 : ∑ c, cutEnergy S N c = ∑ c, cutEnergy S N (flipEquiv S N c) :=
      (Equiv.sum_comp (flipEquiv S N) (cutEnergy S N)).symm
    simp_rw [cutEnergy_flip, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    linarith
  have hp : ∀ c, prob (cutEnergy S N) 0 c = (Fintype.card (Config S N) : ℝ)⁻¹ := by
    intro c
    simp [prob, weight, partition]
  have hcard : (0 : ℝ) < Fintype.card (Config S N) := by exact_mod_cast Fintype.card_pos
  rw [meanE]
  simp_rw [hp]
  rw [← Finset.mul_sum, hsum]
  field_simp

/-- **THEOREM**. For `β ≥ 0` the cut's mean energy is at most half the top: `⟨H⟩_β ≤ (N/2) θ(S)`
(the mean falls as `β` grows, `d⟨H⟩/dβ = −Var`). -/
theorem meanE_le_half {β : ℝ} (hβ : 0 ≤ β) : meanE (cutEnergy S N) β ≤ N * logSum S / 2 := by
  have hanti : Antitone (fun b => meanE (cutEnergy S N) b) :=
    antitone_of_hasDerivAt_nonpos (fun b => hasDerivAt_meanE _ b)
      (fun b => neg_nonpos.mpr (varE_nonneg _ b))
  rw [← meanE_zero]
  exact hanti hβ

/-- **THEOREM** (step 1: the charge grows without bound, with rates). For `β ≥ 0`, the energy the
prime cut can take on above its state is at least `(N/2) Σ_{p ∈ S} log p`, which is at least
`(N/2) |S| log 2`; every value in between is reached, and no state goes above `N Σ log p`. -/
theorem capacity_cut {β : ℝ} (hβ : 0 ≤ β) :
    (N : ℝ) * logSum S / 2 ≤ N * logSum S - meanE (cutEnergy S N) β ∧
      (N : ℝ) * S.card * Real.log 2 / 2 ≤ N * logSum S / 2 ∧
      (∀ t, 0 ≤ t → t ≤ N * logSum S / 2 →
        ∃ σ : DensityMatrix (Config S N), energy (cutEnergy S N) σ - meanE (cutEnergy S N) β = t) ∧
      ∀ σ : DensityMatrix (Config S N), energy (cutEnergy S N) σ ≤ N * logSum S := by
  have hm := meanE_le_half S N hβ
  refine ⟨by linarith, ?_, fun t ht0 ht => ?_, energy_le_of_le _ (cutEnergy_le_top S N)⟩
  · have := logSum_ge S
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  · exact reach _ β (top S N) ht0 (by rw [cutEnergy_top]; linarith)

/-! ### What a rest frame asks -/

/-- **THEOREM**. Every component of a rest frame is at most its time component. -/
theorem restFrame_coord_le {d : ℕ} (hd : 0 < d) {u : Fin d → ℝ} (hu : IsRestFrame u) (i : Fin d) :
    |u i| ≤ u ⟨0, hd⟩ := by
  set z : Fin d := ⟨0, hd⟩
  have ht : 0 < u z := by
    have := hu.2; rwa [timeCoord, dite_eq_left hd] at this
  have hform := hu.1
  unfold IsUnitTimelike Unification.Jacobson.minkowskiForm Unification.Jacobson.minkowskiMatrix
    at hform
  simp only [dotProduct, mulVec_diagonal] at hform
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hform
  have hz : (z.val = 0) := rfl
  simp only [hz, ite_true] at hform
  have hrest : ∀ j ∈ Finset.univ.erase z,
      u j * ((if j.val = 0 then (-1 : ℝ) else 1) * u j) = u j ^ 2 := by
    intro j hj
    have : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [this]; ring
  rw [Finset.sum_congr rfl hrest] at hform
  by_cases hi : i = z
  · rw [hi, abs_of_pos ht]
  · have hle : u i ^ 2 ≤ ∑ j ∈ Finset.univ.erase z, u j ^ 2 :=
      Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    have hsq : u i ^ 2 ≤ u z ^ 2 := by nlinarith
    have := sq_le_sq.mp hsq
    rwa [abs_of_pos ht] at this

/-- **THEOREM** (what a frame asks). In a rest frame with `u⁰ ≤ γ`,
`|T_ab u^a u^b| ≤ γ² Σ_ab |T_ab|`: the charge needed grows as the square of the boost factor. -/
theorem restFrame_quad_le {d : ℕ} (hd : 0 < d) (T : Matrix (Fin d) (Fin d) ℝ) {u : Fin d → ℝ}
    (hu : IsRestFrame u) {γ : ℝ} (hγ : u ⟨0, hd⟩ ≤ γ) :
    |u ⬝ᵥ (T *ᵥ u)| ≤ γ ^ 2 * ∑ i, ∑ j, |T i j| := by
  have hb : ∀ i, |u i| ≤ γ := fun i => (restFrame_coord_le hd hu i).trans hγ
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hb ⟨0, hd⟩)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  calc |∑ i, ∑ j, u i * (T i j * u j)| ≤ ∑ i, ∑ j, |u i * (T i j * u j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, γ ^ 2 * |T i j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have h1 := hb i; have h2 := hb j
        have := abs_nonneg (T i j)
        calc |u i| * (|T i j| * |u j|) ≤ γ * (|T i j| * γ) := by
              apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 this) (by positivity) hγ0
          _ = γ ^ 2 * |T i j| := by ring

/-- **THEOREM** (step 1: a member of the family carries every frame up to a boost). Let the boost
charge per unit `log p` be `u > 0` and the state's `β ≥ 0`. If
`coef (γ² Σ|T_ab| + |X|) ≤ u (N/2) Σ_{p∈S} log p`, then in every rest frame with `u⁰ ≤ γ` and
`T(u,u) + X ≥ 0` some state of the prime cut changes the boost charge by exactly
`coef (T(u,u) + X)`. The rate: `N ∝ γ²`. -/
theorem carries_frames {d : ℕ} (hd : 0 < d) (T : Matrix (Fin d) (Fin d) ℝ) (X coef uB γ β : ℝ)
    (hcoef : 0 ≤ coef) (huB : 0 < uB) (hβ : 0 ≤ β)
    (hcap : coef * (γ ^ 2 * ∑ i, ∑ j, |T i j| + |X|) ≤ uB * (N * logSum S / 2)) :
    ∀ v : Fin d → ℝ, IsRestFrame v → v ⟨0, hd⟩ ≤ γ → 0 ≤ v ⬝ᵥ (T *ᵥ v) + X →
      ∃ σ : DensityMatrix (Config S N),
        uB * (energy (cutEnergy S N) σ - meanE (cutEnergy S N) β) = coef * (v ⬝ᵥ (T *ᵥ v) + X) := by
  intro v hv hγ hpos
  have hq := restFrame_quad_le hd T hv hγ
  set t := coef * (v ⬝ᵥ (T *ᵥ v) + X) / uB
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hcoef hpos) huB.le
  have ht : t ≤ N * logSum S / 2 := by
    rw [div_le_iff₀ huB]
    have h1 : v ⬝ᵥ (T *ᵥ v) + X ≤ γ ^ 2 * ∑ i, ∑ j, |T i j| + |X| := by
      have := le_abs_self (v ⬝ᵥ (T *ᵥ v)); have := le_abs_self X; linarith
    have := mul_le_mul_of_nonneg_left h1 hcoef
    linarith
  obtain ⟨σ, hσ⟩ := (capacity_cut S N hβ).2.2.1 t ht0 ht
  refine ⟨σ, ?_⟩
  rw [hσ]; simp only [t]; field_simp

end Charge

/-! ## §3. The whole-link equation -/

section Ball

/-- A ball with whole links moved into its matter (Jacobson 2016's ball, with the matter changed by
a finite, reversible change of the ball, not along a line).

* Geometry at the centre: `G_ab`, `T_ab`, `ħ`, `ℓ`, `λ`, `X`, as in `CutEquilibrium.ExchangeBall`.
* Links: entanglement `E > 0` per link, area `a > 0` per link, and the integer link gain of the
  varied ball in each rest frame (`CutEquilibrium.ExchangeBall.linkGain` is one).
* Link sector: the held ends of the cut links, starting maximally mixed (`ρ_L = c · 1`).
* Matter sector: a faithful state `ρ` with `ModularIsBoost` at the same `ħ`.
* In each rest frame a reversible change `U_u` of the ball takes `ρ_L ⊗ ρ` to `σ_L u ⊗ σ u`. -/
structure WholeLinkBall (d : ℕ) (A ι : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] where
  einstein : Matrix (Fin d) (Fin d) ℝ
  stress : Matrix (Fin d) (Fin d) ℝ
  einstein_symm : einstein.IsSymm
  stress_symm : stress.IsSymm
  ħ : ℝ
  ħ_pos : 0 < ħ
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  referenceCurvature : ℝ
  X : ℝ
  E : ℝ
  E_pos : 0 < E
  a : ℝ
  a_pos : 0 < a
  linkGain : (Fin d → ℝ) → ℤ
  ρL : DensityMatrix A
  cL : ℝ
  ρL_scalar : ρL.mat = (cL : ℂ) • (1 : Matrix A A ℂ)
  ρ : DensityMatrix ι
  faithful : Faithful ρ
  modular : ModularIsBoost ρ
  modular_ħ : modular.ħ = ħ
  σL : (Fin d → ℝ) → DensityMatrix A
  σ : (Fin d → ℝ) → DensityMatrix ι
  U : (Fin d → ℝ) → Matrix (A × ι) (A × ι) ℂ
  U_unitary : ∀ u, (U u)ᴴ * U u = 1
  product : ∀ u, (σL u).mat ⊗ₖ (σ u).mat = U u * (ρL.mat ⊗ₖ ρ.mat) * (U u)ᴴ

namespace WholeLinkBall

variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι]
  [DecidableEq ι] (B : WholeLinkBall d A ι)

/-- The link sector's entropy change. -/
def deltaS_links (u : Fin d → ℝ) : ℝ := vonNeumannEntropy (B.σL u) - vonNeumannEntropy B.ρL

/-- The matter sector's entropy change. -/
def deltaS_matter (u : Fin d → ℝ) : ℝ := vonNeumannEntropy (B.σ u) - vonNeumannEntropy B.ρ

/-- The boost charge moved into the matter. -/
def deltaK (u : Fin d → ℝ) : ℝ := boostCharge B.modular (B.σ u) - boostCharge B.modular B.ρ

/-- The remainder: the relative entropy `D(σ_u ‖ ρ)` of the matter's new state from its old. -/
def remainder (u : Fin d → ℝ) : ℝ := quantumRelEnt (B.σ u) B.ρ

/-- The area change: `a` times the link gain. -/
def deltaA (u : Fin d → ℝ) : ℝ := B.a * B.linkGain u

/-- Entropy per unit area `η = E/a`. -/
def η : ℝ := B.E / B.a

/-- `(G_ab + λ g_ab) u^a u^b`. -/
abbrev curvQuad (u : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u)

/-- **NAMED HYPOTHESIS** (`SectorIsArea`). The link sector's entropy change is `E` times the link
gain: a link whose entanglement has moved into the matter no longer counts toward the area. This
identifies AD's state reading (the sector marginals) with Z's graph reading (links cut), which AD
left NOT SHOWN. -/
def SectorIsArea : Prop := ∀ u, IsRestFrame u → B.deltaS_links u = B.E * B.linkGain u

/-- **NAMED HYPOTHESIS** (`LinkDeficit τ`, as in Z). -/
def LinkDeficit (τ : ℝ) : Prop :=
  ∀ u, IsRestFrame u → |B.deltaA u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ

/-- **NAMED HYPOTHESIS** (`BallModularEnergy`, finite form). The boost charge moved into the matter
is `coef (T_ab u^a u^b + X)`. -/
def BallModularEnergy : Prop :=
  ∀ u, IsRestFrame u →
    B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)

/-- **THEOREM** (`CutStationarity.finite_equilibrium`). `ΔS_links + ΔS_matter = 0` exactly. -/
theorem balance (u : Fin d → ℝ) : B.deltaS_links u + B.deltaS_matter u = 0 :=
  CutStationarity.finite_equilibrium B.ρL (B.σL u) B.ρ (B.σ u) (B.U_unitary u) (B.product u)

/-- **THEOREM** (the exact first law of the matter, section T). `ΔS_matter = (2π/ħ) Δ⟨B⟩ − D`. -/
theorem matter_first_law (u : Fin d → ℝ) :
    B.deltaS_matter u = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u := by
  rw [deltaS_matter, first_law, modEnergy_change B.modular, B.modular_ħ]
  rfl

/-- **THEOREM** (the sign, `CutStationarity.finite_modEnergy_rises`).
`0 ≤ ΔS_matter ≤ (2π/ħ) Δ⟨B⟩`, and `ΔS_links ≤ 0`. -/
theorem signs (u : Fin d → ℝ) :
    0 ≤ B.deltaS_matter u ∧ B.deltaS_matter u ≤ 2 * Real.pi / B.ħ * B.deltaK u ∧
      B.deltaS_links u ≤ 0 := by
  obtain ⟨h1, h2⟩ := CutStationarity.finite_modEnergy_rises B.ρL (B.σL u) B.ρ (B.σ u) B.faithful
    B.cL B.ρL_scalar (B.U_unitary u) (B.product u)
  rw [modEnergy_change B.modular, B.modular_ħ] at h2
  have := B.balance u
  exact ⟨h1, h2, by unfold deltaS_matter at *; linarith⟩

/-- **THEOREM** (step 2: the whole-link equation, exact). Under `SectorIsArea`, in every rest frame
the entanglement of the `k = −linkGain` links lost is the modular energy moved into the matter less
the relative entropy: `E · k = (2π/ħ) Δ⟨B⟩ − D(σ_u ‖ ρ)`. -/
theorem whole_link_equation (hA : B.SectorIsArea) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.E * (-(B.linkGain u : ℝ)) = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u := by
  have h := B.balance u
  rw [hA u hu, B.matter_first_law] at h
  linarith

/-- **THEOREM**. Under `SectorIsArea` links can only be lost: `linkGain ≤ 0`. -/
theorem links_only_lost (hA : B.SectorIsArea) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.linkGain u ≤ 0 := by
  have h := (B.signs u).2.2
  rw [hA u hu] at h
  have : (B.linkGain u : ℝ) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [B.E_pos]
  exact_mod_cast this

/-- **THEOREM** (an energy condition). With `BallModularEnergy`, `T_ab u^a u^b + X ≥ 0` in every
rest frame: the matter can only take modular energy in. -/
theorem energy_condition (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) : 0 ≤ u ⬝ᵥ (B.stress *ᵥ u) + B.X := by
  have h := B.signs u
  have h2 : 0 ≤ 2 * Real.pi / B.ħ * B.deltaK u := h.1.trans h.2.1
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hp : 0 < 2 * Real.pi / B.ħ := div_pos (by positivity) B.ħ_pos
  rw [hK u hu] at h2
  have := (mul_nonneg_iff_of_pos_left hp).mp h2
  exact (mul_nonneg_iff_of_pos_left hc).mp this

theorem eightPiG : 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η =
    2 * Real.pi * B.a / (B.ħ * B.E) := by
  simp only [Unification.Jacobson.newtonG, η]
  field_simp [B.a_pos.ne', B.E_pos.ne', B.ħ_pos.ne']
  ring

/-- **THEOREM** (step 2: Einstein's time–time equation with its remainder). Under `SectorIsArea`,
`LinkDeficit τ` and `BallModularEnergy`, in every rest frame
`|(G_ab + λ g_ab) u^a u^b − 8πG (T_ab u^a u^b + X)| ≤ (τ + (a/E) D(σ_u ‖ ρ)) / coef`,
`G = a/(4ħE)`, `coef = Ω_{d−2} ℓ^d/(d² − 1)`; `a/E = 4ħG`. The remainder is one link's rounding and
the relative entropy counted in links. -/
theorem einstein_remainder (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ} (hD : B.LinkDeficit τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * B.remainder u) / areaDeficitCoefficient d B.ℓ := by
  have hw := B.whole_link_equation hA hu
  rw [hK u hu] at hw
  have hdef := hD u hu
  set coef := areaDeficitCoefficient d B.ℓ
  have hc : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hR : 0 ≤ B.remainder u := relEnt_nonneg B.faithful _
  rw [B.eightPiG]
  set q := u ⬝ᵥ (B.stress *ᵥ u) + B.X
  set g : ℝ := (B.linkGain u : ℝ)
  have hE := B.E_pos
  have hħ := B.ħ_pos
  -- `a g = −(2πa/(ħE)) coef q + (a/E) D`
  have hag : B.a * g = -(2 * Real.pi * B.a / (B.ħ * B.E)) * coef * q + B.a / B.E * B.remainder u := by
    have : g = -(2 * Real.pi / B.ħ * (coef * q) - B.remainder u) / B.E := by
      rw [eq_div_iff hE.ne']; linear_combination -hw
    rw [this]; field_simp; ring
  have hkey : coef * (B.curvQuad u - 2 * Real.pi * B.a / (B.ħ * B.E) * q) =
      (B.deltaA u + coef * B.curvQuad u) - B.a / B.E * B.remainder u := by
    simp only [deltaA]; rw [hag]; ring
  have hnn : 0 ≤ B.a / B.E * B.remainder u := mul_nonneg (div_pos B.a_pos hE).le hR
  have hmain : |coef * (B.curvQuad u - 2 * Real.pi * B.a / (B.ħ * B.E) * q)| ≤
      τ + B.a / B.E * B.remainder u := by
    rw [hkey]
    calc |B.deltaA u + coef * B.curvQuad u - B.a / B.E * B.remainder u|
        ≤ |B.deltaA u + coef * B.curvQuad u| + |B.a / B.E * B.remainder u| := abs_sub _ _
      _ ≤ τ + B.a / B.E * B.remainder u := by rw [abs_of_nonneg hnn]; linarith
  rw [abs_mul, abs_of_pos hc] at hmain
  rw [le_div_iff₀ hc, mul_comm]
  exact hmain

theorem curvQuad_symm : (B.einstein + B.referenceCurvature • minkowskiMatrix d).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, B.einstein_symm.eq,
    (Unification.Jacobson.minkowskiMatrix_isSymm d).eq]

/-- **THEOREM** (the field equation when the remainder is bounded over all rest frames). If
moreover `D(σ_u ‖ ρ) ≤ D_max` in every rest frame, Einstein's equation holds exactly,
`G_ab + Λ g_ab = 8πG T_ab`, with `|Λ − (λ + 8πG X)| ≤ (τ + (a/E) D_max)/coef`. For a finite matter
sector the hypotheses force vacuum (`whole_link_finite_vacuum`); the statement is what the family's
limit must supply. -/
theorem einstein_of_uniform_remainder (hd : 2 ≤ d) (hA : B.SectorIsArea) {τ : ℝ}
    (hD : B.LinkDeficit τ) (hK : B.BallModularEnergy) {Dmax : ℝ}
    (hR : ∀ u, IsRestFrame u → B.remainder u ≤ Dmax) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress ∧
      |Λ - (B.referenceCurvature + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X)| ≤
        (τ + B.a / B.E * Dmax) / areaDeficitCoefficient d B.ℓ := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η
  set coef := areaDeficitCoefficient d B.ℓ
  have hc : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  set r := (τ + B.a / B.E * Dmax) / coef
  set Nm := B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress with hN
  have hNs : Nm.IsSymm := by
    rw [hN, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, B.curvQuad_symm.eq,
      B.stress_symm.eq]
  have hNq : ∀ u, u ⬝ᵥ (Nm *ᵥ u) = B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) := by
    intro u
    rw [hN, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hfr : ∀ u, IsRestFrame u → |u ⬝ᵥ (Nm *ᵥ u) - α * B.X| ≤ r := by
    intro u hu
    have h := B.einstein_remainder hd hA hD hK hu
    rw [hNq]
    have hmono : (τ + B.a / B.E * B.remainder u) / coef ≤ r := by
      refine div_le_div_of_nonneg_right ?_ hc.le
      have := mul_le_mul_of_nonneg_left (hR u hu) (div_pos B.a_pos B.E_pos).le
      linarith
    calc |B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) - α * B.X|
        = |B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| := by ring_nf
      _ ≤ _ := h
      _ ≤ r := hmono
  have hNb := CutEquilibrium.symm_eq_smul_of_restFrame_bounded hd Nm hNs (r + |α * B.X|)
    fun u hu => by
      have h := hfr u hu
      calc |u ⬝ᵥ (Nm *ᵥ u)| = |(u ⬝ᵥ (Nm *ᵥ u) - α * B.X) + α * B.X| := by ring_nf
        _ ≤ |u ⬝ᵥ (Nm *ᵥ u) - α * B.X| + |α * B.X| := abs_add_le _ _
        _ ≤ r + |α * B.X| := by linarith
  set c := Nm ⟨0, by omega⟩ ⟨0, by omega⟩
  refine ⟨B.referenceCurvature + c, ?_, ?_⟩
  · have h1 : B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress =
        (-c) • minkowskiMatrix d := hNb
    rw [add_smul, ← add_assoc]
    rw [sub_eq_iff_eq_add] at h1
    rw [h1, neg_smul]
    abel
  · have h := hfr _ (isRestFrame_time hd)
    rw [Unification.Jacobson.basisVec_dotProduct_mulVec] at h
    have e : B.referenceCurvature + c - (B.referenceCurvature + α * B.X) =
        Nm ⟨0, by omega⟩ ⟨0, by omega⟩ - α * B.X := by ring
    rw [e]
    exact h

/-- **THEOREM** (the finite rung, again). `BallModularEnergy` in every rest frame for a finite
matter sector forces `T_ab ∝ g_ab` (`CutStationarity.finite_charge_forces_vacuum`). -/
theorem whole_link_finite_vacuum (hd : 2 ≤ d) (hK : B.BallModularEnergy) :
    ∃ c : ℝ, B.stress = c • minkowskiMatrix d :=
  CutStationarity.finite_charge_forces_vacuum hd B.stress B.stress_symm B.X _
    (areaDeficitCoefficient_pos hd B.ℓ_pos) B.ρ B.modular.boost B.σ fun u hu => hK u hu

end WholeLinkBall

end Ball

/-! ## §4. The remainder -/

section Remainder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **THEOREM** (the tilt, an explicit witness). On any cut, for `ε` with
`ε (⟨H⟩_β − E_c) ≤ 1` for every configuration, the diagonal state `p_c (1 + ε (E_c − ⟨H⟩_β))`
raises the energy by `ε Var_β(H)` and has `0 ≤ D(σ ‖ ρ_β) ≤ ε² Var_β(H)`. -/
theorem tilt (E : ι → ℝ) (β ε : ℝ) (hε : ∀ c, ε * (meanE E β - E c) ≤ 1) :
    ∃ σ : DensityMatrix ι, energy E σ - meanE E β = ε * varE E β ∧
      0 ≤ quantumRelEnt σ (gibbs E β) ∧ quantumRelEnt σ (gibbs E β) ≤ ε ^ 2 * varE E β := by
  set m := meanE E β
  set p := prob E β
  let q : ι → ℝ := fun c => p c * (1 + ε * (E c - m))
  have hq : ∀ c, 0 ≤ q c := fun c => by
    have := hε c
    exact mul_nonneg (prob_pos E β c).le (by nlinarith)
  have hpm : ∑ c, p c * (E c - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp only [m, meanE, p]; rw [sum_prob]; ring
  have hs : ∑ c, q c = 1 := by
    simp only [q, mul_add, mul_one, Finset.sum_add_distrib]
    have : ∑ c, p c * (ε * (E c - m)) = ε * ∑ c, p c * (E c - m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, hpm]; simp [p, sum_prob]
  let σ := diagState q hq hs
  let δ : Matrix ι ι ℂ := diagonal fun c => ((p c * (E c - m) : ℝ) : ℂ)
  have hline : σ.mat = (gibbs E β).mat + (ε : ℂ) • δ := by
    ext c c'
    by_cases h : c = c'
    · subst h
      simp only [σ, diagState, gibbs, δ, q, Matrix.add_apply, Matrix.smul_apply,
        diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [σ, diagState, gibbs, δ, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ h]
  have hvar : varE E β = ∑ c, p c * (E c - m) ^ 2 := varE_eq E β
  have hchi : chiDir (gibbs E β) δ = varE E β := by
    rw [chiDir, modPow_gibbs, hvar]
    simp only [δ, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hp := prob_pos E β c
    have hexp : Complex.exp ((-1 : ℂ) * ((Real.log (prob E β c) : ℝ) : ℂ)) =
        (((prob E β c)⁻¹ : ℝ) : ℂ) := by
      rw [show (-1 : ℂ) * ((Real.log (prob E β c) : ℝ) : ℂ) =
          ((-Real.log (prob E β c) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Real.exp_neg, Real.exp_log hp]
    rw [hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [p]
    field_simp
  obtain ⟨h0, h1⟩ := relEnt_le_line (gibbs_faithful E β) hline
  refine ⟨σ, ?_, h0, by rw [← hchi]; linarith⟩
  rw [energy_diagState, hvar]
  have : ∑ c, q c * E c - m = ε * ∑ c, p c * (E c - m) ^ 2 := by
    have e1 : ∀ c, q c * E c = p c * E c + ε * (p c * (E c - m) ^ 2) + ε * m * (p c * (E c - m)) :=
      fun c => by simp only [q]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hpm, mul_zero, add_zero]
    simp only [m, meanE, p]; ring
  exact this

/-- **THEOREM** (step 3: the regime). Let `β > 0`, `Var_β(H) > 0`, and `C = β² Var_β(H)` (the
cut's heat capacity, in nats). For every `Q` with `Q (⟨H⟩_β − E_c) ≤ C/β` for every
configuration, some state moves modular energy `β Δ⟨H⟩ = Q` with `0 ≤ D(σ ‖ ρ_β) ≤ Q²/C`; its
entropy rises by at least `Q − Q²/C`. The relative remainder `D/Q` is at most `Q/C`. -/
theorem tilt_regime (E : ι → ℝ) {β : ℝ} (hβ : 0 < β) (hV : 0 < varE E β) {Q : ℝ}
    (hwin : ∀ c, Q * (meanE E β - E c) ≤ β ^ 2 * varE E β / β) :
    ∃ σ : DensityMatrix ι, β * (energy E σ - meanE E β) = Q ∧
      0 ≤ quantumRelEnt σ (gibbs E β) ∧
      quantumRelEnt σ (gibbs E β) ≤ Q ^ 2 / (β ^ 2 * varE E β) ∧
      Q - Q ^ 2 / (β ^ 2 * varE E β) ≤ vonNeumannEntropy σ - vonNeumannEntropy (gibbs E β) := by
  set ε := Q / (β * varE E β)
  have hβV : 0 < β * varE E β := mul_pos hβ hV
  have hε : ∀ c, ε * (meanE E β - E c) ≤ 1 := by
    intro c
    have := hwin c
    rw [show β ^ 2 * varE E β / β = β * varE E β by field_simp] at this
    simp only [ε]
    rw [div_mul_eq_mul_div, div_le_one hβV]
    exact this
  obtain ⟨σ, he, h0, h1⟩ := tilt E β ε hε
  have hQe : β * (energy E σ - meanE E β) = Q := by
    rw [he]; simp only [ε]; field_simp
  have hb : ε ^ 2 * varE E β = Q ^ 2 / (β ^ 2 * varE E β) := by
    simp only [ε]; field_simp
  refine ⟨σ, hQe, h0, hb ▸ h1, ?_⟩
  have hfl := first_law_gibbs E β σ
  rw [energy_gibbs, hQe] at hfl
  rw [hfl]; linarith [hb ▸ h1]

/-- **THEOREM** (the entropy at a hotter temperature caps every state). For every state and every
`β₁`: `S(σ) ≤ β₁ ⟨H⟩_σ + ln Z(β₁)`. -/
theorem entropy_le_hotter (E : ι → ℝ) (β₁ : ℝ) (σ : DensityMatrix ι) :
    vonNeumannEntropy σ ≤ β₁ * energy E σ + Real.log (partition E β₁) := by
  have h := relEnt_nonneg (gibbs_faithful E β₁) σ
  rw [relEnt_eq, modEnergy_gibbs] at h
  linarith

theorem meanE_nonneg (E : ι → ℝ) (hE : ∀ c, 0 ≤ E c) (β : ℝ) : 0 ≤ meanE E β :=
  Finset.sum_nonneg fun c _ => mul_nonneg (prob_pos E β c).le (hE c)

/-- **THEOREM** (step 3: the remainder is bounded below). For a cut with energies `≥ 0` and
`Z(β) ≥ 1` (a configuration of energy `0`), every state `σ`, and every `0 < β₁ ≤ β`:
`β₁ D(σ ‖ ρ_β) ≥ (β − β₁) ΔS − β ln Z(β₁)`, `ΔS = S(σ) − S(ρ_β)`. -/
theorem relEnt_ge (E : ι → ℝ) (hE : ∀ c, 0 ≤ E c) {β β₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β)
    (hZ : 1 ≤ partition E β) (σ : DensityMatrix ι) :
    (β - β₁) * (vonNeumannEntropy σ - vonNeumannEntropy (gibbs E β)) -
        β * Real.log (partition E β₁) ≤ β₁ * quantumRelEnt σ (gibbs E β) := by
  have hfl := first_law_gibbs E β σ
  rw [energy_gibbs] at hfl
  have hcap := entropy_le_hotter E β₁ σ
  have hS := entropy_gibbs E β
  have hm := meanE_nonneg E hE β
  have hlZ : 0 ≤ Real.log (partition E β) := Real.log_nonneg hZ
  set x := energy E σ
  set m := meanE E β
  set D := quantumRelEnt σ (gibbs E β)
  set dS := vonNeumannEntropy σ - vonNeumannEntropy (gibbs E β)
  -- `ΔS ≤ β₁ (x − m) + ln Z(β₁)`
  have h1 : dS ≤ β₁ * (x - m) + Real.log (partition E β₁) := by
    have : (β - β₁) * m ≥ 0 := mul_nonneg (by linarith) hm
    simp only [dS]; rw [hS]; nlinarith
  have hβ0 : 0 ≤ β := hβ₁.le.trans hβ
  have h2 := mul_le_mul_of_nonneg_left h1 hβ0
  -- `D = β (x − m) − ΔS`
  have hD : D = β * (x - m) - dS := by simp only [dS, D] at hfl ⊢; linarith
  rw [hD]
  nlinarith

/-- **THEOREM** (step 3: what a small remainder needs). In the same situation, if the remainder is
at most a fraction `r` of the entropy moved, `D ≤ r ΔS`, then for every hotter `0 < β₁ ≤ β` the
matter has thermal room `β ln Z(β₁) ≥ (β − β₁ − r β₁) ΔS`. So `D/ΔS → 0` needs
`ln Z(β₁) ≳ (1 − β₁/β) ΔS` at every hotter `β₁`. -/
theorem remainder_needs_room (E : ι → ℝ) (hE : ∀ c, 0 ≤ E c) {β β₁ r : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β) (hZ : 1 ≤ partition E β) (σ : DensityMatrix ι)
    (hr : quantumRelEnt σ (gibbs E β) ≤ r * (vonNeumannEntropy σ - vonNeumannEntropy (gibbs E β))) :
    (β - β₁ - r * β₁) * (vonNeumannEntropy σ - vonNeumannEntropy (gibbs E β)) ≤
      β * Real.log (partition E β₁) := by
  have h := relEnt_ge E hE hβ₁ hβ hZ σ
  have := mul_le_mul_of_nonneg_left hr hβ₁.le
  nlinarith

/-! ### The prime cuts on the cold side -/

open Unification.Primes Unification.CondensationAxis

variable (S : Finset Nat.Primes) (N : ℕ)

theorem truncMode_ge_one (β : ℝ) (p : Nat.Primes) : 1 ≤ truncMode N β p := by
  rw [truncMode, Finset.sum_range_succ']
  have : occupation β p 0 = 1 := by simp [occupation]
  rw [this]
  have : 0 ≤ ∑ k ∈ Finset.range N, occupation β p (k + 1) :=
    Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
  linarith

/-- **THEOREM**. Every prime cut has `Z(β) ≥ 1` (the empty configuration has weight `1`). -/
theorem partition_cut_ge_one (β : ℝ) : 1 ≤ partition (cutEnergy S N) β := by
  rw [partition_cut]
  calc (1 : ℝ) = ∏ p ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => truncMode_ge_one N β p

theorem truncMode_le {β : ℝ} (hβ : 0 < β) (p : Nat.Primes) : truncMode N β p ≤ modePartition β p :=
  (summable_modeBoltzmann hβ p).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

/-- **THEOREM** (uniform in `N` and `S` on the cold side). For `β > 1` every prime cut has
`Z_{S,N}(β) ≤ ζ(β)`. -/
theorem partition_cut_le_zeta {β : ℝ} (hβ : 1 < β) :
    partition (cutEnergy S N) β ≤ gasPartition β := by
  have hβ0 : 0 < β := by linarith
  rw [partition_cut]
  calc ∏ p ∈ S, truncMode N β p ≤ ∏ p ∈ S, modePartition β p :=
        Finset.prod_le_prod₀ (fun p _ => (truncMode_pos N β p).le) fun p _ => truncMode_le N hβ0 p
    _ ≤ gasPartition β :=
        ge_of_tendsto (gasPartition_hasProd hβ) (Filter.eventually_atTop.mpr ⟨S, fun t ht =>
          FoldThermo.prod_mono_of_one_le' (fun p => (modePartition_gt_one hβ0 p).le) ht⟩)

/-- **THEOREM** (step 3: OBSTRUCTION on the cold side). For every prime cut (any `S`, any `N`),
every state `σ`, and `1 < β₁ ≤ β`:
`β₁ D(σ ‖ ρ_β) ≥ (β − β₁) ΔS − β ln ζ(β₁)`. The bound does not depend on `N` or `S`: on the cold side
the remainder is at least the fixed fraction `β/β₁ − 1` of the entropy moved, less a constant. -/
theorem prime_cold_obstruction {β β₁ : ℝ} (hβ₁ : 1 < β₁) (hβ : β₁ ≤ β)
    (σ : DensityMatrix (Config S N)) :
    (β - β₁) * (vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S N) β)) -
        β * Real.log (gasPartition β₁) ≤ β₁ * quantumRelEnt σ (gibbs (cutEnergy S N) β) := by
  have h := relEnt_ge (cutEnergy S N) (cutEnergy_nonneg S N) (by linarith) hβ
    (partition_cut_ge_one S N β) σ
  have hlog : Real.log (partition (cutEnergy S N) β₁) ≤ Real.log (gasPartition β₁) :=
    Real.log_le_log (partition_pos _ _) (partition_cut_le_zeta S N hβ₁)
  have hβ0 : 0 ≤ β := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog hβ0]

/-- `ζ(4) = π⁴/90` for the prime gas. -/
theorem gasPartition_four : gasPartition 4 = Real.pi ^ 4 / 90 := by
  have h := partition_eq_zeta (β := 4) (by norm_num)
  have h4 : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  rw [h4, riemannZeta_four] at h
  exact_mod_cast h

/-- **THEOREM** (step 3 at `β = 2π`, with `β₁ = 4`). For every prime cut and every state,
`4 D(σ ‖ ρ_{2π}) ≥ (2π − 4) ΔS − 2π ln(π⁴/90)`. -/
theorem two_pi_obstruction (σ : DensityMatrix (Config S N)) :
    (2 * Real.pi - 4) * (vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S N) (2 * Real.pi))) -
        2 * Real.pi * Real.log (Real.pi ^ 4 / 90) ≤
      4 * quantumRelEnt σ (gibbs (cutEnergy S N) (2 * Real.pi)) := by
  have h := prime_cold_obstruction S N (β := 2 * Real.pi) (β₁ := 4) (by norm_num)
    (by linarith [Real.pi_gt_three]) σ
  rwa [gasPartition_four] at h

/-- **THEOREM** (step 3: the obstruction in numbers). At `β = 2π`, for every prime cut (any `S`,
any `N`): whenever the matter's entropy rises by at least `ln 2` (one maximally entangled qubit
link), the remainder is at least a third of the entropy moved, `D ≥ ΔS/3`. -/
theorem two_pi_third (σ : DensityMatrix (Config S N))
    (hS : Real.log 2 ≤ vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S N) (2 * Real.pi))) :
    (vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S N) (2 * Real.pi))) / 3 ≤
      quantumRelEnt σ (gibbs (cutEnergy S N) (2 * Real.pi)) := by
  have h := two_pi_obstruction S N σ
  set dS := vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S N) (2 * Real.pi))
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hl2 := Real.log_two_gt_d9
  have hq : Real.pi ^ 4 / 90 - 1 ≤ 0.0824 := by
    have : Real.pi ^ 4 < 3.1416 ^ 4 := by
      exact pow_lt_pow_left₀ hpi2 (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have hlog : Real.log (Real.pi ^ 4 / 90) ≤ 0.0824 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans hq
  have hc : 2 * Real.pi * Real.log (Real.pi ^ 4 / 90) ≤ 2 * 3.1416 * 0.0824 := by
    have hl0 : 0 ≤ Real.log (Real.pi ^ 4 / 90) := by
      apply Real.log_nonneg
      have : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ hpi1 (by norm_num) (by norm_num)
      rw [le_div_iff₀ (by norm_num)]; norm_num at this ⊢; linarith
    have : 2 * Real.pi ≤ 2 * 3.1416 := by linarith
    calc 2 * Real.pi * Real.log (Real.pi ^ 4 / 90) ≤ 2 * 3.1416 * Real.log (Real.pi ^ 4 / 90) :=
          mul_le_mul_of_nonneg_right this hl0
      _ ≤ 2 * 3.1416 * 0.0824 := mul_le_mul_of_nonneg_left hlog (by norm_num)
  have hdS : 0.6931471803 ≤ dS := hl2.le.trans hS
  nlinarith

/-! ### The ball with a prime cut as its matter -/

/-- **THEOREM** (step 3 in the ball: OBSTRUCTION). Let a whole-link ball's matter be a prime cut
(any `S`, any `N`) at `β = 2π`. In every rest frame where it loses `k ≥ 1` links of entanglement
`E ≥ ln 2`, the remainder in `einstein_remainder` is at least a third of the signal:
`D(σ_u ‖ ρ) ≥ E k / 3`. -/
theorem prime_ball_obstruction {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (B : WholeLinkBall d A (Config S N)) (hρ : B.ρ = gibbs (cutEnergy S N) (2 * Real.pi))
    (hA : B.SectorIsArea) {u : Fin d → ℝ} (hu : IsRestFrame u) (hE : Real.log 2 ≤ B.E)
    (hk : B.linkGain u ≤ -1) :
    B.E * (-(B.linkGain u : ℝ)) / 3 ≤ B.remainder u := by
  have hbal := B.balance u
  rw [hA u hu] at hbal
  have hdS : B.deltaS_matter u = B.E * (-(B.linkGain u : ℝ)) := by linarith
  have hk' : (1 : ℝ) ≤ -(B.linkGain u : ℝ) := by
    have : (B.linkGain u : ℝ) ≤ -1 := by exact_mod_cast hk
    linarith
  have hge : Real.log 2 ≤ B.deltaS_matter u := by
    rw [hdS]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  unfold WholeLinkBall.deltaS_matter at hdS hge
  rw [hρ] at hdS hge
  have h := two_pi_third S N (B.σ u) hge
  rw [hdS] at h
  unfold WholeLinkBall.remainder
  rwa [hρ]

end Remainder

/-! ## §5. The unit -/

/-- **THEOREM** (the arithmetic of READING A; the reading itself is not derived). With `u = ħ` in
`gibbsBoost` ("one unit of the oscillators' parameter per radian of boost"), `β = 2πu/ħ = 2π`, and
`2π > 1`: the cold side. -/
theorem two_pi_cold {ħ : ℝ} (hħ : 0 < ħ) :
    2 * Real.pi * ħ / ħ = 2 * Real.pi ∧ 1 < 2 * Real.pi := by
  refine ⟨by field_simp, by linarith [Real.pi_gt_three]⟩

/-- **THEOREM** (the arithmetic of READING B; the reading itself is not derived). With `u = ħ/2π`
("one unit of the oscillators' parameter per full turn of the record's flow"), `β = 2πu/ħ = 1`: the
transition. -/
theorem unit_turn_transition {ħ : ℝ} (hħ : 0 < ħ) : 2 * Real.pi * (ħ / (2 * Real.pi)) / ħ = 1 := by
  have := Real.pi_pos
  field_simp

end

end Unification.RegistrationCore.UnboundedModes

#print axioms Unification.RegistrationCore.UnboundedModes.ham_isHermitian
#print axioms Unification.RegistrationCore.UnboundedModes.gibbsBoost
#print axioms Unification.RegistrationCore.UnboundedModes.boostCharge_gibbsBoost
#print axioms Unification.RegistrationCore.UnboundedModes.modEnergy_moved
#print axioms Unification.RegistrationCore.UnboundedModes.energy_diagState
#print axioms Unification.RegistrationCore.UnboundedModes.energy_eq_sum_diag
#print axioms Unification.RegistrationCore.UnboundedModes.energy_le_of_le
#print axioms Unification.RegistrationCore.UnboundedModes.le_energy_of_le
#print axioms Unification.RegistrationCore.UnboundedModes.reach
#print axioms Unification.RegistrationCore.UnboundedModes.logSum_ge
#print axioms Unification.RegistrationCore.UnboundedModes.cutEnergy_top
#print axioms Unification.RegistrationCore.UnboundedModes.cutEnergy_le_top
#print axioms Unification.RegistrationCore.UnboundedModes.cutEnergy_flip
#print axioms Unification.RegistrationCore.UnboundedModes.meanE_zero
#print axioms Unification.RegistrationCore.UnboundedModes.meanE_le_half
#print axioms Unification.RegistrationCore.UnboundedModes.capacity_cut
#print axioms Unification.RegistrationCore.UnboundedModes.restFrame_coord_le
#print axioms Unification.RegistrationCore.UnboundedModes.restFrame_quad_le
#print axioms Unification.RegistrationCore.UnboundedModes.carries_frames
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.balance
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.matter_first_law
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.signs
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.whole_link_equation
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.links_only_lost
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.energy_condition
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.eightPiG
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.einstein_remainder
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.einstein_of_uniform_remainder
#print axioms Unification.RegistrationCore.UnboundedModes.WholeLinkBall.whole_link_finite_vacuum
#print axioms Unification.RegistrationCore.UnboundedModes.tilt
#print axioms Unification.RegistrationCore.UnboundedModes.tilt_regime
#print axioms Unification.RegistrationCore.UnboundedModes.entropy_le_hotter
#print axioms Unification.RegistrationCore.UnboundedModes.relEnt_ge
#print axioms Unification.RegistrationCore.UnboundedModes.remainder_needs_room
#print axioms Unification.RegistrationCore.UnboundedModes.partition_cut_ge_one
#print axioms Unification.RegistrationCore.UnboundedModes.partition_cut_le_zeta
#print axioms Unification.RegistrationCore.UnboundedModes.prime_cold_obstruction
#print axioms Unification.RegistrationCore.UnboundedModes.gasPartition_four
#print axioms Unification.RegistrationCore.UnboundedModes.two_pi_obstruction
#print axioms Unification.RegistrationCore.UnboundedModes.two_pi_third
#print axioms Unification.RegistrationCore.UnboundedModes.prime_ball_obstruction
#print axioms Unification.RegistrationCore.UnboundedModes.two_pi_cold
#print axioms Unification.RegistrationCore.UnboundedModes.unit_turn_transition
