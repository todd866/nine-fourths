import Unification.Unruh
import Unification.RegistrationHeat.FoldThermo
import Unification.RegistrationHeat.CutStationarity
import Unification.RegistrationHeat.LostCapacity
import Unification.RegistrationHeat.KrausConvex

/-!
# The 2π: a pattern that continues through the horizon

Section AJ of `docs/REGISTRATION_HEAT.md`; premise 19 of `docs/ONTOLOGY.md`.

Every route to Einstein's equation in this library carried section T's named hypothesis
`ModularFlow.ModularIsBoost`: a horizon cut's modular Hamiltonian is `(2π/ħ)` times a boost charge.
Here it is a THEOREM for the cut's state of a finite family of patterns that continue through the
horizon, and the `2π` is two half-turns of the continuation.

**What the pattern is.** Premise 19: at a horizon nothing ends; the 3+1 structure breaks down and the
whole continues through it. A pattern of the whole read at a horizon of surface gravity `κ` with
boost frequency `ω/κ` is `x^{iω/κ}` on the near side. Continued as one analytic function to the far
side (`x ↦ −x`: half a turn of boost angle, `arg(−1) = π`) it picks up `e^{−πω/κ}`
(`Unruh.wedgeContinuation_eq`); the modulus is `t = Unruh.bogoliubovRatio (ω/κ)`.

**Inputs, and nothing else.** (i) the pattern is `x^{iω_j/κ}` on the near side (`WedgeModes`:
frequencies `ω_j > 0`, `κ > 0`, `ħ > 0`); (ii) it continues through the horizon as one analytic
function, so its far-side modulus is `t_j = |(−1)^{iω_j/κ}|` (premise 19, READING); (iii) the whole's
state of the pair is annihilated by the lowering operators of the continued pattern,
`a_R − t a_L†` and `a_L − t a_R†` (`Continued`, READING of (ii) for the state; COMPARISON: Unruh
1976; the mode expansion that produces these combinations from a field is not formalised).

**Rungs.** §1: one pattern on its whole ladder, amplitudes `ψ : ℕ → ℕ → ℝ`, coefficientwise (no
operator algebra). §2–§8: finitely many patterns, levels `0..N` of each (`Levels J N`), density
matrices.

**§1. The continuation forces the pairing.** `continued_iff`: `Continued t ψ` exactly when
`ψ(m, n) = δ_{mn} tⁿ ψ(0, 0)`. `continued_weights`, `continued_rindler`: normalised, the Schmidt
weights are `(1 − q) qⁿ` with `q = t² = e^{−2πω/κ}` (`Unruh.rindlerBase`), derived from the
continuation, not put in. `continued_reduced`: one side's state is diagonal with these weights,
entry by entry on the whole ladder. `continued_eq_squeeze`: they are the squared amplitudes of
`Unruh.squeezeAmplitude` at `artanh t`, so the field `RindlerModeReading.reduced_is_positive_squeeze`
follows from `Continued` up to signs. `continuedPair_spec`: the continued pair exists.

**§2. The cut's state.** Truncation: levels `0..N` of every mode kept and the pair weights
renormalised over them, `p_N(c) = w(c)/Σ_{c'} w(c')`, `w(c) = Π_j (1 − q_j) q_j^{c_j}`
(`truncWeight`, `cutState`). `pairWeight_of_continued`: `w(c) = Π_j ψ_j(c_j, c_j)²` for continued
pairs. `ptrB_pairVec`: the cut's state is one side of the pure truncated pair. `cutState_eq_gibbs`:
it is the Gibbs state of the boost charge `B(c) = Σ_j (ħω_j/κ) c_j` at `β = 2π/ħ`.

**§3. `ModularIsBoost` constructed** (`modular`, `modHam_cut`): `K = −ln ρ = (2π/ħ) B + ln Z`,
`B = Σ_j (ħω_j/κ) n̂_j`. One `2π/ħ` for every mode, whatever `ω_j`, `κ`, `N`.

**§4. The temperature, with no named hypothesis.** `kms_temperature_iff`: for one mode at least and
`N ≥ 1`, the cut's state is KMS for the boost clock at `T > 0` exactly when `T = ħκ/2π`.
`unruh_temperature`: the field `HorizonGeometry.unruh_temp` follows for a horizon with the family's
`κ`, `ħ`. `properFlow_eq_oscFlow`: the boost clock (angle `κt`) acts on the cut as each mode turning
at its own frequency `ω_j`.

**§5. The fold reading.** `kms_boost_angle_iff`: in boost angle the KMS period is exactly `2π`, for
every family. `kms_own_period_iff`: in the modes' own parameter it is `2π/κ`. `one_mode_period`: one
mode in its own ladder has `β = 2πω/κ` (section Y's `kms_period_iff`). `full_turn_two_half_turns`: the
period is `2 arg(−1)`, and `q_j = |(−1)^{iω_j/κ}|² = e^{−2 arg(−1) ω_j/κ}`. One period of the record's
own time (its modular flow) is one full turn of boost angle; the continuation from one side of the
cut to the other is half of it.

**§6. The prime oscillators as wedge modes** (`primeModes`, `prime_wedge_modes`): frequencies `log p`
give section Y's prime cut at `β = 2π/κ`; the cuts' weights stay bounded below over all finite sets
of primes (the whole splits into prime oscillators) exactly when `κ < 2π`.

**§7–§8. The capstones with `ModularIsBoost` discharged.** `heat_is_boost` (section AC's
`qHeat_boost`), `bits` (section T's `bits_first_law`). `ModeBall.toExchangeBall`: section Z's ball
with its matter sector these modes; `deltaS_matter_modes`: `δS_matter = (2π/κ) × (frequency added)`;
`einstein_eq`, `einstein_eq_within`: Einstein's equation with remaining hypotheses `ExactLinkDeficit`
(or `LinkDeficit τ`), `BallModularEnergy`, `Equilibrium`. `boostCharge_mem`: every state of the cut
has `0 ≤ ⟨B⟩ ≤ (ħN/κ) Σ_j ω_j`; `finite_charge_vacuum`: section AD's obstruction holds with
`|T_ab u^a u^b + X| ≤ B_max/coef` in every rest frame, so `T_ab ∝ g_ab`.

**Not shown.** The untruncated cut (a `DensityMatrix` on `Levels J ℕ` needs trace-class operators
on `ℓ²`); a field's worth of modes; a horizon that is not a Rindler wedge; the operator step from a
field's mode expansion to `Continued`.
-/

namespace Unification.RegistrationCore.RindlerModes

open MeasurementAsErasure Matrix Filter Topology
open Unification.Unruh
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.FoldThermo
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The pairing from the continuation (the whole ladder, coefficientwise) -/

/-- Amplitudes `ψ m n` of `|m⟩_L |n⟩_R`: the two sides of one pattern of the whole, left and right
of the cut, on the whole (untruncated) ladder of each side. -/
abbrev Pair := ℕ → ℕ → ℝ

/-- `a_R ψ`: lowers the right side's level, `(a_R ψ)(m, n) = √(n+1) ψ(m, n+1)`. -/
def lowerR (ψ : Pair) : Pair := fun m n => Real.sqrt ((n : ℝ) + 1) * ψ m (n + 1)

/-- `a_L ψ`: lowers the left side's level, `(a_L ψ)(m, n) = √(m+1) ψ(m+1, n)`. -/
def lowerL (ψ : Pair) : Pair := fun m n => Real.sqrt ((m : ℝ) + 1) * ψ (m + 1) n

/-- `a_L† ψ`: raises the left side's level, `(a_L† ψ)(m, n) = √m ψ(m−1, n)`. -/
def raiseL (ψ : Pair) : Pair
  | 0, _ => 0
  | m + 1, n => Real.sqrt ((m : ℝ) + 1) * ψ m n

/-- `a_R† ψ`: raises the right side's level, `(a_R† ψ)(m, n) = √n ψ(m, n−1)`. -/
def raiseR (ψ : Pair) : Pair
  | _, 0 => 0
  | m, n + 1 => Real.sqrt ((n : ℝ) + 1) * ψ m n

/-- **INPUT (iii), READING of premise 19.** The pattern `x^{iω/κ}` continues through the horizon as one
analytic function; its continuation to the other side carries the modulus `t = |(−1)^{iω/κ}|`
(`Unruh.bogoliubovRatio`). The whole's state of the pair is the one annihilated by the lowering
operators of the continued pattern, `a_R − t a_L†` and `a_L − t a_R†` (COMPARISON: Unruh 1976; the
mode expansion that produces these two combinations from a field is not formalised here). -/
def Continued (t : ℝ) (ψ : Pair) : Prop :=
  (∀ m n, lowerR ψ m n = t * raiseL ψ m n) ∧ (∀ m n, lowerL ψ m n = t * raiseR ψ m n)

theorem sqrt_succ_ne (n : ℕ) : Real.sqrt ((n : ℝ) + 1) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

/-- **THEOREM** (the continuation forces the pairing). A pair is annihilated by the continued
pattern's lowering operators exactly when it is `ψ(m, n) = δ_{mn} tⁿ ψ(0, 0)`: each level on one
side is paired with the same level on the other, with amplitude falling by `t` per level. -/
theorem continued_iff (t : ℝ) (ψ : Pair) :
    Continued t ψ ↔ ∀ m n, ψ m n = if m = n then t ^ n * ψ 0 0 else 0 := by
  constructor
  · rintro ⟨hA, hB⟩ m
    induction m with
    | zero =>
      intro n
      cases n with
      | zero => simp
      | succ k =>
        have h := hA 0 k
        simp only [lowerR, raiseL, mul_zero] at h
        rw [(mul_eq_zero.mp h).resolve_left (sqrt_succ_ne k), ite_eq_right (by omega)]
    | succ m ih =>
      intro n
      cases n with
      | zero =>
        have h := hB m 0
        simp only [lowerL, raiseR, mul_zero] at h
        rw [(mul_eq_zero.mp h).resolve_left (sqrt_succ_ne m), ite_eq_right (by omega)]
      | succ k =>
        have h := hA (m + 1) k
        simp only [lowerR, raiseL] at h
        rw [ih k] at h
        by_cases hmk : m = k
        · subst hmk
          rw [ite_eq_left rfl] at h
          rw [ite_eq_left rfl]
          apply mul_left_cancel₀ (sqrt_succ_ne m)
          rw [h]; ring
        · rw [ite_eq_right hmk, mul_zero, mul_zero] at h
          rw [(mul_eq_zero.mp h).resolve_left (sqrt_succ_ne k), ite_eq_right (by omega)]
  · intro h
    refine ⟨fun m n => ?_, fun m n => ?_⟩
    · cases m with
      | zero =>
        simp only [lowerR, raiseL, mul_zero]
        rw [h 0 (n + 1), ite_eq_right (by omega), mul_zero]
      | succ m =>
        simp only [lowerR, raiseL]
        rw [h (m + 1) (n + 1), h m n]
        by_cases hmn : m = n
        · subst hmn; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ite_eq_right (by omega), ite_eq_right hmn]; ring
    · cases n with
      | zero =>
        simp only [lowerL, raiseR, mul_zero]
        rw [h (m + 1) 0, ite_eq_right (by omega), mul_zero]
      | succ n =>
        simp only [lowerL, raiseR]
        rw [h (m + 1) (n + 1), h m n]
        by_cases hmn : m = n
        · subst hmn; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ite_eq_right (by omega), ite_eq_right hmn]; ring

/-- **THEOREM** (the Schmidt weights). A continued pair normalised on its diagonal
(`Σ_n ψ(n, n)² = 1`) with `t² < 1` has `ψ(n, n)² = (1 − t²) t^{2n}`. -/
theorem continued_weights {t : ℝ} (ht : t ^ 2 < 1) {ψ : Pair} (hψ : Continued t ψ)
    (hnorm : HasSum (fun n => ψ n n ^ 2) 1) (n : ℕ) :
    ψ n n ^ 2 = schmidtCoeffSq (t ^ 2) n := by
  have hd : ∀ k, ψ k k ^ 2 = ψ 0 0 ^ 2 * (t ^ 2) ^ k := by
    intro k; rw [(continued_iff t ψ).mp hψ k k, ite_eq_left rfl, ← pow_mul]; ring
  have hgeom : HasSum (fun k => ψ k k ^ 2) (ψ 0 0 ^ 2 * (1 - t ^ 2)⁻¹) := by
    exact ((hasSum_geometric_of_lt_one (sq_nonneg t) ht).mul_left _).congr_fun hd
  have hne : 1 - t ^ 2 ≠ 0 := by linarith
  have h00 : ψ 0 0 ^ 2 = 1 - t ^ 2 := by
    have := hgeom.unique hnorm
    field_simp at this; linarith
  rw [hd, h00, schmidtCoeffSq]

/-- **THEOREM** (one side's state is diagonal with these weights). For a continued pair,
`Σ_n ψ(m, n) ψ(m', n) = δ_{mm'} ψ(m, m)²`: the reduced state of the left side, entry by entry. -/
theorem continued_reduced {t : ℝ} {ψ : Pair} (hψ : Continued t ψ) (m m' : ℕ) :
    HasSum (fun n => ψ m n * ψ m' n) (if m = m' then ψ m m ^ 2 else 0) := by
  have h := (continued_iff t ψ).mp hψ
  by_cases hmm : m = m'
  · subst hmm
    rw [ite_eq_left rfl]
    convert hasSum_single (f := fun n => ψ m n * ψ m n) m (fun n hn => ?_) using 1
    · ring
    · show ψ m n * ψ m n = 0
      rw [h m n, ite_eq_right (fun e => hn e.symm), mul_zero]
  · rw [ite_eq_right hmm]
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
    funext n
    by_cases hn : m = n
    · subst hn; rw [h m' m, ite_eq_right (Ne.symm hmm), mul_zero]
    · rw [h m n, ite_eq_right hn, zero_mul]

/-- **THEOREM** (the weights come from the continuation). With `t = |(−1)^{iω/κ}|`
(`bogoliubovRatio`), a normalised continued pair has the Schmidt weights `(1 − q) qⁿ`,
`q = e^{−2πω/κ}` (`rindlerBase`): the base is the square of the half-turn's modulus. -/
theorem continued_rindler {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) {ψ : Pair}
    (hψ : Continued (bogoliubovRatio (ω / κ)) ψ) (hnorm : HasSum (fun n => ψ n n ^ 2) 1)
    (n : ℕ) : ψ n n ^ 2 = schmidtCoeffSq (rindlerBase ω κ) n := by
  have hI := rindlerBase_mem_Ioo ω κ hω hκ
  rw [rindlerBase_eq_continuation] at hI ⊢
  exact continued_weights hI.2 hψ hnorm n

/-- **THEOREM**. The same weights are the squared amplitudes of the positive two-mode squeeze at the
rapidity `artanh t` (`Unruh.squeezeAmplitude`): `RindlerModeReading.reduced_is_positive_squeeze`
is, up to the sign of each amplitude, a consequence of `Continued`. -/
theorem continued_eq_squeeze {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) {ψ : Pair}
    (hψ : Continued (bogoliubovRatio (ω / κ)) ψ) (hnorm : HasSum (fun n => ψ n n ^ 2) 1)
    (n : ℕ) : ψ n n ^ 2 = squeezeAmplitude (squeezeRapidity ω κ) n ^ 2 := by
  rw [continued_rindler hω hκ hψ hnorm, squeezeAmplitude_sq, ← rindlerBase_eq_tanh_sq ω κ hω hκ]

/-- The continued pair at modulus `t`: `ψ(m, n) = δ_{mn} √(1 − t²) tⁿ`. -/
def continuedPair (t : ℝ) : Pair := fun m n => if m = n then t ^ n * Real.sqrt (1 - t ^ 2) else 0

/-- **THEOREM** (the continued pair exists and is normalised). -/
theorem continuedPair_spec {t : ℝ} (ht : t ^ 2 < 1) :
    Continued t (continuedPair t) ∧ HasSum (fun n => continuedPair t n n ^ 2) 1 := by
  refine ⟨(continued_iff t _).mpr fun m n => ?_, ?_⟩
  · simp only [continuedPair, pow_zero, one_mul]
    split_ifs <;> ring
  · have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    convert hasSum_schmidt (t ^ 2) (sq_nonneg t) ht using 1
    funext n
    simp only [continuedPair, ↓reduceIte, schmidtCoeffSq, mul_pow, hs, ← pow_mul]
    ring

/-! ## §2. A finite family of wedge modes, truncated: the cut's state -/

/-- A finite family of patterns of the whole that continue through one horizon: boost frequencies
`ω_j / κ` (INPUT (i): the pattern is `x^{iω_j/κ}` on the near side, a pattern with boost frequency
`ω_j / κ`), `κ > 0` the horizon's surface gravity, `ħ > 0`. -/
structure WedgeModes (J : Type*) where
  ħ : ℝ
  ħ_pos : 0 < ħ
  κ : ℝ
  κ_pos : 0 < κ
  ω : J → ℝ
  ω_pos : ∀ j, 0 < ω j

/-- Levels `0, …, N` of every mode of the family: the truncation. -/
abbrev Levels (J : Type*) (N : ℕ) := J → Fin (N + 1)

variable {J : Type*} [Fintype J] [DecidableEq J]

namespace WedgeModes

variable (W : WedgeModes J)

/-- The geometric base of mode `j`, DERIVED from the continuation: `q_j = |(−1)^{iω_j/κ}|²`. -/
def base (j : J) : ℝ := bogoliubovRatio (W.ω j / W.κ) ^ 2

theorem base_eq_rindler (j : J) : W.base j = rindlerBase (W.ω j) W.κ :=
  (rindlerBase_eq_continuation _ _).symm

theorem base_mem (j : J) : 0 < W.base j ∧ W.base j < 1 := by
  rw [base_eq_rindler]; exact rindlerBase_mem_Ioo _ _ (W.ω_pos j) W.κ_pos

/-- The pair weight of a configuration: the product of the modes' Schmidt weights
`(1 − q_j) q_j^{c_j}`. -/
def pairWeight {N : ℕ} (c : Levels J N) : ℝ := ∏ j, schmidtCoeffSq (W.base j) (c j)

/-- The boost charge of a configuration, `Σ_j (ħ ω_j / κ) c_j`: per quantum, energy `ħ ω_j` times
the label `1/κ`, an action. -/
def boostEig {N : ℕ} (c : Levels J N) : ℝ := ∑ j, W.ħ * W.ω j / W.κ * ((c j : ℕ) : ℝ)

/-- The configuration's frequency, `Σ_j ω_j c_j` (energy over `ħ`). -/
def freqEnergy {N : ℕ} (c : Levels J N) : ℝ := ∑ j, W.ω j * ((c j : ℕ) : ℝ)

theorem boostEig_eq {N : ℕ} (c : Levels J N) : W.boostEig c = W.ħ / W.κ * W.freqEnergy c := by
  rw [boostEig, freqEnergy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem prod_one_sub_base_ne : (∏ j, (1 - W.base j)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (W.base_mem j).2.ne'

/-- **THEOREM**. The pair weight is a constant times the Boltzmann weight of the boost charge at
`β = 2π/ħ`: `w(c) = Π_j (1 − q_j) · e^{−(2π/ħ) B(c)}`. -/
theorem pairWeight_eq {N : ℕ} (c : Levels J N) :
    W.pairWeight c = (∏ j, (1 - W.base j)) * weight W.boostEig (2 * Real.pi / W.ħ) c := by
  simp only [pairWeight, schmidtCoeffSq, Finset.prod_mul_distrib]
  congr 1
  rw [weight, boostEig, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [base_eq_rindler, rindlerBase, ← Real.exp_nat_mul]
  congr 1
  field_simp [W.ħ_pos.ne', W.κ_pos.ne']

theorem div_sum_eq_prob {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : ι → ℝ)
    (β a : ℝ) (ha : a ≠ 0) (f : ι → ℝ) (hf : ∀ c, f c = a * weight E β c) (c : ι) :
    f c / ∑ c', f c' = prob E β c := by
  simp only [hf, ← Finset.mul_sum, prob, partition]
  exact mul_div_mul_left _ _ ha

/-- The truncated weight: levels `0..N` of every mode kept, the pair weights renormalised over the
truncation, `p_N(c) = w(c) / Σ_{c'} w(c')`. -/
def truncWeight {N : ℕ} (c : Levels J N) : ℝ := W.pairWeight c / ∑ c' : Levels J N, W.pairWeight c'

theorem truncWeight_eq {N : ℕ} (c : Levels J N) :
    W.truncWeight c = prob W.boostEig (2 * Real.pi / W.ħ) c :=
  div_sum_eq_prob _ _ _ W.prod_one_sub_base_ne _ W.pairWeight_eq c

theorem truncWeight_pos {N : ℕ} (c : Levels J N) : 0 < W.truncWeight c := by
  rw [truncWeight_eq]; exact prob_pos _ _ _

/-- The truncated cut's matrix, `diag(p_N)`. -/
def truncMat (N : ℕ) : Matrix (Levels J N) (Levels J N) ℂ :=
  diagonal fun c => ((W.truncWeight c : ℝ) : ℂ)

/-- **THEOREM**. The truncated cut's matrix is the Gibbs state of the boost charge at `β = 2π/ħ`. -/
theorem truncMat_eq_gibbs (N : ℕ) :
    W.truncMat N = (gibbs W.boostEig (2 * Real.pi / W.ħ)).mat := by
  simp only [truncMat, gibbs, truncWeight_eq]

/-- **The cut's state** of the family, truncated at level `N`: one side's state of the continued
pairs, levels `0..N`, renormalised. -/
def cutState (N : ℕ) : DensityMatrix (Levels J N) where
  mat := W.truncMat N
  posSemidef := by rw [truncMat_eq_gibbs]; exact (gibbs _ _).posSemidef
  trace_eq_one := by rw [truncMat_eq_gibbs]; exact (gibbs _ _).trace_eq_one

theorem cutState_eq_gibbs (N : ℕ) : W.cutState N = gibbs W.boostEig (2 * Real.pi / W.ħ) :=
  DensityMatrix.ext (W.truncMat_eq_gibbs N)

theorem cut_faithful (N : ℕ) : Faithful (W.cutState N) := by
  rw [cutState_eq_gibbs]; exact gibbs_faithful _ _

/-- **THEOREM** (the cut's weights are the continued pairs' weights). For any family of normalised
continued pairs `ψ_j` at the moduli `t_j = |(−1)^{iω_j/κ}|`, the pair weight of a configuration is
`Π_j ψ_j(c_j, c_j)²`. -/
theorem pairWeight_of_continued (ψ : J → Pair)
    (hψ : ∀ j, Continued (bogoliubovRatio (W.ω j / W.κ)) (ψ j))
    (hnorm : ∀ j, HasSum (fun n => ψ j n n ^ 2) 1) {N : ℕ} (c : Levels J N) :
    W.pairWeight c = ∏ j, ψ j (c j) (c j) ^ 2 := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [continued_rindler (W.ω_pos j) W.κ_pos (hψ j) (hnorm j), base_eq_rindler]

/-- The truncated pair as a pure vector on `left × right`: `Σ_c √p_N(c) |c⟩|c⟩`. -/
def pairVec (N : ℕ) : Levels J N × Levels J N → ℂ :=
  fun x => if x.1 = x.2 then ((Real.sqrt (W.truncWeight x.1) : ℝ) : ℂ) else 0

/-- **THEOREM** (the cut's state is one side of the pure pair). Tracing the far side out of the pure
truncated pair gives the cut's state. -/
theorem ptrB_pairVec (N : ℕ) :
    ptrB (vecMulVec (W.pairVec N) (star (W.pairVec N))) = (W.cutState N).mat := by
  ext i j
  simp only [ptrB, vecMulVec_apply, Pi.star_apply, pairVec]
  rw [Finset.sum_eq_single i]
  · change _ = diagonal _ i j
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (W.truncWeight_pos i).le]
    · rw [ite_eq_right (Ne.symm h), star_zero, mul_zero, diagonal_apply_ne _ h]
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
  · simp

/-! ## §3. `ModularIsBoost` is a theorem for these states -/

theorem ham_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ) :
    (ham E).IsHermitian := by
  rw [IsHermitian, ham, diagonal_conjTranspose]
  congr 1

/-- **THEOREM** (`ModularFlow.ModularIsBoost`, constructed). The cut's state of a family of
continued patterns has modular Hamiltonian `K = (2π/ħ) B + ln Z`, with `B = Σ_j (ħ ω_j/κ) n̂_j` the
boost charge. One `2π/ħ` for every mode, whatever `ω_j`, `κ` and `N`. -/
def modular (N : ℕ) : ModularIsBoost (W.cutState N) where
  ħ := W.ħ
  ħ_pos := W.ħ_pos
  κ := W.κ
  κ_pos := W.κ_pos
  boost := ham W.boostEig
  boost_isHermitian := ham_isHermitian _
  shift := Real.log (partition W.boostEig (2 * Real.pi / W.ħ))
  modHam_eq := by rw [W.cutState_eq_gibbs, modHam_gibbs]

/-- **THEOREM** (the statement of `modular`, written out). -/
theorem modHam_cut (N : ℕ) :
    modHam (W.cutState N) = ((2 * Real.pi / W.ħ : ℝ) : ℂ) • ham W.boostEig +
      ((Real.log (partition (W.boostEig (N := N)) (2 * Real.pi / W.ħ)) : ℝ) : ℂ) •
        (1 : Matrix (Levels J N) (Levels J N) ℂ) :=
  (W.modular N).modHam_eq

/-! ## §4. The KMS temperature, with no named hypothesis -/

theorem boostEig_nonconst [Nonempty J] {N : ℕ} (hN : 1 ≤ N) :
    ∃ c d : Levels J N, W.boostEig c ≠ W.boostEig d := by
  have hpos : 0 < ∑ j : J, W.ħ * W.ω j / W.κ := Finset.sum_pos (fun j _ => by
    have := W.ω_pos j; have := W.ħ_pos; have := W.κ_pos; positivity) Finset.univ_nonempty
  have h0 : W.boostEig (N := N) (fun _ => 0) = 0 := by simp [boostEig]
  have h1 : W.boostEig (N := N) (fun _ => ⟨1, by omega⟩) = ∑ j, W.ħ * W.ω j / W.κ := by
    simp [boostEig]
  exact ⟨fun _ => 0, fun _ => ⟨1, by omega⟩, by rw [h0, h1]; exact hpos.ne⟩

theorem two_pi_div_ħ_ne : 2 * Real.pi / W.ħ ≠ 0 := by
  have := W.ħ_pos; have := Real.pi_pos; positivity

/-- The cut's state is not maximally mixed once one mode and one excited level are kept. -/
theorem cut_nontrivial [Nonempty J] {N : ℕ} (hN : 1 ≤ N) :
    ∃ i j, ew (W.cutState N) i ≠ ew (W.cutState N) j := by
  obtain ⟨c, d, hcd⟩ := W.boostEig_nonconst hN
  rw [W.cutState_eq_gibbs]
  refine ew_ne_of_diag_ne (c := c) (d := d) ?_
  simp only [gibbs, diagonal_apply_eq]
  exact fun h => prob_ne _ W.two_pi_div_ħ_ne hcd (Complex.ofReal_injective h)

/-- **THEOREM** (the temperature). For a family with at least one mode, truncated at `N ≥ 1`: the
cut's state is KMS for the boost clock (`properFlow`, boost angle `κ t`) at temperature `T > 0`
exactly when `T = ħκ/2π` (`k_B = 1`). No named hypothesis: `ModularIsBoost` is `W.modular N`. -/
theorem kms_temperature_iff [Nonempty J] {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) :
    (∀ A B : Matrix (Levels J N) (Levels J N) ℂ,
      ((W.cutState N).mat * A * (W.modular N).properFlow (((W.ħ / T : ℝ) : ℂ) * Complex.I) B).trace
        = ((W.cutState N).mat * B * A).trace) ↔ T = W.ħ * W.κ / (2 * Real.pi) :=
  (W.modular N).kms_temperature_iff (W.cut_faithful N) (W.cut_nontrivial hN) hT

/-- **THEOREM** (`HorizonGeometry.unruh_temp` from the continuation). For a horizon whose `κ` and
`ħ` are the family's, any KMS temperature of the cut's state is `ħκ/2π`. -/
theorem unruh_temperature [Nonempty J] {N : ℕ} (hN : 1 ≤ N) {d : ℕ}
    (H : Unification.Jacobson.HorizonGeometry d) (hκ : W.κ = H.κ) (hħ : W.ħ = H.ħ) {T : ℝ}
    (hT : 0 < T)
    (hkms : ∀ A B : Matrix (Levels J N) (Levels J N) ℂ,
      ((W.cutState N).mat * A * (W.modular N).properFlow (((W.ħ / T : ℝ) : ℂ) * Complex.I) B).trace
        = ((W.cutState N).mat * B * A).trace) :
    T = H.ħ * H.κ / (2 * Real.pi) :=
  (W.modular N).unruh_temp_of_kms H hκ hħ (W.cut_faithful N) (W.cut_nontrivial hN) hT hkms

/-- **THEOREM** (the boost clock is the modes' own turning). The clock whose boost angle is `κ t`
acts on the cut as each mode turning at its own frequency: `properFlow t = e^{itΩ} · e^{−itΩ}`,
`Ω = Σ_j ω_j n̂_j` (`FoldThermo.oscFlow` of `freqEnergy`). -/
theorem properFlow_eq_oscFlow (N : ℕ) (t : ℂ) (A : Matrix (Levels J N) (Levels J N) ℂ) :
    (W.modular N).properFlow t A = oscFlow W.freqEnergy t A := by
  rw [ModularIsBoost.properFlow_eq_recordFlow]
  change recordFlow (W.cutState N) (W.κ * t / (2 * Real.pi)) A = _
  rw [W.cutState_eq_gibbs, recordFlow_gibbs]
  ext c d
  rw [oscFlow_apply, oscFlow_apply, W.boostEig_eq, W.boostEig_eq]
  congr 2
  have := W.ħ_pos.ne'; have := W.κ_pos.ne'; have := Real.pi_ne_zero
  push_cast
  field_simp

/-! ## §5. The fold reading: one period of the record's time is one full turn of boost angle -/

/-- **THEOREM** (rescaling a Gibbs state). Two energies and inverse temperatures with the same
products `β E` give the same state. -/
theorem gibbs_rescale {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E E' : ι → ℝ}
    {β β' : ℝ} (h : ∀ c, β * E c = β' * E' c) : gibbs E β = gibbs E' β' := by
  have hw : ∀ c, weight E β c = weight E' β' c := fun c => by rw [weight, weight, neg_mul, neg_mul, h]
  have hZ : partition E β = partition E' β' := Finset.sum_congr rfl fun c _ => hw c
  apply DensityMatrix.ext
  simp only [gibbs, prob, hw, hZ]

/-- **THEOREM**. In the modes' own frequency, the cut's state is the Gibbs state at `β = 2π/κ`. -/
theorem cutState_eq_freq (N : ℕ) : W.cutState N = gibbs W.freqEnergy (2 * Real.pi / W.κ) := by
  rw [W.cutState_eq_gibbs]
  refine gibbs_rescale fun c => ?_
  rw [W.boostEig_eq]
  have := W.ħ_pos.ne'; have := W.κ_pos.ne'
  field_simp

/-- **THEOREM** (KMS in boost angle: period `2π` for every family). For a family with one mode at
least, truncated at `N ≥ 1`, the cut's state satisfies the KMS identity for the boost by imaginary
angle `iθ` exactly when `θ = 2π`, whatever the frequencies `ω_j`, the surface gravity `κ` and `N`. -/
theorem kms_boost_angle_iff [Nonempty J] {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    (∀ A B : Matrix (Levels J N) (Levels J N) ℂ,
      ((W.cutState N).mat * A * (W.modular N).boostFlow ((θ : ℂ) * Complex.I) B).trace =
        ((W.cutState N).mat * B * A).trace) ↔ θ = 2 * Real.pi := by
  have e : ∀ B : Matrix (Levels J N) (Levels J N) ℂ,
      (W.modular N).boostFlow ((θ : ℂ) * Complex.I) B =
        recordFlow (W.cutState N) (((θ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) B := by
    intro B
    rw [(W.modular N).recordFlow_eq_boostFlow]
    congr 1
    have := Real.pi_ne_zero
    push_cast; field_simp
  simp_rw [e]
  rw [kms_iff (W.cut_faithful N) (W.cut_nontrivial hN), div_eq_one_iff_eq Real.two_pi_pos.ne']

theorem freqEnergy_nonconst [Nonempty J] {N : ℕ} (hN : 1 ≤ N) :
    ∃ c d : Levels J N, W.freqEnergy c ≠ W.freqEnergy d := by
  obtain ⟨c, d, h⟩ := W.boostEig_nonconst hN
  refine ⟨c, d, fun h' => h ?_⟩
  rw [W.boostEig_eq, W.boostEig_eq, h']

/-- **THEOREM** (KMS in the modes' own parameter). In the parameter of the modes' own turning
(`oscFlow` of `Σ ω_j n̂_j`), the KMS period is `θ = 2π/κ`: a full turn of boost angle, `2π`, read
at the boost rate `κ`. -/
theorem kms_own_period_iff [Nonempty J] {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    (∀ A B : Matrix (Levels J N) (Levels J N) ℂ,
      ((W.cutState N).mat * A * oscFlow W.freqEnergy ((θ : ℂ) * Complex.I) B).trace =
        ((W.cutState N).mat * B * A).trace) ↔ θ = 2 * Real.pi / W.κ := by
  rw [W.cutState_eq_freq]
  have : 2 * Real.pi / W.κ ≠ 0 := by have := W.κ_pos; have := Real.pi_pos; positivity
  exact kms_period_iff _ this (W.freqEnergy_nonconst hN) θ

/-- The ladder of one mode: level `n` of the single mode. -/
def ladder {N : ℕ} (c : Levels Unit N) : ℝ := ((c () : ℕ) : ℝ)

/-- **THEOREM** (one mode: the period in its own ladder is `β = 2πω/κ`). For a single mode
truncated at `N ≥ 1`, the cut's state is the Gibbs state of the ladder `n` at `β = 2πω/κ`, and its
KMS period in the ladder's parameter is exactly `2πω/κ`. -/
theorem one_mode_period (W : WedgeModes Unit) {N : ℕ} (hN : 1 ≤ N) :
    W.cutState N = gibbs ladder (2 * Real.pi * W.ω () / W.κ) ∧
      ∀ θ : ℝ, (∀ A B : Matrix (Levels Unit N) (Levels Unit N) ℂ,
        ((W.cutState N).mat * A * oscFlow ladder ((θ : ℂ) * Complex.I) B).trace =
          ((W.cutState N).mat * B * A).trace) ↔ θ = 2 * Real.pi * W.ω () / W.κ := by
  have hst : W.cutState N = gibbs ladder (2 * Real.pi * W.ω () / W.κ) := by
    rw [W.cutState_eq_freq]
    refine gibbs_rescale fun c => ?_
    simp only [freqEnergy, ladder, Finset.univ_unique, Finset.sum_singleton]
    rw [show (default : Unit) = () from rfl]
    ring
  refine ⟨hst, fun θ => ?_⟩
  rw [hst]
  have hβ : 2 * Real.pi * W.ω () / W.κ ≠ 0 := by
    have := W.κ_pos; have := Real.pi_pos; have := W.ω_pos (); positivity
  refine kms_period_iff _ hβ ⟨fun _ => 0, fun _ => ⟨1, by omega⟩, ?_⟩ θ
  simp [ladder]

/-- **THEOREM** (the full turn is two half-turns of the continuation). For every family with one
mode at least, truncated at `N ≥ 1`:
1. the KMS period in boost angle is `2 arg(−1)`: twice the angle of the continuation from one side of
   the cut to the other (`Unruh.arg_neg_real_of_pos`);
2. each mode's base is the squared modulus of that continuation,
   `q_j = |(−1)^{iω_j/κ}|² = e^{−2 arg(−1) ω_j/κ}`. -/
theorem full_turn_two_half_turns [Nonempty J] {N : ℕ} (hN : 1 ≤ N) :
    (∀ θ : ℝ, (∀ A B : Matrix (Levels J N) (Levels J N) ℂ,
      ((W.cutState N).mat * A * (W.modular N).boostFlow ((θ : ℂ) * Complex.I) B).trace =
        ((W.cutState N).mat * B * A).trace) ↔ θ = 2 * Complex.arg (-1)) ∧
      ∀ j, W.base j = ‖wedgeContinuation 1 (W.ω j / W.κ)‖ ^ 2 ∧
        W.base j = Real.exp (-(2 * Complex.arg (-1)) * (W.ω j / W.κ)) := by
  refine ⟨fun θ => by rw [Complex.arg_neg_one]; exact W.kms_boost_angle_iff hN θ, fun j => ⟨rfl, ?_⟩⟩
  rw [base_eq_rindler, rindlerBase, Complex.arg_neg_one]
  congr 1; ring

end WedgeModes

/-! ## §6. The prime oscillators as wedge modes -/

section Primes

open Unification.Primes

/-- The prime oscillators of `S` as wedge modes of a horizon of surface gravity `κ`: mode `p` at
frequency `log p` (`Primes.modeEnergy`), so boost frequency `log p / κ`. -/
def primeModes (S : Finset Nat.Primes) (ħ κ : ℝ) (hħ : 0 < ħ) (hκ : 0 < κ) : WedgeModes S where
  ħ := ħ
  ħ_pos := hħ
  κ := κ
  κ_pos := hκ
  ω p := modeEnergy p.1
  ω_pos p := modeEnergy_pos p.1

/-- **THEOREM** (the prime cut is the wedge-mode cut at `β = 2π/κ`). For the prime oscillators
of `S` read as wedge modes, the cut's state is section Y's prime cut at `β = 2π/κ`; and the cuts'
weights stay bounded below over all finite sets of primes (the whole splits into prime
oscillators, `CondensationAxis.splits_iff`) exactly when `κ < 2π`. -/
theorem prime_wedge_modes (S : Finset Nat.Primes) (N : ℕ) {ħ κ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ) :
    (primeModes S ħ κ hħ hκ).cutState N = gibbs (cutEnergy S N) (2 * Real.pi / κ) ∧
      ((∃ m > 0, ∀ S' : Finset Nat.Primes, m ≤ groundWeight S' (2 * Real.pi / κ)) ↔
        κ < 2 * Real.pi) := by
  refine ⟨?_, ?_⟩
  · rw [WedgeModes.cutState_eq_freq]
    refine WedgeModes.gibbs_rescale fun c => ?_
    simp only [WedgeModes.freqEnergy, cutEnergy, primeModes]
    congr 1
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · have hβ : 0 < 2 * Real.pi / κ := by have := Real.pi_pos; positivity
    rw [groundWeight_bounded_iff hβ, one_lt_div hκ]

end Primes

/-! ## §7. The capstones with `ModularIsBoost` discharged -/

namespace WedgeModes

variable (W : WedgeModes J)

/-- **THEOREM** (section AC's heat). At `T = ħκ/2π` the heat a crossing draws from the cut of
wedge modes is `κ` times the boost charge gained. -/
theorem heat_is_boost (N : ℕ) {T : ℝ} (hT : T = W.ħ * W.κ / (2 * Real.pi))
    (σ : DensityMatrix (Levels J N)) :
    LostCapacity.qHeat 1 T (W.cutState N) σ =
      W.κ * (boostCharge (W.modular N) σ - boostCharge (W.modular N) (W.cutState N)) :=
  LostCapacity.qHeat_boost (W.modular N) hT σ

/-- **THEOREM** (section T's first law in bits). The bits the cut of wedge modes gains are
`(2π/ln 2) δ⟨B⟩/ħ − D(σ ‖ ρ)/ln 2`. -/
theorem bits (N : ℕ) (σ : DensityMatrix (Levels J N)) :
    (vonNeumannEntropy σ - vonNeumannEntropy (W.cutState N)) / Real.log 2 =
      2 * Real.pi / Real.log 2 *
          ((boostCharge (W.modular N) σ - boostCharge (W.modular N) (W.cutState N)) / W.ħ) -
        quantumRelEnt σ (W.cutState N) / Real.log 2 :=
  bits_first_law (W.modular N) σ

theorem re_trace_mul_ham {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (E : ι → ℝ) : (X * ham E).trace.re = ∑ c, (X c c).re * E c := by
  simp only [ham, mul_diagonal, Matrix.trace, Matrix.diag, Complex.re_sum, Complex.re_mul_ofReal]

/-- **THEOREM**. The boost charge of a state of the cut: `⟨B⟩_σ = Σ_c σ_cc (ħ/κ) Σ_j ω_j c_j`. -/
theorem boostCharge_eq (N : ℕ) (σ : DensityMatrix (Levels J N)) :
    boostCharge (W.modular N) σ = ∑ c, (σ.mat c c).re * W.boostEig c :=
  re_trace_mul_ham _ _

theorem boostEig_le {N : ℕ} (c : Levels J N) :
    W.boostEig c ≤ ∑ j, W.ħ * W.ω j / W.κ * (N : ℝ) := by
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : 0 ≤ W.ħ * W.ω j / W.κ := by
    have := W.ω_pos j; have := W.ħ_pos; have := W.κ_pos; positivity
  have h2 : ((c j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (c j).isLt
  exact mul_le_mul_of_nonneg_left h2 h1

theorem boostEig_nonneg {N : ℕ} (c : Levels J N) : 0 ≤ W.boostEig c :=
  Finset.sum_nonneg fun j _ => by
    have := W.ω_pos j; have := W.ħ_pos; have := W.κ_pos; positivity

/-- **THEOREM** (the family's charge bound). Every state of the cut has boost charge between `0`
and `B_max = (ħN/κ) Σ_j ω_j`: the bound grows linearly with the truncation `N` and with the summed
frequencies of the family. -/
theorem boostCharge_mem (N : ℕ) (σ : DensityMatrix (Levels J N)) :
    0 ≤ boostCharge (W.modular N) σ ∧
      boostCharge (W.modular N) σ ≤ ∑ j, W.ħ * W.ω j / W.κ * (N : ℝ) := by
  rw [W.boostCharge_eq]
  have hp : ∀ c, 0 ≤ (σ.mat c c).re := fun c => by
    have := σ.posSemidef.diag_nonneg (i := c)
    exact (Complex.nonneg_iff.mp this).1
  have h1 : ∑ c, (σ.mat c c).re = 1 := by
    have := congrArg Complex.re σ.trace_eq_one
    simpa [Matrix.trace, Complex.re_sum] using this
  refine ⟨Finset.sum_nonneg fun c _ => mul_nonneg (hp c) (W.boostEig_nonneg c), ?_⟩
  calc ∑ c, (σ.mat c c).re * W.boostEig c
      ≤ ∑ c, (σ.mat c c).re * ∑ j, W.ħ * W.ω j / W.κ * (N : ℝ) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (W.boostEig_le c) (hp c)
    _ = ∑ j, W.ħ * W.ω j / W.κ * (N : ℝ) := by rw [← Finset.sum_mul, h1, one_mul]

open Unification.EntanglementEquilibrium in
/-- **THEOREM** (section AD's finite-rung obstruction for the family, quantitative). If finite
changes of the cut's state carry the ball's modular energy in every rest frame,
`δ⟨B⟩ = coef (T_ab u^a u^b + X)`, then `|T_ab u^a u^b + X| ≤ B_max/coef` in every rest frame, and
`T_ab` is a multiple of `g_ab` (`CutStationarity.finite_charge_forces_vacuum`). -/
theorem finite_charge_vacuum {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : T.IsSymm) (X coef : ℝ) (hcoef : 0 < coef) (σ : (Fin d → ℝ) → DensityMatrix (Levels J N))
    (h : ∀ u, IsRestFrame u →
      boostCharge (W.modular N) (σ u) - boostCharge (W.modular N) (W.cutState N) =
        coef * (u ⬝ᵥ (T *ᵥ u) + X)) :
    (∀ u, IsRestFrame u →
        |u ⬝ᵥ (T *ᵥ u) + X| ≤ (∑ j, W.ħ * W.ω j / W.κ * (N : ℝ)) / coef) ∧
      ∃ c : ℝ, T = c • Unification.Jacobson.minkowskiMatrix d := by
  refine ⟨fun u hu => ?_, CutStationarity.finite_charge_forces_vacuum hd T hT X coef hcoef
    (W.cutState N) (ham W.boostEig) σ h⟩
  have h1 := h u hu
  obtain ⟨a0, a1⟩ := W.boostCharge_mem N (σ u)
  obtain ⟨b0, b1⟩ := W.boostCharge_mem N (W.cutState N)
  have e : |u ⬝ᵥ (T *ᵥ u) + X| * coef = |coef * (u ⬝ᵥ (T *ᵥ u) + X)| := by
    rw [abs_mul, abs_of_pos hcoef, mul_comm]
  rw [le_div_iff₀ hcoef, e, ← h1, abs_le]
  constructor <;> linarith

end WedgeModes
/-! ## §8. Section Z's ball with its matter sector made of wedge modes -/

section Ball

open Unification.RegistrationCore.CutEntropy Unification.RegistrationCore.CutEquilibrium
open Unification.EntanglementSharedStructure (IsPureState)

/-- Section Z's `ExchangeBall` with the matter sector a family of wedge modes truncated at `N`:
every field of `ExchangeBall` except the matter state, its faithfulness and `ModularIsBoost`, which
are now constructed (`WedgeModes.cutState`, `cut_faithful`, `modular`). -/
structure ModeBall (d : ℕ) (V L S J : Type*) [DecidableEq V] [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] (N : ℕ) where
  einstein : Matrix (Fin d) (Fin d) ℝ
  stress : Matrix (Fin d) (Fin d) ℝ
  einstein_symm : einstein.IsSymm
  stress_symm : stress.IsSymm
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  referenceCurvature : ℝ
  X : ℝ
  graph₀ : ExchangeGraph V L
  graph : (Fin d → ℝ) → ExchangeGraph V L
  ball₀ : Finset V
  ball : (Fin d → ℝ) → Finset V
  ψ : L → Matrix S S ℂ
  ψ_pure : ∀ l, IsPureState (ψ l)
  E : ℝ
  E_pos : 0 < E
  uniform : ∀ l, linkEntropy (ψ l) = E
  a : ℝ
  a_pos : 0 < a
  modes : WedgeModes J
  δ : (Fin d → ℝ) → Matrix (Levels J N) (Levels J N) ℂ
  fam : (Fin d → ℝ) → ℝ → DensityMatrix (Levels J N)
  line : ∀ u, ∀ᶠ ε in 𝓝 (0 : ℝ), (fam u ε).mat = (modes.cutState N).mat + (ε : ℂ) • δ u

namespace ModeBall

variable {d : ℕ} {V L S : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] {N : ℕ} (B : ModeBall d V L S J N)

/-- **THEOREM** (the ball, with `ModularIsBoost` discharged). -/
def toExchangeBall : ExchangeBall d V L S (Levels J N) where
  einstein := B.einstein
  stress := B.stress
  einstein_symm := B.einstein_symm
  stress_symm := B.stress_symm
  ħ := B.modes.ħ
  ħ_pos := B.modes.ħ_pos
  ℓ := B.ℓ
  ℓ_pos := B.ℓ_pos
  referenceCurvature := B.referenceCurvature
  X := B.X
  graph₀ := B.graph₀
  graph := B.graph
  ball₀ := B.ball₀
  ball := B.ball
  ψ := B.ψ
  ψ_pure := B.ψ_pure
  E := B.E
  E_pos := B.E_pos
  uniform := B.uniform
  a := B.a
  a_pos := B.a_pos
  ρ := B.modes.cutState N
  faithful := B.modes.cut_faithful N
  modular := B.modes.modular N
  modular_ħ := rfl
  δ := B.δ
  fam := B.fam
  line := B.line

/-- **THEOREM** (the matter sector's entropy change in the modes' own frequency). To first order,
`δS_matter = (2π/κ) Σ_c Re δ_cc Σ_j ω_j c_j`: `2π/κ` times the frequency the perturbation adds. -/
theorem deltaS_matter_modes (u : Fin d → ℝ) :
    B.toExchangeBall.deltaS_matter u =
      2 * Real.pi / B.modes.κ * ∑ c, (B.δ u c c).re * B.modes.freqEnergy c := by
  rw [ExchangeBall.deltaS_matter_eq]
  change 2 * Real.pi / B.modes.ħ * ((B.δ u * ham B.modes.boostEig).trace).re = _
  rw [WedgeModes.re_trace_mul_ham, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [B.modes.boostEig_eq]
  have := B.modes.ħ_pos.ne'; have := B.modes.κ_pos.ne'
  field_simp

/-- **THEOREM** (Einstein's equation from the exchange, the matter sector wedge modes). Section Z's
`einstein_without_registration` with `ModularIsBoost` a theorem. Remaining hypotheses:
`ExactLinkDeficit`, `BallModularEnergy`, `Equilibrium`. -/
theorem einstein_eq (hd : 2 ≤ d) (hD : B.toExchangeBall.ExactLinkDeficit)
    (hK : B.toExchangeBall.BallModularEnergy) (hEq : B.toExchangeBall.Equilibrium) :
    B.einstein + (B.referenceCurvature +
        8 * Real.pi * Unification.Jacobson.newtonG B.modes.ħ B.toExchangeBall.η * B.X) •
          Unification.Jacobson.minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.modes.ħ B.toExchangeBall.η) • B.stress :=
  B.toExchangeBall.einstein_without_registration hd hD hK hEq

/-- **THEOREM** (the same with the deficit to within `τ`). Section Z's `einstein_within_links` with
`ModularIsBoost` a theorem. Remaining hypotheses: `LinkDeficit τ`, `BallModularEnergy`,
`Equilibrium`. -/
theorem einstein_eq_within (hd : 2 ≤ d) {τ : ℝ} (hD : B.toExchangeBall.LinkDeficit τ)
    (hK : B.toExchangeBall.BallModularEnergy) (hEq : B.toExchangeBall.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • Unification.Jacobson.minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.modes.ħ B.toExchangeBall.η) • B.stress ∧
      |Λ - (B.referenceCurvature +
          8 * Real.pi * Unification.Jacobson.newtonG B.modes.ħ B.toExchangeBall.η * B.X)| ≤
        τ / Unification.EntanglementEquilibrium.areaDeficitCoefficient d B.ℓ :=
  B.toExchangeBall.einstein_within_links hd hD hK hEq

end ModeBall

end Ball

end

end Unification.RegistrationCore.RindlerModes

#print axioms Unification.RegistrationCore.RindlerModes.sqrt_succ_ne
#print axioms Unification.RegistrationCore.RindlerModes.continued_iff
#print axioms Unification.RegistrationCore.RindlerModes.continued_weights
#print axioms Unification.RegistrationCore.RindlerModes.continued_reduced
#print axioms Unification.RegistrationCore.RindlerModes.continued_rindler
#print axioms Unification.RegistrationCore.RindlerModes.continued_eq_squeeze
#print axioms Unification.RegistrationCore.RindlerModes.continuedPair_spec
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.base_eq_rindler
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.base_mem
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.boostEig_eq
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.prod_one_sub_base_ne
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.pairWeight_eq
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.div_sum_eq_prob
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.truncWeight_eq
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.truncWeight_pos
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.truncMat_eq_gibbs
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.cutState_eq_gibbs
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.cut_faithful
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.pairWeight_of_continued
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.ptrB_pairVec
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.ham_isHermitian
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.modular
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.modHam_cut
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.boostEig_nonconst
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.two_pi_div_ħ_ne
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.cut_nontrivial
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.kms_temperature_iff
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.unruh_temperature
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.properFlow_eq_oscFlow
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.gibbs_rescale
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.cutState_eq_freq
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.kms_boost_angle_iff
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.freqEnergy_nonconst
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.kms_own_period_iff
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.one_mode_period
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.full_turn_two_half_turns
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.heat_is_boost
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.bits
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.re_trace_mul_ham
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.boostCharge_eq
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.boostEig_le
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.boostEig_nonneg
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.boostCharge_mem
#print axioms Unification.RegistrationCore.RindlerModes.WedgeModes.finite_charge_vacuum
#print axioms Unification.RegistrationCore.RindlerModes.prime_wedge_modes
#print axioms Unification.RegistrationCore.RindlerModes.ModeBall.toExchangeBall
#print axioms Unification.RegistrationCore.RindlerModes.ModeBall.deltaS_matter_modes
#print axioms Unification.RegistrationCore.RindlerModes.ModeBall.einstein_eq
#print axioms Unification.RegistrationCore.RindlerModes.ModeBall.einstein_eq_within
