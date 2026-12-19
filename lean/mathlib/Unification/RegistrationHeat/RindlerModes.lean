import Unification.Unruh
import Unification.RegistrationHeat.FoldThermo
import Unification.RegistrationHeat.CutStationarity
import Unification.RegistrationHeat.LostCapacity
import Unification.RegistrationHeat.KrausConvex

/-!
# The 2π: a pattern that continues through the horizon

Section AJ of `docs/REGISTRATION_HEAT.md`; premise 19 of `docs/ONTOLOGY.md`.

HEADER PLACEHOLDER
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

end WedgeModes

end

end Unification.RegistrationCore.RindlerModes
