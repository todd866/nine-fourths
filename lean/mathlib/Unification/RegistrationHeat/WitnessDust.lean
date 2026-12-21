import Unification.Geometry.ConformalTime
import Unification.RegistrationHeat.MatterHorizon
import Unification.RegistrationHeat.LightRecord

/-!
# A 3+1 geometry whose matter is tied-up patterns, the matter given first

Section M (`MatterSubstrate`, `MatterHorizon`) builds matter from the substrate: a pattern of prime
modes whose tied-up energy (the energy of the modes the record's cut reads) is conserved, at
`2πJ` per tick. Against the metric witness `e^{2x⁰} η` such patterns fit in `d = 3`
(`einstein_of_patterns_three`) and not in `d ≥ 4` (`no_patterns_fit`). Here the matter is fixed first, by counting, and a metric in `d = 4` is checked
against it: the Ricci tensor is computed by the library (`Geometry/ConformalTime.lean`) and the
field equation is a theorem about that metric and that matter.

**§1. Streams and their mixture.** A stream is a family of patterns sharing one covector
`ℓ = ê₀ + s v êᵢ`; its stress is section M's `matterT w ℓ`.
* `isoMix_eq`: six equal streams `±v` along the three axes are `p η + (ρ + p) ê₀ê₀` with `ρ = 6w`
  and `p = ρ v²/3`; `mix_pressure_bounds`: `0 ≤ p ≤ ρ/3` for `w ≥ 0`, `v² ≤ 1`.
* `isoMix_rest`: at rest, dust (`p = 0`). `isoMix_light`: at `v = 1` each stream is null and the
  mixture is traceless. `matterT_eq_streamTensor`: each term is section L's rank-one form
  `streamTensor w (η ℓ)`.

**§2. The matter, counted first.** `dustT`: `N₀` patterns per coordinate cell, at rest, each with
energy `E` (read as a pattern's conserved tied-up energy, section M; `E` is a real parameter here,
linked to section M only through `dustPencils`, `E = act/τ₀`); a cell has frame volume `e^{3f}`, so `T̂ = N₀ E e^{−3f} ê₀ê₀`.
`lightT`: a MODEL of light, not light derived from the substrate: null streams in the six directions,
energy per coordinate cell `R₀ e^{−f}`, so frame density `R₀ e^{−4f}`. The factor `e^{−f}` per null
pattern is an input. Nearest true statement, NOT SHOWN here: a traceless isotropic frame tensor on this
metric is conserved exactly when `ρ ∝ e^{−4f}`; §7 computes conservation for the dust only.
`counts_per_cell`: the counts per cell are the same at every point, by construction. Neither tensor is
defined from the curvature; both use the metric's cell volume `e^{3f}`, so the circularity is avoided
for the curvature, not for the metric.

**§3. The field equation on `x⁰ > ε`.** Profile `f = log a`, `a(t) = A t² + B t`, on `t > ε > 0`
(`A, B ≥ 0`, `A + B > 0`). COMPARISON: textbook dust plus radiation in conformal time.
* `profile_jet`: on the region `f' = a'/a`, `f'' = 2A/a − a'²/a²`, for any smooth `f` equal to
  `log a` there: the curvature at a point of the region does not see the profile elsewhere.
* `einstein_dust_light`: if `α N₀ E = 12A` and `α R₀ = 3B²`, then
  `R̂ − ½ (tr_η R̂) η = α (T̂_dust + T̂_light)` at every `x⁰ > ε`.
* `dust_region_iff`: for dust alone (`a = t²`), the field equation with `Λ` holds on the whole region
  exactly when `Λ = 0` and `α N₀ E = 12`.
* `region_coeffs`, `einstein_perfect_iff`: the coefficients, and the field equation for any
  `p η + (ρ + p) ê₀ê₀`.

**§4. The profile exists.** `exists_profile`: a smooth `f` on all of `ℝ` equal to `log a` on `t > ε`
and constant on `t ≤ ε/2` (glued with `Real.smoothTransition`).

**§5. Null convergence.** `null_convergence_region`: `k·R̂ k > 0` on every null `k` at every point of
the region (the value is `(12A/a³ + 4B²/a⁴)(k⁰)²` by `null_Rhat` and `region_coeffs`). This is
pointwise on the region; the named `NullConvergence` of `WitnessSplit` (every point) is not discharged
for the glued metric, and fails where the profile is constant (`glued_flat`).

**§6. No profile carries this matter everywhere.** `no_global_dust_light`: if the field equation holds
at every point of `ℝ⁴` for dust and light with `N₀ E, R₀ ≥ 0`, there is no matter, `Λ = 0` and `f` is
constant (from `ConformalTime.no_global_nonneg_matter`). So the region cannot be all of `ℝ⁴`.
`glued_flat`: where a profile is constant, `R̂ = 0`, dust with `α N₀ E ≠ 0` fails the field equation and
strict null convergence fails.

**§7. Conservation, computed.** `dust_conserved`: the frame divergence of the counted dust, computed
from the Levi-Civita connection of `e^{2f(x⁰)} η`, vanishes everywhere, for every profile `f`. The
counting (`N₀ E` per cell) is the metric's conservation law; it does not use the field equation.

**§8. The horizon theorems for this instance.**
* `clausius_region`: with `α = 2π/(ħη)`, Clausius `δQ = T_U η δA` holds at every point of the region
  on every null direction, with `δA` read along the exact light rays of the metric
  (`ConformallyFlat.cong`).
* `clausius_not_global`: for every profile and dust with `N₀ E > 0`, Clausius along those light rays
  fails at some point and direction (`conformal_clausius_iff_einstein` with `dust_conserved`, then
  §6).
* `dustPencils`: section M's `MatterPencils` at a point, `N = N₀ e^{−3f}`, energy `act/τ₀` per
  pattern; `T_eq` holds by the definition of the horizon's matter, `n_eq`, `r_eq` by the definition of
  the crossings, `weight_eq` by the choice `c = pencilWeight A ε`.
* `dust_flux_iff`: `flux_is_lost_heat` on every null `k` exactly when `act = ħ ln 2/2π` (at every
  point and for every profile: it does not use the field equation).
* `dust_area_iff`, `sigma_iff`: on the dust region (dust alone) the area law `bits = σ δA` holds on
  every null `k` exactly when `σ α act = 1`; with `act = ħ ln 2/2π` and `α = 2π/(ħη)`, exactly when
  `σ = η/ln 2`.

**What this does for the circularity.** The matter is fixed by counts and the curvature is computed;
the field equation is checked, not imposed. The metric's profile was chosen to pass the check
(COMPARISON: it is the textbook solution), and its scale is set by the matter (`12A = α N₀ E`,
`3B² = α R₀`). This is one consistent matter-first instance in `d = 4`; it derives neither the field
equation nor the balance from registration. Clausius holds on the region (dust and light) because the
field equation does. For dust alone the balance holds exactly when `act = ħ ln 2/2π` and `σ = η/ln 2`;
those two values are chosen, not derived.
-/

namespace Unification.MatterSubstrate.Dust

open Matrix Jacobson Finset
open Unification.Geometry Unification.Geometry.ConformalTime
open Unification.Geometry.ConformalFRW (δ eta η_apply δ_self δ_ne eta_sq eta_of_zero eta_of_ne ev_C)
open Unification.MatterSubstrate (matterT matterT_null)
open scoped ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. Streams of patterns and their mixture -/

/-- The frame tensor `p η + (ρ + p) ê₀ê₀`: energy density `ρ`, isotropic pressure `p`. -/
def perfect (d : ℕ) [NeZero d] (ρ p : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  p • minkowskiMatrix d + (ρ + p) • e00 d

/-- The covector of a stream of patterns moving at speed `v` along the spatial axis `i`, sense
`s = ±1`: `ê₀ + s v êᵢ` (the factor `γ²` is absorbed into the stream's weight). -/
def stream (v : ℝ) (i : Fin 4) (s : ℝ) : Fin 4 → ℝ := Pi.single 0 1 + (s * v) • Pi.single i 1

/-- Six streams of equal weight `w`, at speed `v`, one each way along each spatial axis:
`Σ_{i, ±} w ℓℓ` with `ℓ = ê₀ ± v êᵢ`, each term section M's `matterT`. -/
def isoMix (w v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin 3, (matterT w (stream v i.succ 1) + matterT w (stream v i.succ (-1)))

/-- **THEOREM** (the mixture identity). The six streams have energy density `ρ = 6w`, no momentum
density, no shear stress, and isotropic pressure `p = 2wv² = ρ v²/3`: `isoMix w v = perfect ρ (ρ v²/3)`. -/
theorem isoMix_eq (w v : ℝ) : isoMix w v = perfect 4 (6 * w) (6 * w * v ^ 2 / 3) := by
  ext a b
  simp only [isoMix, perfect, matterT, stream, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e00,
    Matrix.of_apply, η_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [δ, eta] <;> ring

/-- **THEOREM**. For speeds `v² ≤ 1` the mixture's pressure lies between `0` and `ρ/3`. -/
theorem mix_pressure_bounds {w v : ℝ} (hw : 0 ≤ w) (hv : v ^ 2 ≤ 1) :
    0 ≤ 6 * w * v ^ 2 / 3 ∧ 6 * w * v ^ 2 / 3 ≤ 6 * w / 3 := by
  constructor
  · positivity
  · have : w * v ^ 2 ≤ w * 1 := mul_le_mul_of_nonneg_left hv hw
    linarith

/-- **THEOREM** (dust). Streams at rest are pressureless: `isoMix w 0 = matterT (6w) ê₀`. -/
theorem isoMix_rest (w : ℝ) : isoMix w 0 = matterT (6 * w) (Pi.single 0 1) := by
  rw [isoMix_eq]
  ext a b
  simp only [perfect, matterT, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, e00,
    Matrix.of_apply, smul_eq_mul, Pi.single_apply, δ]
  split_ifs <;> simp_all

/-- **THEOREM** (the radiation limit). At `v = 1` each stream's covector is null and the mixture is
traceless: `tr_η (isoMix w 1) = 0`, `p = ρ/3`. -/
theorem isoMix_light (w : ℝ) :
    (∀ (i : Fin 3) (s : ℝ), s ^ 2 = 1 → minkowskiForm (stream 1 i.succ s) (stream 1 i.succ s) = 0) ∧
      minkowskiTrace (isoMix w 1) = 0 := by
  constructor
  · intro i s hs
    fin_cases i <;>
    · simp only [minkowskiForm, stream, minkowskiMatrix, mulVec_diagonal, dotProduct,
        Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp
      nlinarith [hs]
  · rw [isoMix_eq, perfect, minkowskiTrace_comb]; push_cast; ring

/-- **THEOREM** (joining section L). Each stream term `w ℓℓ` is section L's rank-one stream form
`streamTensor w (η ℓ)`; at `v = 1`, `η ℓ` is null, so the radiation limit is a sum of L's null
streams. -/
theorem matterT_eq_streamTensor {d : ℕ} (w : ℝ) (ℓ : Fin d → ℝ) :
    matterT w ℓ = Unification.RegistrationCore.LightRecord.streamTensor w (minkowskiMatrix d *ᵥ ℓ) := by
  rw [Unification.RegistrationCore.LightRecord.streamTensor, Unification.RegistrationCore.LightRecord.lower, Matrix.mulVec_mulVec, minkowskiMatrix_mul_self,
    Matrix.one_mulVec, matterT]

theorem perfect_add {d : ℕ} [NeZero d] (ρ p ρ' p' : ℝ) :
    perfect d ρ p + perfect d ρ' p' = perfect d (ρ + ρ') (p + p') := by
  simp only [perfect, add_smul]; abel

theorem matterT_rest {d : ℕ} [NeZero d] (ρ : ℝ) : matterT ρ (Pi.single 0 1) = perfect d ρ 0 := by
  ext a b
  simp only [perfect, matterT, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, e00,
    Matrix.of_apply, smul_eq_mul, Pi.single_apply, δ, zero_smul, add_zero]
  split_ifs <;> simp_all

/-! ## §2. The matter, counted first -/

/-- **Dust** on `e^{2f(x⁰)} η`: `N₀` patterns per unit coordinate volume, at rest in the chart, each with
energy `E` (read as its conserved tied-up energy, `MatterSubstrate.tied_conserved`; not linked in Lean here). A coordinate cell has frame volume
`e^{3f}`, so the frame energy density is `N₀ E e^{−3f}`: `T̂ = N₀ E e^{−3f} ê₀ê₀`. -/
def dustT (f : Profile) (N₀ E : ℝ) (x : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  matterT (N₀ * E * Real.exp (-3 * f.1 (x 0))) (Pi.single 0 1)

/-- **Light** on `e^{2f(x⁰)} η`: null patterns in the six directions `±êᵢ`, a fixed number per unit
coordinate volume; `R₀ e^{−f}` is the energy per coordinate volume they deliver where matter at rest
absorbs them (the factor `e^{−f}` per pattern is an input of this model, not derived). Frame
density `R₀ e^{−4f}`, as six null streams (`isoMix _ 1`). -/
def lightT (f : Profile) (R₀ : ℝ) (x : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  isoMix (R₀ * Real.exp (-4 * f.1 (x 0)) / 6) 1

/-- **THEOREM** (the counts per cell, by construction). The patterns per coordinate cell times the energy
each carries is the same at every point: `ρ_dust e^{3f} = N₀ E` and `ρ_light e^{4f} = R₀`. This unfolds
the definitions; the conservation law computed from the metric is `dust_conserved`. -/
theorem counts_per_cell (f : Profile) (N₀ E R₀ : ℝ) (x : Vec 4) :
    dustT f N₀ E x 0 0 * Real.exp (3 * f.1 (x 0)) = N₀ * E ∧
      lightT f R₀ x 0 0 * Real.exp (4 * f.1 (x 0)) = R₀ := by
  constructor
  · simp only [dustT, matterT, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.single_eq_same]
    rw [mul_one, mul_one, mul_assoc, ← Real.exp_add]; ring_nf; simp
  · rw [lightT, isoMix_eq]
    simp only [perfect, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00, Matrix.of_apply,
      η_apply, δ_self, eta_of_zero]
    have : Real.exp (-4 * f.1 (x 0)) * Real.exp (4 * f.1 (x 0)) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    linear_combination R₀ * this

theorem dust_eq (f : Profile) (N₀ E : ℝ) (x : Vec 4) :
    dustT f N₀ E x = perfect 4 (N₀ * E * Real.exp (-3 * f.1 (x 0))) 0 := matterT_rest _

theorem light_eq (f : Profile) (R₀ : ℝ) (x : Vec 4) :
    lightT f R₀ x = perfect 4 (R₀ * Real.exp (-4 * f.1 (x 0)))
      (R₀ * Real.exp (-4 * f.1 (x 0)) / 3) := by
  rw [lightT, isoMix_eq]; congr 1 <;> ring

/-! ## §3. The field equation on the region `x⁰ > ε` -/

theorem comb_eq_iff {c₁ c₂ c₁' c₂' : ℝ} :
    c₁ • minkowskiMatrix 4 + c₂ • e00 4 = c₁' • minkowskiMatrix 4 + c₂' • e00 4 ↔
      c₁ = c₁' ∧ c₂ = c₂' := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    have h0 := congrFun (congrFun h 0) 0
    simp [e00, η_apply, δ, eta] at h1 h0
    exact ⟨h1, by linarith⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **THEOREM** (the field equation for a perfect frame tensor). On `e^{2f(x⁰)} η` in `d = 4`,
`R̂ − ½ tr R̂ η + Λη = α (p η + (ρ + p) ê₀ê₀)` at `x` exactly when
`−2 e^{−2f}(f'' + ½ f'²) + Λ = α p` and `2 e^{−2f}(f'² − f'') = α (ρ + p)`. -/
theorem einstein_perfect_iff (f : Profile) (Λ α ρ p : ℝ) (x : Vec 4) :
    einsteinL f Λ x = α • perfect 4 ρ p ↔
      -2 * Real.exp (-2 * f.1 (x 0)) * (f.d1.d1.1 (x 0) + 1 / 2 * f.d1.1 (x 0) ^ 2) + Λ = α * p ∧
        2 * Real.exp (-2 * f.1 (x 0)) * (f.d1.1 (x 0) ^ 2 - f.d1.d1.1 (x 0)) = α * (ρ + p) := by
  rw [einsteinL, einstein_eq, perfect, smul_add, smul_smul, smul_smul, comb_eq_iff]
  norm_num

/-- `a(t) = A t² + B t`, the scale `e^{f}` of dust (`A`) and light (`B`) together. -/
def scale (A B t : ℝ) : ℝ := A * t ^ 2 + B * t

theorem scale_pos {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (ht : 0 < t) :
    0 < scale A B t := by
  unfold scale
  have : 0 < A * t + B := by
    rcases hA.lt_or_eq with h | h
    · have := mul_pos h ht; linarith
    · subst h; simpa using hAB
  nlinarith

/-- **THEOREM** (the jet on the region). If `f = log (A t² + B t)` on `t > ε > 0`, then there
`f' = a'/a` and `f'' = 2A/a − a'²/a²` with `a = A t² + B t`, `a' = 2At + B`: the derivatives of
the smooth profile at a point of the region depend only on its values on the region. -/
theorem profile_jet {f : Profile} {A B ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hf : ∀ t, ε < t → f.1 t = Real.log (scale A B t)) {t : ℝ} (ht : ε < t) :
    deriv f.1 t = (2 * A * t + B) / scale A B t ∧
      deriv (deriv f.1) t = 2 * A / scale A B t - (2 * A * t + B) ^ 2 / scale A B t ^ 2 := by
  have hpos : ∀ s, ε < s → 0 < scale A B s := fun s hs => scale_pos hA hB hAB (by linarith)
  have hsd : ∀ s, HasDerivAt (scale A B) (2 * A * s + B) s := fun s => by
    have := ((hasDerivAt_pow 2 s).const_mul A).add ((hasDerivAt_id s).const_mul B)
    convert this using 1
    · funext u; simp [scale]
    · simp; ring
  have hgd : ∀ s, ε < s → HasDerivAt (fun u => Real.log (scale A B u))
      ((2 * A * s + B) / scale A B s) s := fun s hs =>
    (hsd s).log (hpos s hs).ne'
  have hnhds : ∀ s, ε < s → Set.Ioi ε ∈ 𝓝 s := fun s hs => isOpen_Ioi.mem_nhds hs
  have hfe : ∀ s, ε < s → f.1 =ᶠ[𝓝 s] fun u => Real.log (scale A B u) := fun s hs =>
    Filter.mem_of_superset (hnhds s hs) fun u hu => hf u hu
  have hd1 : ∀ s, ε < s → deriv f.1 s = (2 * A * s + B) / scale A B s := fun s hs => by
    rw [(hfe s hs).deriv_eq]; exact (hgd s hs).deriv
  refine ⟨hd1 t ht, ?_⟩
  have hde : deriv f.1 =ᶠ[𝓝 t] fun u => (2 * A * u + B) / scale A B u :=
    Filter.mem_of_superset (hnhds t ht) fun u hu => hd1 u hu
  rw [hde.deriv_eq]
  have hnum : HasDerivAt (fun u => 2 * A * u + B) (2 * A) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * A)).add_const B
  have hq : HasDerivAt (fun u => (2 * A * u + B) / scale A B u)
      ((2 * A * scale A B t - (2 * A * t + B) * (2 * A * t + B)) / scale A B t ^ 2) t :=
    hnum.div (hsd t) (hpos t ht).ne'
  rw [hq.deriv]
  have hne := (hpos t ht).ne'
  field_simp

theorem exp_neg_nat_mul_log {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.exp (-(n : ℝ) * Real.log a) = (a ^ n)⁻¹ := by
  rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ha n)]

/-- **THEOREM** (the field equation, matter first). Let the profile be `f = log (A t² + B t)` on
`t > ε > 0`, `A, B ≥ 0`, `A + B > 0`, and let the matter be dust with `α N₀ E = 12 A` and light with
`α R₀ = 3 B²`, counted as in §2. Then at every point with `x⁰ > ε` the Ricci tensor computed from
`e^{2f(x⁰)} η` satisfies `R̂ − ½ (tr_η R̂) η = α (T̂_dust + T̂_light)`. -/
theorem einstein_dust_light {f : Profile} {A B ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hf : ∀ t, ε < t → f.1 t = Real.log (scale A B t))
    {α N₀ E R₀ : ℝ} (hN : α * (N₀ * E) = 12 * A) (hR : α * R₀ = 3 * B ^ 2)
    {x : Vec 4} (hx : ε < x 0) :
    einsteinL f 0 x = α • (dustT f N₀ E x + lightT f R₀ x) := by
  obtain ⟨h1, h2⟩ := profile_jet hε hA hB hAB hf hx
  have ha := scale_pos hA hB hAB (lt_trans hε hx)
  rw [dust_eq, light_eq, perfect_add, einstein_perfect_iff]
  rw [show f.d1.1 = deriv f.1 from rfl, show f.d1.d1.1 = deriv (deriv f.1) from rfl, h1, h2,
    hf _ hx]
  have e2 := exp_neg_nat_mul_log ha 2
  have e3 := exp_neg_nat_mul_log ha 3
  have e4 := exp_neg_nat_mul_log ha 4
  push_cast at e2 e3 e4
  rw [e2, e3, e4]
  set a := scale A B (x 0)
  have hadef : a = A * x 0 ^ 2 + B * x 0 := rfl
  have hne := ha.ne'
  clear_value a
  subst hadef
  constructor
  · linear_combination (norm := skip) (-(1 / 3 : ℝ) * ((A * x 0 ^ 2 + B * x 0) ^ 4)⁻¹) * hR
    field_simp
    ring
  · linear_combination (norm := skip) (-((A * x 0 ^ 2 + B * x 0) ^ 3)⁻¹) * hN +
      (-(4 / 3 : ℝ) * ((A * x 0 ^ 2 + B * x 0) ^ 4)⁻¹) * hR
    field_simp
    ring

/-- **THEOREM** (the coefficients on the region). Under the hypotheses of `einstein_dust_light`, at
`x⁰ > ε`: `−2 e^{−2f}(f'' + ½ f'²) = B²/a⁴`, `2 e^{−2f}(f'² − f'') = 12A/a³ + 4B²/a⁴`,
`e^{−3f} = 1/a³` and `e^{−4f} = 1/a⁴`, with `a = A (x⁰)² + B x⁰`. -/
theorem region_coeffs {f : Profile} {A B ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hf : ∀ t, ε < t → f.1 t = Real.log (scale A B t)) {x : Vec 4}
    (hx : ε < x 0) :
    -2 * Real.exp (-2 * f.1 (x 0)) * (f.d1.d1.1 (x 0) + 1 / 2 * f.d1.1 (x 0) ^ 2) =
        B ^ 2 * (scale A B (x 0) ^ 4)⁻¹ ∧
      2 * Real.exp (-2 * f.1 (x 0)) * (f.d1.1 (x 0) ^ 2 - f.d1.d1.1 (x 0)) =
        12 * A * (scale A B (x 0) ^ 3)⁻¹ + 4 * B ^ 2 * (scale A B (x 0) ^ 4)⁻¹ ∧
      Real.exp (-3 * f.1 (x 0)) = (scale A B (x 0) ^ 3)⁻¹ ∧
      Real.exp (-4 * f.1 (x 0)) = (scale A B (x 0) ^ 4)⁻¹ := by
  obtain ⟨h1, h2⟩ := profile_jet hε hA hB hAB hf hx
  have ha := scale_pos hA hB hAB (lt_trans hε hx)
  rw [show f.d1.1 = deriv f.1 from rfl, show f.d1.d1.1 = deriv (deriv f.1) from rfl, h1, h2,
    hf _ hx]
  have e2 := exp_neg_nat_mul_log ha 2
  have e3 := exp_neg_nat_mul_log ha 3
  have e4 := exp_neg_nat_mul_log ha 4
  push_cast at e2 e3 e4
  rw [e2, e3, e4]
  set a := scale A B (x 0)
  have hadef : a = A * x 0 ^ 2 + B * x 0 := rfl
  have hne := ha.ne'
  clear_value a
  subst hadef
  refine ⟨?_, ?_, rfl, rfl⟩
  · field_simp; ring
  · field_simp; ring

theorem lightT_zero (f : Profile) (x : Vec 4) : lightT f 0 x = 0 := by
  rw [light_eq]; ext a b; simp [perfect]

/-- **THEOREM** (dust alone, both ways). Let `f = log t² = 2 log t` on `t > ε > 0` (`a ∝ t²`). Conserved
dust at rest, counted as in §2, satisfies `R̂ − ½ (tr_η R̂) η + Λ η = α T̂_dust` at every point with
`x⁰ > ε` exactly when `Λ = 0` and `α N₀ E = 12`. -/
theorem dust_region_iff {f : Profile} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ t, ε < t → f.1 t = Real.log (scale 1 0 t)) (Λ α N₀ E : ℝ) :
    (∀ x : Vec 4, ε < x 0 → einsteinL f Λ x = α • dustT f N₀ E x) ↔ Λ = 0 ∧ α * (N₀ * E) = 12 := by
  constructor
  · intro h
    set x : Vec 4 := fun _ => ε + 1
    have hx : ε < x 0 := by simp [x]
    have e := h x hx
    rw [dust_eq, einstein_perfect_iff] at e
    obtain ⟨c1, c2, c3, -⟩ := region_coeffs hε zero_le_one le_rfl (by norm_num) hf hx
    rw [c1] at e
    rw [c2, c3] at e
    have ha := scale_pos (A := 1) (B := 0) zero_le_one le_rfl (by norm_num) (lt_trans hε hx)
    have hΛ : Λ = 0 := by simpa using e.1
    refine ⟨hΛ, ?_⟩
    have e2 := e.2
    simp only [add_zero, mul_one] at e2
    have hne : (scale 1 0 (x 0) ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_pos ha 3).ne'
    have : (α * (N₀ * E) - 12) * (scale 1 0 (x 0) ^ 3)⁻¹ = 0 := by linear_combination -e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  · rintro ⟨rfl, hN⟩ x hx
    have := einstein_dust_light (A := 1) (B := 0) (α := α) (N₀ := N₀) (E := E) (R₀ := 0) hε zero_le_one le_rfl (by norm_num) hf (by rw [mul_one]; exact hN) (by simp) hx
    rwa [lightT_zero, add_zero] at this

/-! ## §4. The profile exists: a smooth `f` on all of `ℝ` that is `log (A t² + B t)` on `t > ε` -/

/-- **THEOREM** (a smooth profile with the region). For `ε > 0`, `A, B ≥ 0`, `A + B > 0` there is a
smooth `f` on all of `ℝ` with `f = log (A t² + B t)` on `t > ε` and `f` constant on `t ≤ ε/2`. -/
theorem exists_profile {A B ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) :
    ∃ f : Profile, (∀ t, ε < t → f.1 t = Real.log (scale A B t)) ∧
      ∀ t, t ≤ ε / 2 → f.1 t = Real.log (scale A B (ε / 2)) := by
  set c := scale A B (ε / 2)
  have hc : 0 < c := scale_pos hA hB hAB (by positivity)
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (2 / ε * t - 1)
  set h : ℝ → ℝ := fun t => σ t * scale A B t + (1 - σ t) * c
  have hσ : ContDiff ℝ ∞ σ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hsc : ContDiff ℝ ∞ (scale A B) := by
    unfold scale; fun_prop
  have hh : ContDiff ℝ ∞ h := (hσ.mul hsc).add ((contDiff_const.sub hσ).mul contDiff_const)
  have hge : ∀ t, c ≤ h t := fun t => by
    have h0 := Real.smoothTransition.nonneg (2 / ε * t - 1)
    have h1 := Real.smoothTransition.le_one (2 / ε * t - 1)
    rcases le_or_gt t (ε / 2) with ht | ht
    · have : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        have : 2 / ε * t ≤ 2 / ε * (ε / 2) := mul_le_mul_of_nonneg_left ht (by positivity)
        rw [show 2 / ε * (ε / 2) = 1 by field_simp] at this; linarith)
      simp [h, this]
    · have hmono : c ≤ scale A B t := by
        simp only [c, scale]
        have h2 : 0 ≤ ε / 2 := by positivity
        have h3 : (ε / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h2 ht.le 2
        nlinarith [mul_nonneg hA (sub_nonneg.2 h3), mul_nonneg hB (sub_nonneg.2 ht.le)]
      simp only [h]
      nlinarith
  have hpos : ∀ t, h t ≠ 0 := fun t => (lt_of_lt_of_le hc (hge t)).ne'
  refine ⟨⟨fun t => Real.log (h t), hh.log hpos⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have : σ t = 1 := Real.smoothTransition.one_of_one_le (by
      have : 2 / ε * ε < 2 / ε * t := mul_lt_mul_of_pos_left ht (by positivity)
      rw [show 2 / ε * ε = 2 by field_simp] at this; linarith)
    simp [h, this]
  · have : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : 2 / ε * t ≤ 2 / ε * (ε / 2) := mul_le_mul_of_nonneg_left ht (by positivity)
      rw [show 2 / ε * (ε / 2) = 1 by field_simp] at this; linarith)
    simp [h, this]

/-! ## §5. Null convergence on the region -/

/-- **THEOREM** (null convergence for dust and light, pointwise on the region). On the region `x⁰ > ε`
of `einstein_dust_light`, every null `k` has `k·R̂ k > 0` (its value is `(12A/a³ + 4B²/a⁴)(k⁰)²`). -/
theorem null_convergence_region {f : Profile} {A B ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hf : ∀ t, ε < t → f.1 t = Real.log (scale A B t)) {x : Vec 4}
    (hx : ε < x 0) {k : Vec 4} (hk : IsNull k) : 0 < k ⬝ᵥ (Rhat f x *ᵥ k) := by
  rw [null_Rhat f x hk]
  obtain ⟨-, c2, -, -⟩ := region_coeffs hε hA hB hAB hf hx
  have ha := scale_pos hA hB hAB (lt_trans hε hx)
  have hk0 := Unification.Geometry.ConformalCongruence.null_time_ne_zero hk
  have hP : 0 < 12 * A * (scale A B (x 0) ^ 3)⁻¹ + 4 * B ^ 2 * (scale A B (x 0) ^ 4)⁻¹ := by
    rcases hA.lt_or_eq with h | h
    · have : 0 < 12 * A * (scale A B (x 0) ^ 3)⁻¹ := by positivity
      have : 0 ≤ 4 * B ^ 2 * (scale A B (x 0) ^ 4)⁻¹ := by positivity
      linarith
    · subst h
      have hB' : 0 < B := by simpa using hAB
      have : 0 < 4 * B ^ 2 * (scale 0 B (x 0) ^ 4)⁻¹ := by positivity
      simpa using this
  have : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
  rw [this]
  have hsq : 0 < k 0 ^ 2 := by positivity
  calc (0 : ℝ) < (12 * A * (scale A B (x 0) ^ 3)⁻¹ + 4 * B ^ 2 * (scale A B (x 0) ^ 4)⁻¹) *
        k 0 ^ 2 := mul_pos hP hsq
    _ = _ := by rw [← c2]

/-! ## §6. No profile carries this matter on all of `ℝ⁴` -/

/-- **THEOREM** (the singularity, for this matter). For every smooth profile `f` on all of `ℝ`, every
`Λ`, `α > 0`, and dust and light with `N₀ E ≥ 0`, `R₀ ≥ 0`: if the field equation
`R̂ − ½ (tr_η R̂) η + Λ η = α (T̂_dust + T̂_light)` holds at every point of `ℝ⁴`, then there is no
matter (`N₀ E = 0`, `R₀ = 0`), `Λ = 0` and `f` is constant. -/
theorem no_global_dust_light (f : Profile) (Λ α N₀ E R₀ : ℝ) (hα : 0 < α) (hN : 0 ≤ N₀ * E)
    (hR : 0 ≤ R₀) (h : ∀ x, einsteinL f Λ x = α • (dustT f N₀ E x + lightT f R₀ x)) :
    N₀ * E = 0 ∧ R₀ = 0 ∧ Λ = 0 ∧ ∀ t, deriv f.1 t = 0 := by
  have hT : ∀ x, dustT f N₀ E x + lightT f R₀ x =
      perfect 4 (N₀ * E * Real.exp (-3 * f.1 (x 0)) + R₀ * Real.exp (-4 * f.1 (x 0)))
        (0 + R₀ * Real.exp (-4 * f.1 (x 0)) / 3) := fun x => by
    rw [dust_eq, light_eq, perfect_add]
  have e00' : ∀ ρ p, perfect 4 ρ p 0 0 = ρ := fun ρ p => by
    simp [perfect, e00, η_apply, δ, eta]
  have e11' : ∀ ρ p, perfect 4 ρ p 1 1 = p := fun ρ p => by
    simp [perfect, e00, η_apply, δ, eta]
  obtain ⟨hΛ, hF, hzero⟩ := no_global_nonneg_matter (d := 4) le_rfl f Λ α hα _ h
    (fun x => by rw [hT, e00']; positivity)
    (fun x => by
      have := e11' (N₀ * E * Real.exp (-3 * f.1 (x 0)) + R₀ * Real.exp (-4 * f.1 (x 0)))
        (0 + R₀ * Real.exp (-4 * f.1 (x 0)) / 3)
      rw [hT]; erw [this]; positivity)
  have h0 := congrFun (congrFun (hzero 0) 0) 0
  rw [hT, e00'] at h0
  have a1 : 0 ≤ N₀ * E * Real.exp (-3 * f.1 ((0 : Vec 4) 0)) := by positivity
  have a2 : 0 ≤ R₀ * Real.exp (-4 * f.1 ((0 : Vec 4) 0)) := by positivity
  have b1 : N₀ * E * Real.exp (-3 * f.1 ((0 : Vec 4) 0)) = 0 := by
    simp only [Matrix.zero_apply] at h0; linarith
  have b2 : R₀ * Real.exp (-4 * f.1 ((0 : Vec 4) 0)) = 0 := by
    simp only [Matrix.zero_apply] at h0; linarith
  refine ⟨(mul_eq_zero.1 b1).resolve_right (Real.exp_pos _).ne',
    (mul_eq_zero.1 b2).resolve_right (Real.exp_pos _).ne', hΛ, hF⟩

/-- **THEOREM** (where the glued profile is constant). If `f` is constant on `t ≤ t₁`, then at every
point with `x⁰ < t₁` the curvature vanishes, `R̂(x) = 0`; there dust with `α N₀ E ≠ 0` does not satisfy
the field equation with `Λ = 0`, and `k·R̂ k = 0` on every `k`, so strict null convergence fails. -/
theorem glued_flat {f : Profile} {t₁ c : ℝ} (hf : ∀ t, t ≤ t₁ → f.1 t = c) {x : Vec 4}
    (hx : x 0 < t₁) :
    Rhat f x = 0 ∧ ∀ {α N₀ E : ℝ}, α * (N₀ * E) ≠ 0 → einsteinL f 0 x ≠ α • dustT f N₀ E x := by
  have hnhds : ∀ s, s < t₁ → Set.Iio t₁ ∈ 𝓝 s := fun s hs => isOpen_Iio.mem_nhds hs
  have hfe : ∀ s, s < t₁ → f.1 =ᶠ[𝓝 s] fun _ => c := fun s hs =>
    Filter.mem_of_superset (hnhds s hs) fun u hu => hf u (le_of_lt hu)
  have hd1 : ∀ s, s < t₁ → deriv f.1 s = 0 := fun s hs => by
    rw [(hfe s hs).deriv_eq]; simp
  have hd2 : deriv (deriv f.1) (x 0) = 0 := by
    have : deriv f.1 =ᶠ[𝓝 (x 0)] fun _ => 0 :=
      Filter.mem_of_superset (hnhds _ hx) fun u hu => hd1 u hu
    rw [this.deriv_eq]; simp
  have hR : Rhat f x = 0 := by
    rw [Rhat_eq, show f.d1.1 = deriv f.1 from rfl, show f.d1.d1.1 = deriv (deriv f.1) from rfl,
      hd1 _ hx, hd2]
    simp
  refine ⟨hR, fun {α N₀ E} hne h => ?_⟩
  have hz : einsteinL f 0 x = 0 := by
    rw [einsteinL, hR]; simp [minkowskiTrace]
  rw [hz, dust_eq] at h
  have e := congrFun (congrFun h 0) 0
  have h00 : ∀ ρ : ℝ, perfect 4 ρ 0 0 0 = ρ := fun ρ => by simp [perfect, e00, δ]
  rw [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, h00] at e
  have : α * (N₀ * E) * Real.exp (-3 * f.1 (x 0)) = 0 := by linear_combination -e
  exact hne ((mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne')

/-! ## §7. The dust is conserved: `∇ᵃ T_{ab} = 0` computed from the metric -/

open Unification.Geometry.ConformalFRW (smoothScalars smoothTensors)

theorem dustT_mem (f : Profile) (N₀ E : ℝ) : (fun x => dustT f N₀ E x) ∈ smoothTensors 4 :=
  fun a b => by
    change ContDiff ℝ ∞ (fun x : Vec 4 => dustT f N₀ E x a b)
    have : (fun x : Vec 4 => dustT f N₀ E x a b) =
        fun x => N₀ * E * (δ a 0 * δ b 0) * Real.exp (-3 * f.1 (x 0)) := by
      funext x
      simp only [dustT, matterT, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.single_apply, δ]
      ring
    rw [this]
    exact contDiff_const.mul (ConformallyFlat.eφ (lift (d := 4) f) (-3)).2

theorem toT_dust (f : Profile) (N₀ E : ℝ) (a b : Fin 4) :
    FrameRegion.toT ⟨_, dustT_mem f N₀ E⟩ a b =
      C (N₀ * E * (δ a 0 * δ b 0)) * ConformallyFlat.eφ (lift f) (-3) := by
  apply Subtype.ext; funext x
  change dustT f N₀ E x a b = N₀ * E * (δ a 0 * δ b 0) * Real.exp (-3 * f.1 (x 0))
  simp only [dustT, matterT, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.single_apply, δ]
  ring

theorem atPoint_E (f : Profile) (x : Vec 4) :
    atPoint x (frame (d := 4) f).E = Real.exp (-f.1 (x 0)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext a b
  simp only [atPoint, frame_E, map_mul, ConformallyFlat.ev_eφ, ev_C, ev_lift, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, δ]
  ring_nf

theorem atPoint_co (f : Profile) (x : Vec 4) :
    atPoint x (frame (d := 4) f).co = Real.exp (f.1 (x 0)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hg : atPoint x (metric (d := 4) f).g = Real.exp (2 * f.1 (x 0)) • minkowskiMatrix 4 := by
    ext a b
    change ev x (ConformallyFlat.eφ (lift f) 2 * C (minkowskiMatrix 4 a b)) = _
    rw [map_mul, ConformallyFlat.ev_eφ, ev_C, Matrix.smul_apply, smul_eq_mul, ev_lift]
  rw [FrameRegion.FrameField.co, FrameRegion.atPoint_mul, FrameRegion.atPoint_mul,
    FrameRegion.atPoint_etaT, FrameRegion.atPoint_transpose, atPoint_E, hg, Matrix.transpose_smul,
    Matrix.transpose_one]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, minkowskiMatrix_mul_self, smul_smul,
    ← Real.exp_add]
  ring_nf

/-- **THEOREM** (the coordinate tensor of a frame tensor). For the frame `ê_a = e^{−f} ∂_a`,
`Θᵀ Â Θ = e^{2f} Â` entrywise. -/
theorem lift_eq (f : Profile) (A : Tensor 4) (a b : Fin 4) :
    (frame f).lift A a b = ConformallyFlat.eφ (lift f) 2 * A a b := by
  apply Subtype.ext; funext x
  change atPoint x ((frame (d := 4) f).lift A) a b = ev x (ConformallyFlat.eφ (lift f) 2 * A a b)
  rw [FrameRegion.FrameField.lift, FrameRegion.atPoint_mul, FrameRegion.atPoint_mul,
    FrameRegion.atPoint_transpose, atPoint_co, map_mul, ConformallyFlat.ev_eφ, ev_lift]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, atPoint]
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- **THEOREM** (conservation, computed). The frame divergence of the dust, `divF T̂_dust`, the
frame components of the Levi-Civita divergence `∇ᵃ T_{ab}` of `e^{2f(x⁰)} η`, vanishes at every
point of `ℝ⁴`, for every smooth profile `f`: the counted dust (`N₀ E e^{−3f}`, at rest) is conserved
by the metric's own connection, whatever `f` is. -/
theorem dust_conserved (f : Profile) (N₀ E : ℝ) :
    FrameRegion.divF (frame f) ⟨_, dustT_mem f N₀ E⟩ = 0 := by
  funext x b
  change ev x (∑ c, (frame (d := 4) f).E c b * divTensor (metric f)
    ((frame f).lift (FrameRegion.toT ⟨_, dustT_mem f N₀ E⟩)) c) = 0
  have hL : (frame (d := 4) f).lift (FrameRegion.toT ⟨_, dustT_mem f N₀ E⟩) =
      fun a b => C (N₀ * E * (δ a 0 * δ b 0)) * ConformallyFlat.eφ (lift f) (-1) := by
    funext a b
    rw [lift_eq, toT_dust]
    apply Subtype.ext; funext y
    change ev y (ConformallyFlat.eφ (lift f) 2 * (C _ * ConformallyFlat.eφ (lift f) (-3))) =
      ev y (C _ * ConformallyFlat.eφ (lift f) (-1))
    simp only [map_mul, ConformallyFlat.ev_eφ, ev_C, ev_lift]
    have : Real.exp (2 * f.1 (y 0)) * Real.exp (-3 * f.1 (y 0)) = Real.exp (-1 * f.1 (y 0)) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination (N₀ * E * (δ a 0 * δ b 0)) * this
  have hinv : ∀ i a, (metric (d := 4) f).inv i a =
      ConformallyFlat.eφ (lift f) (-2) * C (minkowskiMatrix 4 i a) := fun _ _ => rfl
  have hdiv : ∀ c, ev x (divTensor (metric (d := 4) f)
      (fun a b => C (N₀ * E * (δ a 0 * δ b 0)) * ConformallyFlat.eφ (lift f) (-1)) c) = 0 := by
    intro c
    simp only [divTensor, hinv, gamma_eq, D_mul, D_const, ConformallyFlat.D_eφ, D_lift, map_sum,
      map_mul, map_sub, map_add, ev_C, ConformallyFlat.ev_eφ, ev_lift, zero_mul, zero_add]
    simp only [Fin.sum_univ_four]
    fin_cases c <;> simp [δ, η_apply, eta, ConformalFRW.γr] <;> ring
  rw [hL]
  simp only [map_sum, map_mul, hdiv, mul_zero, Finset.sum_const_zero]

/-! ## §8. The horizon theorems for this instance -/

theorem Rhat_symm (f : Profile) (x : Vec 4) : (Rhat f x).IsSymm := by
  rw [Rhat_eq]
  refine Matrix.IsSymm.add ((minkowskiMatrix_isSymm 4).smul _) (Matrix.IsSymm.smul ?_ _)
  ext a b; simp [e00, mul_comm]

/-- **THEOREM**. On null `k` the trace and `Λ` terms drop out: `k·(R̂ − ½ tr R̂ η + Λη) k = k·R̂ k`. -/
theorem null_einsteinL (f : Profile) (Λ : ℝ) (x : Vec 4) {k : Vec 4} (hk : IsNull k) :
    k ⬝ᵥ (einsteinL f Λ x *ᵥ k) = k ⬝ᵥ (Rhat f x *ᵥ k) := by
  simp only [einsteinL, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have := hk.1; unfold minkowskiForm at this
  rw [this]; ring

/-- **THEOREM** (Clausius along the metric's own light rays, on the region). With the coupling
`α = 2π/(ħη)` and the matter of `einstein_dust_light` (`α N₀ E = 12A`, `α R₀ = 3B²`), at every point
`x⁰ > ε` and every null frame direction `k`, the flux of the counted matter equals `T_U η δA`, with
`δA = −c dθ/dλ` read along the exact null congruence `ConformallyFlat.cong` of `e^{2f(x⁰)} η`. -/
theorem clausius_region {f : Profile} {A B ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hf : ∀ t, ε < t → f.1 t = Real.log (scale A B t))
    {η ħ κ c N₀ E R₀ : ℝ} (hη : 0 < η) (hħ : 0 < ħ)
    (hN : couplingConstant ħ η * (N₀ * E) = 12 * A) (hR : couplingConstant ħ η * R₀ = 3 * B ^ 2)
    {x : Vec 4} (hx : ε < x 0) {k : Vec 4} (hk : IsNull k) :
    (κ * c) * (k ⬝ᵥ ((dustT f N₀ E x + lightT f R₀ x) *ᵥ k)) =
      ħ * κ / (2 * Real.pi) * η *
        Unification.Geometry.congruenceDeltaA (ConformallyFlat.congruences (lift f) x) c k := by
  rw [ConformallyFlat.deltaA_from_congruence _ x c k hk]
  have e := einstein_dust_light hε hA hB hAB hf hN hR hx
  have hq := null_einsteinL f 0 x hk
  rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
  change _ = ħ * κ / (2 * Real.pi) * η * (c * (k ⬝ᵥ (Rhat f x *ᵥ k)))
  rw [← hq, couplingConstant]
  field_simp

/-- **THEOREM** (Clausius cannot hold everywhere, for any profile). For every smooth profile `f` on
all of `ℝ` and dust with `N₀ E > 0`: Clausius along the exact light rays of `e^{2f(x⁰)} η`, at every
point and every null direction, fails. By `ConformallyFlat.conformal_clausius_iff_einstein` it would
give the field equation with some `Λ` at every point for this conserved matter (`dust_conserved`),
which `no_global_dust_light` forbids. -/
theorem clausius_not_global (f : Profile) {N₀ E η ħ κ c : ℝ} (hNE : 0 < N₀ * E) (hη : 0 < η)
    (hħ : 0 < ħ) (hκ : 0 < κ) (hc : 0 < c) :
    ¬ ∀ x k (_ : IsNull k), (κ * c) * (k ⬝ᵥ (dustT f N₀ E x *ᵥ k)) =
        ħ * κ / (2 * Real.pi) * η * (-c * ev x (along (ConformallyFlat.cong (lift f) x k)
          (expansion (ConformallyFlat.metric (lift f)) (ConformallyFlat.cong (lift f) x k)))) := by
  intro h
  have hsymm : ∀ x, (dustT f N₀ E x).IsSymm := fun x => Unification.MatterSubstrate.matterT_symm _ _
  have hd : FrameRegion.divF (ConformallyFlat.frameField (lift (d := 4) f))
      ⟨fun x => dustT f N₀ E x, dustT_mem f N₀ E⟩ = 0 := by
    convert dust_conserved f N₀ E using 0
  obtain ⟨Λ, hΛ⟩ := (ConformallyFlat.conformal_clausius_iff_einstein (lift (d := 4) f) (by norm_num)
    (fun x => dustT f N₀ E x) (dustT_mem f N₀ E) hd hsymm η ħ κ c hη hħ hκ hc).1 h
  have hα : 0 < couplingConstant ħ η := by unfold couplingConstant; positivity
  have := no_global_dust_light f Λ (couplingConstant ħ η) N₀ E 0 hα hNE.le le_rfl
    (fun x => by rw [lightT_zero, add_zero]; exact hΛ x)
  exact hNE.ne' this.1

/-- The local horizon geometry at a point `x`: matter `T` (given first), curvature `R̂(x)` computed
from `e^{2f(x⁰)} η`, pencil weight `c = pencilWeight A ε`, and the first-order flux and area. -/
def horizonAt (f : Profile) (x : Vec 4) (T : Matrix (Fin 4) (Fin 4) ℝ) (hT : T.IsSymm)
    (η ħ κ Ap εp : ℝ) (hη : 0 < η) (hħ : 0 < ħ) (hκ : 0 < κ) (hAp : 0 < Ap) (hεp : εp ≠ 0) :
    HorizonGeometry 4 where
  T := T
  R := Rhat f x
  T_symm := hT
  R_symm := Rhat_symm f x
  η := η
  η_pos := hη
  ħ := ħ
  ħ_pos := hħ
  κ := κ
  κ_pos := hκ
  c := RegistrationCore.HorizonPencil.pencilWeight Ap εp
  c_pos := by rw [RegistrationCore.HorizonPencil.pencilWeight_eq]; positivity
  deltaQ k := (κ * RegistrationCore.HorizonPencil.pencilWeight Ap εp) * (k ⬝ᵥ (T *ᵥ k))
  deltaA k := RegistrationCore.HorizonPencil.pencilWeight Ap εp * (k ⬝ᵥ (Rhat f x *ᵥ k))
  TU := ħ * κ / (2 * Real.pi)
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area _ _ := rfl

/-- The horizon geometry at `x` carrying the dust, energy `act/τ₀` per pattern. -/
abbrev dustHorizon (f : Profile) (x : Vec 4) (N₀ act τ₀ η ħ κ Ap εp : ℝ) (hη : 0 < η) (hħ : 0 < ħ)
    (hκ : 0 < κ) (hAp : 0 < Ap) (hεp : εp ≠ 0) : HorizonGeometry 4 :=
  horizonAt f x (dustT f N₀ (act / τ₀) x) (Unification.MatterSubstrate.matterT_symm _ _)
    η ħ κ Ap εp hη hħ hκ hAp hεp

/-- **THEOREM**. The horizon's `δA` is the one read from the metric's exact light rays. -/
theorem horizonAt_deltaA_rays (f : Profile) (x : Vec 4) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hT : T.IsSymm) (η ħ κ Ap εp : ℝ) (hη : 0 < η) (hħ : 0 < ħ) (hκ : 0 < κ) (hAp : 0 < Ap)
    (hεp : εp ≠ 0) {k : Vec 4} (hk : IsNull k) :
    (horizonAt f x T hT η ħ κ Ap εp hη hħ hκ hAp hεp).deltaA k =
      Unification.Geometry.congruenceDeltaA (ConformallyFlat.congruences (lift f) x)
        (RegistrationCore.HorizonPencil.pencilWeight Ap εp) k :=
  (ConformallyFlat.deltaA_from_congruence _ x _ k hk).symm

/-- Section M's `MatterPencils` for the dust at `x`: `N = N₀ e^{−3f}` patterns per frame volume at
rest (`ℓ = ê₀`), each with action `act` per tick and one tick per `τ₀`, so energy `act/τ₀`
(`MatterSubstrate.energy_eq_action_mul_fullRate`). -/
def dustPencils (f : Profile) (x : Vec 4) (N₀ act τ₀ η ħ κ Ap εp : ℝ) (hτ : 0 < τ₀) (hη : 0 < η)
    (hħ : 0 < ħ) (hκ : 0 < κ) (hAp : 0 < Ap) (hεp : εp ≠ 0) :
    Unification.MatterSubstrate.MatterPencils
      (dustHorizon f x N₀ act τ₀ η ħ κ Ap εp hη hħ hκ hAp hεp) where
  n k := N₀ * Real.exp (-3 * f.1 (x 0)) * (Pi.single 0 1 ⬝ᵥ k)
  r k := Pi.single 0 1 ⬝ᵥ k
  τ₀ := τ₀
  A := Ap
  ε := εp
  τ₀_pos := hτ
  weight_eq := rfl
  N := N₀ * Real.exp (-3 * f.1 (x 0))
  act := act
  ℓ := Pi.single 0 1
  T_eq := by
    change dustT f N₀ (act / τ₀) x = _
    rw [dustT]; congr 1; ring
  n_eq _ := rfl
  r_eq _ := rfl

theorem e01_null : IsNull (Pi.single 0 1 + Pi.single 1 1 : Vec 4) := by
  refine ⟨?_, fun h => by have := congrFun h 0; simp at this⟩
  simp [minkowskiForm, minkowskiMatrix, mulVec_diagonal, dotProduct, Fin.sum_univ_four,
    Pi.single_apply]

/-- **THEOREM** (`flux_is_lost_heat` for the dust instance). With `N₀ ≠ 0`, the flux of the counted
dust is the reversible lost heat of its continuum count, `δQ = T_U ln 2 · bits`, on every null `k` at
`x` exactly when the action per tick is `ħ ln 2/2π` (section M's `flux_all_iff`). -/
theorem dust_flux_iff (f : Profile) (x : Vec 4) {N₀ act τ₀ η ħ κ Ap εp : ℝ} (hN₀ : N₀ ≠ 0)
    (hτ : 0 < τ₀) (hη : 0 < η) (hħ : 0 < ħ) (hκ : 0 < κ) (hAp : 0 < Ap) (hεp : εp ≠ 0) :
    (∀ k, IsNull k → (dustHorizon f x N₀ act τ₀ η ħ κ Ap εp hη hħ hκ hAp hεp).deltaQ k =
        (dustHorizon f x N₀ act τ₀ η ħ κ Ap εp hη hħ hκ hAp hεp).TU *
          (Real.log 2 * (dustPencils f x N₀ act τ₀ η ħ κ Ap εp hτ hη hħ hκ hAp hεp).bits k)) ↔
      act = ħ * Real.log 2 / (2 * Real.pi) :=
  (dustPencils f x N₀ act τ₀ η ħ κ Ap εp hτ hη hħ hκ hAp hεp).flux_all_iff e01_null (by
    change N₀ * Real.exp (-3 * f.1 (x 0)) * (Pi.single 0 1 ⬝ᵥ (Pi.single 0 1 + Pi.single 1 1)) ^ 2 ≠ 0
    simp [hN₀])

/-- **THEOREM** (the balance for the dust instance). On the dust region of `dust_region_iff`
(`α N₀ E = 12`, `E = act/τ₀`), at every `x⁰ > ε` and every null `k`, the area law with density `σ`,
`bits = σ δA`, holds exactly when `σ α act = 1`. -/
theorem dust_area_iff {f : Profile} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ t, ε < t → f.1 t = Real.log (scale 1 0 t)) {x : Vec 4} (hx : ε < x 0)
    {α N₀ act τ₀ η ħ κ Ap εp σ : ℝ} (hN₀ : N₀ ≠ 0) (hτ : 0 < τ₀) (hη : 0 < η) (hħ : 0 < ħ)
    (hκ : 0 < κ) (hAp : 0 < Ap) (hεp : εp ≠ 0) (hN : α * (N₀ * (act / τ₀)) = 12)
    {k : Vec 4} (hk : IsNull k) :
    (dustPencils f x N₀ act τ₀ η ħ κ Ap εp hτ hη hħ hκ hAp hεp).bits k =
        σ * (dustHorizon f x N₀ act τ₀ η ħ κ Ap εp hη hħ hκ hAp hεp).deltaA k ↔ σ * α * act = 1 := by
  rw [(dustPencils f x N₀ act τ₀ η ħ κ Ap εp hτ hη hħ hκ hAp hεp).area_law_iff σ hk]
  dsimp only [dustPencils, dustHorizon, horizonAt]
  have e := (dust_region_iff hε hf 0 α N₀ (act / τ₀)).2 ⟨rfl, hN⟩ x hx
  have hq := null_einsteinL f 0 x hk
  rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dustT,
    Unification.MatterSubstrate.matterT_null] at hq
  rw [← hq]
  have hk0 : Pi.single 0 1 ⬝ᵥ k ≠ 0 := by
    simpa [Pi.single_apply] using Unification.Geometry.ConformalCongruence.null_time_ne_zero hk
  have hX : N₀ * Real.exp (-3 * f.1 (x 0)) * (Pi.single 0 1 ⬝ᵥ k) ^ 2 / τ₀ ≠ 0 := by
    have := Real.exp_pos (-3 * f.1 (x 0))
    have := hτ.ne'
    positivity
  constructor
  · intro h
    have : N₀ * Real.exp (-3 * f.1 (x 0)) * (Pi.single 0 1 ⬝ᵥ k) ^ 2 / τ₀ * (σ * α * act - 1) = 0 := by
      linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hX)
  · intro h
    linear_combination (-(N₀ * Real.exp (-3 * f.1 (x 0)) * (Pi.single 0 1 ⬝ᵥ k) ^ 2 / τ₀)) * h

/-- **THEOREM** (the density the balance needs). With the coupling `α = 2π/(ħη)` and the action per
tick `ħ ln 2/2π` (what `dust_flux_iff` needs), `σ α act = 1` holds exactly when `σ = η / ln 2`. -/
theorem sigma_iff {σ ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    σ * couplingConstant ħ η * (ħ * Real.log 2 / (2 * Real.pi)) = 1 ↔ σ = η / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold couplingConstant
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

end

end Unification.MatterSubstrate.Dust

#print axioms Unification.MatterSubstrate.Dust.perfect
#print axioms Unification.MatterSubstrate.Dust.stream
#print axioms Unification.MatterSubstrate.Dust.isoMix
#print axioms Unification.MatterSubstrate.Dust.isoMix_eq
#print axioms Unification.MatterSubstrate.Dust.mix_pressure_bounds
#print axioms Unification.MatterSubstrate.Dust.isoMix_rest
#print axioms Unification.MatterSubstrate.Dust.isoMix_light
#print axioms Unification.MatterSubstrate.Dust.matterT_eq_streamTensor
#print axioms Unification.MatterSubstrate.Dust.perfect_add
#print axioms Unification.MatterSubstrate.Dust.matterT_rest
#print axioms Unification.MatterSubstrate.Dust.dustT
#print axioms Unification.MatterSubstrate.Dust.lightT
#print axioms Unification.MatterSubstrate.Dust.counts_per_cell
#print axioms Unification.MatterSubstrate.Dust.dust_eq
#print axioms Unification.MatterSubstrate.Dust.light_eq
#print axioms Unification.MatterSubstrate.Dust.comb_eq_iff
#print axioms Unification.MatterSubstrate.Dust.einstein_perfect_iff
#print axioms Unification.MatterSubstrate.Dust.scale
#print axioms Unification.MatterSubstrate.Dust.scale_pos
#print axioms Unification.MatterSubstrate.Dust.profile_jet
#print axioms Unification.MatterSubstrate.Dust.exp_neg_nat_mul_log
#print axioms Unification.MatterSubstrate.Dust.einstein_dust_light
#print axioms Unification.MatterSubstrate.Dust.region_coeffs
#print axioms Unification.MatterSubstrate.Dust.lightT_zero
#print axioms Unification.MatterSubstrate.Dust.dust_region_iff
#print axioms Unification.MatterSubstrate.Dust.exists_profile
#print axioms Unification.MatterSubstrate.Dust.null_convergence_region
#print axioms Unification.MatterSubstrate.Dust.no_global_dust_light
#print axioms Unification.MatterSubstrate.Dust.glued_flat
#print axioms Unification.MatterSubstrate.Dust.dustT_mem
#print axioms Unification.MatterSubstrate.Dust.toT_dust
#print axioms Unification.MatterSubstrate.Dust.atPoint_E
#print axioms Unification.MatterSubstrate.Dust.atPoint_co
#print axioms Unification.MatterSubstrate.Dust.lift_eq
#print axioms Unification.MatterSubstrate.Dust.dust_conserved
#print axioms Unification.MatterSubstrate.Dust.Rhat_symm
#print axioms Unification.MatterSubstrate.Dust.null_einsteinL
#print axioms Unification.MatterSubstrate.Dust.clausius_region
#print axioms Unification.MatterSubstrate.Dust.clausius_not_global
#print axioms Unification.MatterSubstrate.Dust.horizonAt
#print axioms Unification.MatterSubstrate.Dust.dustHorizon
#print axioms Unification.MatterSubstrate.Dust.horizonAt_deltaA_rays
#print axioms Unification.MatterSubstrate.Dust.dustPencils
#print axioms Unification.MatterSubstrate.Dust.e01_null
#print axioms Unification.MatterSubstrate.Dust.dust_flux_iff
#print axioms Unification.MatterSubstrate.Dust.dust_area_iff
#print axioms Unification.MatterSubstrate.Dust.sigma_iff
