import Unification.Geometry.ConformalTime
import Unification.RegistrationHeat.MatterHorizon
import Unification.RegistrationHeat.LightRecord

/-!
# A 3+1 geometry whose matter is tied-up patterns, the matter given first

Scratch header; replaced below.
-/

namespace Unification.MatterSubstrate.Dust

open Matrix Jacobson Finset
open Unification.Geometry Unification.Geometry.ConformalTime
open Unification.Geometry.ConformalFRW (δ eta η_apply δ_self δ_ne eta_sq eta_of_zero eta_of_ne)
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
conserved tied-up energy `E` (`MatterSubstrate.tied_conserved`). A coordinate cell has frame volume
`e^{3f}`, so the frame energy density is `N₀ E e^{−3f}`: `T̂ = N₀ E e^{−3f} ê₀ê₀`. -/
def dustT (f : Profile) (N₀ E : ℝ) (x : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  matterT (N₀ * E * Real.exp (-3 * f.1 (x 0))) (Pi.single 0 1)

/-- **Light** on `e^{2f(x⁰)} η`: null patterns in the six directions `±êᵢ`, a fixed number per unit
coordinate volume, each delivering energy `∝ e^{−f}` where it is absorbed by matter at rest; `R₀` is
their energy per coordinate volume at `e^{f} = 1`. Frame density `R₀ e^{−4f}`, as six null streams
(`isoMix _ 1`). -/
def lightT (f : Profile) (R₀ : ℝ) (x : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  isoMix (R₀ * Real.exp (-4 * f.1 (x 0)) / 6) 1

/-- **THEOREM** (the counts). The patterns per coordinate cell times the energy each carries is the
same at every point: `ρ_dust e^{3f} = N₀ E` and `ρ_light e^{4f} = R₀`. -/
theorem counts_conserved (f : Profile) (N₀ E R₀ : ℝ) (x : Vec 4) :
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

end

end Unification.MatterSubstrate.Dust
