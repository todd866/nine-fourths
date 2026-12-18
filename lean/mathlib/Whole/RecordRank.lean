import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Whole
open Filter Topology

/-- Half-widths for the largest admissible odd interpolation sides. -/
def recordWidths (K : ℕ) : Fin 3 → ℕ := ![(K-1)/4,K/2,K/2]

def retainedCount (K : ℕ) := (2*((K-1)/4)+1)*(2*(K/2)+1)*(2*(K/2))

/-- For every cutoff `K ≥ 2`, the retained count is at least `K ^ 3 / 8`. -/
theorem retainedCount_ge_cube_div_eight {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) ^ 3 / 8 ≤ (retainedCount K : ℝ) := by
  have h1 : K ≤ 4 * (2 * ((K - 1) / 4) + 1) := by omega
  have h2 : K ≤ 2 * (K / 2) + 1 := by omega
  have h3 : K ≤ 2 * (2 * (K / 2)) := by omega
  have h12 : K * K ≤ (4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1) :=
    Nat.mul_le_mul h1 h2
  have h123 : K * K * K ≤
      ((4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1)) * (2 * (2 * (K / 2))) :=
    Nat.mul_le_mul h12 h3
  have hnat : K ^ 3 ≤ 8 * retainedCount K := by
    have hpow : K ^ 3 = K * K * K := by ring
    have hrhs :
        ((4 * (2 * ((K - 1) / 4) + 1)) * (2 * (K / 2) + 1)) * (2 * (2 * (K / 2))) =
          8 * retainedCount K := by
      unfold retainedCount
      ring
    linarith
  have hreal : (K : ℝ) ^ 3 ≤ 8 * (retainedCount K : ℝ) := by exact_mod_cast hnat
  linarith

/-- Leading coefficients of the exact lower and upper channel counts. -/
theorem record_count_limits :
    Tendsto (fun K : ℕ => (retainedCount K : ℝ) / (K : ℝ)^3) atTop (𝓝 (1/2 : ℝ)) ∧
    Tendsto (fun K : ℕ => (6*(3*(K : ℝ)+1)^3) / (K : ℝ)^3) atTop (𝓝 162) := by
  have inf : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have err (c : ℝ) : Tendsto (fun K : ℕ => c / (K : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop inf
  have bounded (f : ℕ → ℝ) (a : ℝ) (room : ∀ K : ℕ, |f K - a*K| ≤ 3) :
      Tendsto (fun K : ℕ => f K / K) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun K : ℕ => a - 3/(K : ℝ)) (h := fun K : ℕ => a + 3/(K : ℝ))
      (by simpa using tendsto_const_nhds.sub (err 3)) (by simpa using tendsto_const_nhds.add (err 3))
    · filter_upwards [eventually_gt_atTop 0] with K hK
      have := (abs_le.mp (room K)).1
      have pos : 0 < (K : ℝ) := by exact_mod_cast hK
      field_simp
      linarith
    · filter_upwards [eventually_gt_atTop 0] with K hK
      have := (abs_le.mp (room K)).2
      have pos : 0 < (K : ℝ) := by exact_mod_cast hK
      field_simp
      linarith
  have first := bounded (fun K => ((2*((K-1)/4)+1 : ℕ) : ℝ)) (1/2) (fun K => by
    have lo : K ≤ 2*(2*((K-1)/4)+1) + 6 := by omega
    have hi : 2*(2*((K-1)/4)+1) ≤ K+6 := by omega
    have l := Nat.cast_le (α := ℝ).mpr lo
    have r := Nat.cast_le (α := ℝ).mpr hi
    rw [abs_le]; push_cast at l r ⊢; constructor <;> linarith)
  have second := bounded (fun K => ((2*(K/2)+1 : ℕ) : ℝ)) 1 (fun K => by
    have lo : K ≤ 2*(K/2)+1 := by omega
    have hi : 2*(K/2)+1 ≤ K+1 := by omega
    have l := Nat.cast_le (α := ℝ).mpr lo
    have r := Nat.cast_le (α := ℝ).mpr hi
    rw [abs_le]; push_cast at l r ⊢; constructor <;> linarith)
  have third := bounded (fun K => ((2*(K/2) : ℕ) : ℝ)) 1 (fun K => by
    have lo : K ≤ 2*(K/2)+1 := by omega
    have hi : 2*(K/2) ≤ K := by omega
    have l := Nat.cast_le (α := ℝ).mpr lo
    have r := Nat.cast_le (α := ℝ).mpr hi
    rw [abs_le]; push_cast at l r ⊢; constructor <;> linarith)
  have upper := bounded (fun K => 3*K+1) 3 (fun K => by norm_num)
  constructor
  · convert (first.mul second).mul third using 1
    · funext K; dsimp [retainedCount]; push_cast; ring
    · norm_num
  · convert (tendsto_const_nhds (x := (6:ℝ))).mul (upper.pow 3) using 1
    · funext K; ring
    · norm_num

/-- A positive leading coefficient disappears in the logarithmic exponent. -/
theorem exponent_of_power_limit (f : ℝ → ℝ) (a c : ℝ) (hc : 0 < c)
    (growth : Tendsto (fun R => f R / R^a) atTop (𝓝 c)) :
    Tendsto (fun R => Real.log (f R) / Real.log R) atTop (𝓝 a) := by
  have small := ((Real.continuousAt_log hc.ne').tendsto.comp growth).div_atTop Real.tendsto_log_atTop
  apply Tendsto.congr' _ (by simpa using (tendsto_const_nhds (x := a)).add small)
  filter_upwards [eventually_gt_atTop (1:ℝ), growth.eventually_const_lt hc] with R hr h
  have rp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hr) a
  have fp : 0 < f R := (div_pos_iff_of_pos_right rp).mp h
  change a + Real.log (f R / R^a) / Real.log R = _
  rw [Real.log_div fp.ne' rp.ne', Real.log_rpow (lt_trans zero_lt_one hr)]
  field_simp [(Real.log_pos hr).ne']
  ring

noncomputable def k41Cutoff (c R : ℝ) : ℕ := ⌊c*R^(3/4 : ℝ)⌋₊

/-- If a count divided by `K³` tends to `a`, its value at the floored cutoff
`⌊c R^(3/4)⌋₊` divided by `R^(9/4)` tends to `a c³` for positive `c`. -/
theorem k41_cutoff_power_limit (c : ℝ) (hc : 0 < c) (f : ℕ → ℝ) (a : ℝ)
    (hf : Tendsto (fun K : ℕ => f K / (K : ℝ)^3) atTop (𝓝 a)) :
    Tendsto (fun R => f (k41Cutoff c R) / R^(9/4 : ℝ)) atTop (𝓝 (a*c^3)) := by
  have inf : Tendsto (fun R : ℝ => c*R^(3/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).const_mul_atTop hc
  have cut : Tendsto (k41Cutoff c) atTop atTop := tendsto_nat_floor_atTop.comp inf
  have ratio : Tendsto (fun R : ℝ => (k41Cutoff c R : ℝ) / R^(3/4 : ℝ)) atTop (𝓝 c) := by
    have h := (tendsto_nat_floor_div_atTop.comp inf).mul_const c
    apply Tendsto.congr' _ (by simpa only [one_mul] using h)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    change ((k41Cutoff c R : ℝ) / (c*R^(3/4 : ℝ))) * c = _
    field_simp
  apply Tendsto.congr' _ ((hf.comp cut).mul (ratio.pow 3))
  filter_upwards [eventually_gt_atTop (0:ℝ),cut.eventually_gt_atTop 0] with R hR hK
  have powid : (R^(3/4 : ℝ))^3 = R^(9/4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  change (f _ / (k41Cutoff c R : ℝ)^3) * ((k41Cutoff c R : ℝ)/R^(3/4 : ℝ))^3 = _
  rw [div_pow, powid]
  have nz : (k41Cutoff c R : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp

/-- For `c > 0`, the retained and upper channel counts at the cutoff both have
logarithmic exponent `9/4`. -/
theorem k41_channel_exponents (c : ℝ) (hc : 0 < c) :
    Tendsto (fun R => Real.log (retainedCount (k41Cutoff c R)) / Real.log R) atTop (𝓝 (9/4 : ℝ)) ∧
    Tendsto (fun R => Real.log (6*(3*(k41Cutoff c R : ℝ)+1)^3) / Real.log R) atTop (𝓝 (9/4 : ℝ)) := by
  have scale (f : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
      (hf : Tendsto (fun K : ℕ => f K / (K : ℝ)^3) atTop (𝓝 a)) :
      Tendsto (fun R => Real.log (f (k41Cutoff c R)) / Real.log R) atTop (𝓝 (9/4 : ℝ)) := by
    exact exponent_of_power_limit _ _ (a*c^3) (by positivity) (k41_cutoff_power_limit c hc f a hf)
  exact ⟨scale _ _ (by norm_num) record_count_limits.1, scale _ _ (by norm_num) record_count_limits.2⟩

/-- Invert the rank exponent at the largest admissible side. The lower and
upper channel counts enter only through their logarithmic growth. -/
theorem record_side_exponent (rank : ℕ → ℝ) (side : ℝ → ℕ) (q M : ℝ → ℝ)
    (ω d : ℝ) (hω : 0 < ω)
    (exponent : Tendsto (fun n : ℕ => Real.log (rank n) / Real.log n) atTop (𝓝 ω))
    (hq : Tendsto (fun R => Real.log (q R) / Real.log R) atTop (𝓝 d))
    (hM : Tendsto (fun R => Real.log (M R) / Real.log R) atTop (𝓝 d))
    (grow : Tendsto side atTop atTop)
    (positive : ∀ᶠ R in atTop, 0 < q R ∧ 0 < rank (side R))
    (fits : ∀ᶠ R in atTop, rank (side R) ≤ M R ∧ q R ≤ rank (side R + 1)) :
    Tendsto (fun R => Real.log (side R) / Real.log R) atTop (𝓝 (d/ω)) := by
  let slope (n : ℕ) := Real.log (rank n) / Real.log n
  have plus : Tendsto (fun R => side R + 1) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_succ (side R)) grow
  have upper := hM.div (exponent.comp grow) hω.ne'
  have lower := hq.div (exponent.comp plus) hω.ne'
  have small : Tendsto (fun R => Real.log 2 / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun R => Real.log (side R) / Real.log R)
    (by simpa only [sub_zero] using lower.sub small) upper
  · filter_upwards [positive, fits, grow.eventually_ge_atTop 2, eventually_gt_atTop (1:ℝ),
      (exponent.comp plus).eventually_const_lt hω] with R hp hf hn hR hs
    change 0 < slope (side R+1) at hs
    have e : 0 < Real.log R := Real.log_pos hR
    have n : (1:ℝ) < side R := by exact_mod_cast hn
    have ns : (1:ℝ) < (side R+1 : ℕ) := by push_cast; linarith
    have step : Real.log (side R+1 : ℕ) ≤ Real.log (side R) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    have eq : (Real.log (rank (side R+1)) / Real.log R) / slope (side R+1) =
        Real.log (side R+1 : ℕ) / Real.log R := by
      have hnz : Real.log (rank (side R+1)) ≠ 0 := by
        intro z; simp [slope,z] at hs
      dsimp [slope]
      field_simp
    change (Real.log (q R) / Real.log R) / slope (side R+1) - _ ≤ _
    have bound := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.log_le_log hp.1 hf.2) e.le) hs.le
    rw [eq] at bound
    linarith [div_le_div_of_nonneg_right step e.le, add_div (Real.log (side R)) (Real.log 2) (Real.log R)]
  · filter_upwards [positive, fits, grow.eventually_ge_atTop 2, eventually_gt_atTop (1:ℝ),
      (exponent.comp grow).eventually_const_lt hω] with R hp hf hn hR hs
    have e := Real.log_pos hR
    change 0 < slope (side R) at hs
    have hnz : Real.log (rank (side R)) ≠ 0 := by intro z; simp [slope,z] at hs
    have eq : (Real.log (rank (side R)) / Real.log R) / slope (side R) =
        Real.log (side R) / Real.log R := by
      dsimp [slope]
      field_simp
    rw [← eq]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Real.log_le_log hp.2 hf.1) e.le) hs.le

section Restriction

variable {A B C U V W X Y Z : Type*}
variable [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
variable [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
variable [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
variable [Module ℝ A] [Module ℝ B] [Module ℝ C]
variable [Module ℝ U] [Module ℝ V] [Module ℝ W]
variable [Module ℝ X] [Module ℝ Y] [Module ℝ Z]

/-- Exact restriction with two independent real linear encoders and a linear decoder. -/
def RecordRestriction (F : A → B → C) (G : U → V → W) : Prop :=
  ∃ (P : A →ₗ[ℝ] U) (Q : B →ₗ[ℝ] V) (D : W →ₗ[ℝ] C), ∀ a b, F a b = D (G (P a) (Q b))

theorem record_restriction_trans {F : A → B → C} {G : U → V → W} {H : X → Y → Z}
    (fg : RecordRestriction F G) (gh : RecordRestriction G H) : RecordRestriction F H := by
  obtain ⟨a,b,c,f⟩ := fg
  obtain ⟨u,v,w,g⟩ := gh
  exact ⟨u.comp a,v.comp b,c.comp w,fun x y => (f x y).trans (congrArg c (g _ _))⟩

end Restriction

abbrev channelProduct (I : Type*) (a b : I → ℝ) := a*b

theorem record_reindex {I J : Type*} (e : I ≃ J) :
    RecordRestriction (channelProduct I) (channelProduct J) := by
  refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap,
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap,
    (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap,?_⟩
  intro a b
  funext i
  change a i * b i = a (e.symm (e i)) * b (e.symm (e i))
  rw [e.symm_apply_apply]

theorem record_pad {d e : ℕ} (h : d ≤ e) :
    RecordRestriction (channelProduct (Fin d)) (channelProduct (Fin e)) := by
  let pad : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ) := LinearMap.pi fun i =>
    if p : i.val < d then LinearMap.proj ⟨i.val,p⟩ else 0
  refine ⟨pad,pad,LinearMap.funLeft ℝ ℝ (Fin.castLE h),?_⟩
  intro a b
  funext i
  change a i * b i = pad a (Fin.castLE h i) * pad b (Fin.castLE h i)
  simp [pad]

abbrev recordMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev recordMatMul (n : ℕ) (A B : recordMat n) := A*B

/-- Real separated-product rank, using the least sufficient diagonal size. -/
noncomputable def recordMatrixRank (n : ℕ) : ℕ :=
  sInf {d | RecordRestriction (recordMatMul n) (channelProduct (Fin d))}

theorem record_rank_le_iff (n d : ℕ) : recordMatrixRank n ≤ d ↔
    RecordRestriction (recordMatMul n) (channelProduct (Fin d)) := by
  classical
  let T := Fin n × Fin n × Fin n
  have naive : RecordRestriction (recordMatMul n) (channelProduct T) := by
    let left : recordMat n →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun A t => A t.1 t.2.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let right : recordMat n →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun B t => B t.2.1 t.2.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let read : (T → ℝ) →ₗ[ℝ] recordMat n :=
      { toFun := fun c => Matrix.of fun i j => ∑ k, c (i,k,j)
        map_add' := by intros; ext; simp [Finset.sum_add_distrib]
        map_smul' := by intros; ext; simp [Finset.mul_sum] }
    exact ⟨left,right,read,fun _ _ => rfl⟩
  have nonempty : {r | RecordRestriction (recordMatMul n) (channelProduct (Fin r))}.Nonempty :=
    ⟨Fintype.card T,record_restriction_trans naive (record_reindex (Fintype.equivFin T))⟩
  exact ⟨fun h => record_restriction_trans (Nat.sInf_mem nonempty) (record_pad h), fun h => Nat.sInf_le h⟩

theorem matrix_side_le_rank (n : ℕ) : n ≤ recordMatrixRank n := by
  obtain ⟨P,Q,D,law⟩ := (record_rank_le_iff n _).mp (le_refl (recordMatrixRank n))
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro A ha
    have h := law A 1
    simpa [recordMatMul, channelProduct, ha] using h
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp [recordMat, Module.finrank_matrix] at dim
  exact le_trans (Nat.le_mul_self n) dim


/-- A diagonal law on n coordinates needs at least n separated products. -/
theorem diagonal_record_lower {n d : ℕ}
    (h : RecordRestriction (channelProduct (Fin n)) (channelProduct (Fin d))) : n ≤ d := by
  obtain ⟨P,Q,D,law⟩ := h
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro a ha
    simpa [channelProduct, ha] using law a 1
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end Whole
