import Mathlib.Analysis.Calculus.Deriv.Prod
import Unification.CascadeResponse
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Ultrafilter

/-!
# Continuous time at the entrance to a forced cascade

The two-way tangent chain at b = 2, β = 0 is dissipative in a weighted
square norm. Finite cuts give global forward solutions with common
coordinate bounds. The first shell is the only observed quantity.
-/
namespace Unification.CascadeTime
open CascadeResponse Filter Set Topology
noncomputable section

def A := tangent 2 0

theorem row0 (x : Profile) : A.op x 0 = -x 0 - x 1 := by
  simp [A,row_apply,Chain.row,tangent]; ring

theorem rowS (x : Profile) (j : ℕ) :
    A.op x (j+1) = 2^(j+1) * (2*x j - x (j+1) - x (j+2)) := by
  simp [A,row_apply,Chain.row,tangent]; ring

/-- Twice the shell perturbation energy in the normalization of CascadeResponse. -/
def part (x : Profile) (j : ℕ) := (x j)^2 / 2^j

def edge (x : Profile) : ℕ → ℝ
  | 0 => 0
  | j+1 => 2*x j*x (j+1) + (x j)^2

theorem local_balance (x : Profile) (j : ℕ) :
    2 * (x j * A.op x j / 2^j) ≤ edge x j - edge x (j+1) := by
  cases j with
  | zero => rw [row0]; simp only [edge,pow_zero,div_one]; nlinarith [sq_nonneg (x 0)]
  | succ j =>
    rw [rowS,edge,edge,← mul_assoc,mul_right_comm (x (j+1)),
      mul_div_cancel_right₀ _ (by positivity)]
    nlinarith [sq_nonneg (x j - x (j+1))]

theorem dissipates (x : Profile) (N : ℕ) (hz : x N = 0) :
    ∑ j ∈ Finset.range N, 2 * (x j * A.op x j / 2^j) ≤ 0 := by
  apply (Finset.sum_le_sum (s := Finset.range N) (fun j _ => local_balance x j)).trans
  rw [Finset.sum_range_sub',edge]
  have hw : 0 ≤ edge x N := by
    cases N with
    | zero => exact le_rfl
    | succ k => simp [edge,hz,sq_nonneg]
  linarith

variable {N : ℕ}

def pad (v : Fin N → ℝ) (j : ℕ) : ℝ := if h : j < N then v ⟨j,h⟩ else 0

def cut (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun v j => A.op (pad v) j.val
    map_add' := by
      intro x y
      have hh : pad (x+y) = pad x + pad y := by ext j; simp [pad]; split <;> simp
      simp only [hh,map_add]; rfl
    map_smul' := by
      intro c v
      have hh : pad (c • v) = c • pad v := by ext j; simp [pad]
      simp only [hh,map_smul]; rfl } : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))

def trunc (N : ℕ) (t : ℝ) : Profile :=
  pad ((NormedSpace.exp (t • cut N)) (fun i => pulse i.val))

theorem trunc_init (N : ℕ) (hN : 0 < N) : trunc N 0 = pulse := by
  ext j
  simp [trunc,pad,pulse]
  split
  · rfl
  · rw [ite_eq_right (by omega)]

theorem trunc_deriv (N : ℕ) (t : ℝ) (j : ℕ) (hj : j < N) :
    HasDerivAt (fun s => trunc N s j) (A.op (trunc N t) j) t := by
  let v := fun i : Fin N => pulse i.val
  let P : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨j,hj⟩
  have hv := (hasDerivAt_exp_smul_const' (cut N) t).clm_apply (hasDerivAt_const t v)
  have hh := P.hasFDerivAt.comp_hasDerivAt t hv
  simp only [map_zero,add_zero] at hh
  simp only [trunc,pad,dite_eq_left hj]
  exact hh

theorem trunc_energy (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ Finset.range N, part (trunc N t) i ≤ 1 := by
  let E := fun t => ∑ i ∈ Finset.range N, part (trunc N t) i
  have h (s : ℝ) : HasDerivAt E
      (∑ i ∈ Finset.range N, 2 * (trunc N s i * A.op (trunc N s) i / 2^i)) s := by
    unfold E part
    apply HasDerivAt.fun_sum
    intro i hi
    convert ((trunc_deriv N s i (Finset.mem_range.mp hi)).pow 2).div_const (2^i) using 1
    norm_num
    ring
  have hm : Antitone E := by
    apply antitone_of_deriv_nonpos (fun x => (h x).differentiableAt)
    intro x
    rw [(h x).deriv]
    exact dissipates _ _ (by simp [trunc,pad])
  have he : E 0 = 1 := by
    unfold E
    rw [trunc_init N (by omega),Finset.sum_eq_single 0]
    · simp [part,pulse]
    · intro i _ hi; simp [part,pulse,hi]
    · simp [show 0 < N by omega]
  exact (hm ht).trans_eq he

theorem trunc_bound (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    |trunc N t j| ≤ 2^j := by
  by_cases hj : j < N
  · let E := fun t => ∑ i ∈ Finset.range N, part (trunc N t) i
    have hi : part (trunc N t) j ≤ E t :=
      Finset.single_le_sum (f := part (trunc N t)) (fun i _ => by unfold part; positivity)
        (Finset.mem_range.mpr hj)
    have hb := (div_le_iff₀ (show (0:ℝ) < 2^j by positivity)).mp (hi.trans (trunc_energy N (by omega) t ht))
    rw [one_mul] at hb
    have hh : (2:ℝ)^j ≤ (2^j)^2 := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hb.trans hh) (by positivity)
  · simp [trunc,pad,hj]

/-- One single limiting trajectory for every coordinate and every time.
Only nonnegative times are used in the compactness argument. -/
theorem compact_limit :
    ∃ (x : ℝ → Profile) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      (∀ t ≥ 0, ∀ j, Tendsto (fun n => trunc n t j) U (𝓝 (x t j))) ∧
      (∀ t ≥ 0, ∀ j, |x t j| ≤ 2^j) := by
  let K : Set (ℝ → Profile) := Set.pi univ fun _ =>
    Set.pi univ fun j : ℕ => Icc (-((2:ℝ)^j)) (2^j)
  have hc : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let u := fun n t => trunc n (max t 0)
  obtain ⟨x,hx,hu⟩ := hc.exists_mapClusterPt (u := u) (f := atTop) (by
    rw [le_principal_iff,mem_map]
    exact Eventually.of_forall fun n t _ j _ =>
      abs_le.mp (trunc_bound n _ (le_max_right t 0) j))
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hu
  refine ⟨x,U,hU,?_,fun t _ j => abs_le.mpr (hx t (mem_univ _) j (mem_univ _))⟩
  intro t ht j
  simpa only [u,max_eq_left ht] using
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim t) j)


/-- A row involves at most three coordinates. -/
def major (c : Profile) : Profile
  | 0 => c 0 + c 1
  | j+1 => 2^(j+1) * (2*c j + c (j+1) + c (j+2))

theorem row_bound {x c : Profile} (h : ∀ j, |x j| ≤ c j) (j : ℕ) :
    |A.op x j| ≤ major c j := by
  cases j with
  | zero =>
    rw [row0,major]
    apply (abs_sub _ _).trans
    rw [abs_neg]
    exact add_le_add (h 0) (h 1)
  | succ j =>
    rw [rowS,major,abs_mul,abs_of_pos (show (0:ℝ) < 2^(j+1) by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_sub _ _).trans
    apply add_le_add _ (h _)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (by norm_num)) (h _)

theorem row_diff {x : ℝ → Profile} {v : Profile} {t : ℝ} {j : ℕ}
    (h : ∀ i ≤ j+1, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => A.op (x s) j) (A.op v j) t := by
  cases j with
  | zero =>
    simp only [row0]
    exact (h 0 (by omega)).neg.sub (h 1 le_rfl)
  | succ j =>
    simp only [rowS]
    exact ((((h j (by omega)).const_mul 2).sub (h (j+1) (by omega))).sub
      (h (j+2) le_rfl)).const_mul _

theorem slope_error {f g l : ℝ → ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (l t) t)
    {M : ℝ} (hm : ∀ t ≥ 0, |l t| ≤ M) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ne : v ≠ u) :
    |(f v - f u)/(v-u) - g u| ≤ M * |v-u| := by
  have h : ∃ w ∈ uIcc u v, g w = (f v - f u)/(v-u) := by
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope f g h cf.continuousOn (fun t _ => df t)
      rw [uIcc_of_ge h.le]
      exact ⟨w,Ioo_subset_Icc_self hw,he.trans (by rw [← neg_div_neg_eq]; simp)⟩
    · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope f g h cf.continuousOn (fun t _ => df t)
      rw [uIcc_of_le h.le]
      exact ⟨w,Ioo_subset_Icc_self hw,he⟩
  obtain ⟨w,hw,he⟩ := h
  have hw0 := le_trans (le_min hu hv) hw.1
  have hmw : |w-u| ≤ |v-u| := by
    simp only [uIcc,mem_Icc] at hw
    rw [abs_le]
    rcases le_total u v with le | le
    · rw [min_eq_left le,max_eq_right le] at hw
      rw [abs_of_nonneg (sub_nonneg.mpr le)]
      constructor <;> linarith
    · rw [min_eq_right le,max_eq_left le] at hw
      rw [abs_of_nonpos (sub_nonpos.mpr le)]
      constructor <;> linarith
  have hbound := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (dg t).differentiableAt)
    (fun t ht => by rw [(dg t).deriv,Real.norm_eq_abs]; exact hm t ht)
    (show u ∈ Ici 0 from hu) (show w ∈ Ici 0 from hw0)
  rw [← he]
  simp only [Real.norm_eq_abs] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hmw ((abs_nonneg _).trans (hm u hu)))


theorem row_cont (j : ℕ) : Continuous (fun x : Profile => A.op x j) := by
  cases j with
  | zero => simp only [row0]; fun_prop
  | succ j => simp only [rowS]; fun_prop

def Solution (x : ℝ → Profile) : Prop :=
  x 0 = pulse ∧ (∀ t ≥ 0, ∀ j, |x t j| ≤ 2^j) ∧
    ∀ t ≥ 0, ∀ j, HasDerivWithinAt (fun s => x s j) (A.op (x t) j) (Ici 0) t

/-- Existence from compactness of finite continuous-time cuts. This
argument does not require uniqueness or any summability of the time jets. -/
theorem exists_solution : ∃ x, Solution x ∧ ∀ t ≥ 0, ∀ m, ∑ j ∈ Finset.range m, part (x t) j ≤ 1 := by
  obtain ⟨x,U,hU,lim,bd⟩ := compact_limit
  refine ⟨x,⟨?_,bd,?_⟩,?_⟩
  case refine_3 =>
    intro t ht m
    have hn : Tendsto (fun n => ∑ j ∈ Finset.range m, part (trunc n t) j) (U : Filter ℕ)
        (𝓝 (∑ j ∈ Finset.range m, part (x t) j)) :=
      tendsto_finsetSum _ (fun j _ => ((lim t ht j).pow 2).div_const _)
    apply le_of_tendsto hn
    filter_upwards [hU (eventually_gt_atTop m)] with n hn
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn.le)
      (fun j _ _ => by unfold part; positivity)).trans (trunc_energy n (by omega) t ht)
  · ext j
    apply tendsto_nhds_unique (lim 0 le_rfl j)
    apply tendsto_const_nhds.congr'
    filter_upwards [hU (eventually_gt_atTop 0)] with n hn
    rw [trunc_init n hn]
  intro t ht j
  let M := major (major (fun i => 2^i)) j
  have hsl (s : ℝ) (hs : 0 ≤ s) (ne : s ≠ t) :
      |(x s j - x t j)/(s-t) - A.op (x t) j| ≤ M * |s-t| := by
    have hlim := ((lim s hs j).sub (lim t ht j)).div_const (s-t)
    have ha := ((row_cont j).tendsto (x t)).comp
      (show Tendsto (fun n => trunc n t) (U : Filter ℕ) (𝓝 (x t)) from
        tendsto_pi_nhds.mpr (lim t ht))
    apply le_of_tendsto ((hlim.sub ha).abs)
    filter_upwards [hU (eventually_gt_atTop (j+1))] with n hn
    exact slope_error (f := fun r => trunc n r j)
      (g := fun r => A.op (trunc n r) j) (l := fun r => A.op (A.op (trunc n r)) j)
      (fun r => trunc_deriv n r j (by omega))
      (fun r => row_diff (fun i hi => trunc_deriv n r i (by omega)))
      (fun r hr => row_bound (row_bound (trunc_bound n r hr)) j) ht hs ne
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun s => M * |s-t|) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    have hc : Continuous (fun s => M * |s-t|) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ici 0 \ {t}) (x := t)
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.norm_eq_abs,slope_def_field]
    exact hsl s hs.1 hs.2

theorem jet_deriv (x : ℝ → Profile) (h : Solution x) : ∀ n t, 0 ≤ t → ∀ j, HasDerivWithinAt (fun s => (A.op^n) (x s) j)
    ((A.op^(n+1)) (x t) j) (Ici (0:ℝ)) t := by
  intro n
  induction n with
  | zero => simpa using h.2.2
  | succ n ih =>
    intro s hs i
    rw [pow_succ' A.op (n+1),mul_apply_eq_comp]
    simp only [pow_succ' A.op n,mul_apply_eq_comp] at ih ⊢
    cases i with
    | zero =>
      simpa only [row0,Pi.neg_def,Pi.sub_def] using (ih s hs 0).neg.sub (ih s hs 1)
    | succ i =>
      simpa only [rowS,Pi.sub_def] using ((((ih s hs i).const_mul 2).sub (ih s hs (i+1))).sub
        (ih s hs (i+2))).const_mul ((2:ℝ)^(i+1))

theorem jet (x : ℝ → Profile) (h : Solution x) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    iteratedDerivWithin k (fun s => x s j) (Ici 0) t = (A.op^k) (x t) j := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ((jet_deriv x h k t ht j).congr (fun y hy => ih y hy) (ih t ht)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)

theorem measured_moments (x : ℝ → Profile) (h : Solution x) (k : ℕ) :
    iteratedDerivWithin k (fun s => x s 0) (Ici 0) 0 = moment A k := by
  rw [jet x h k 0 le_rfl 0,h.1]
  rfl


/-- An upper bound on the first 2n+1 probe derivatives propagates back to
the first n hidden coordinates, with an explicit loss per edge. -/
theorem recover_bound {n : ℕ} {C L : ℝ} (hc : 0 < C) (hl : 1 ≤ L)
    (hm : ∀ i ≤ 2*n, |moment A i| ≤ C * L^i)
    (j i : ℕ) (h : i+j ≤ 2*n) :
    |(A.op^i) pulse j| ≤ C * L^i * (4*L)^j := by
  have hp : 0 < L := by linarith
  let v := fun k => (A.op^k) pulse
  change |v i j| ≤ _
  have hv (k : ℕ) : v (k+1) = A.op (v k) := by
    unfold v; rw [pow_succ',mul_apply_eq_comp]
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    cases j with
    | zero =>
      rw [pow_zero,mul_one]
      exact hm i (by omega)
    | succ j =>
      let B := C * L^i * (4*L)^j
      have bp : 0 < B := by unfold B; positivity
      have h1 : |v i j| ≤ B := ih j (by omega) i (by omega)
      have h2 : |v (i+1) j| ≤ B*L := by
        exact (ih j (by omega) (i+1) (by omega)).trans_eq (by unfold B; rw [pow_succ]; ring)
      have h3 : |v (i+1) j / (2:ℝ)^j| ≤ B*L := by
        rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans h2
      have eq : C * L^i * (4*L)^(j+1) = 4 * (B*L) := by unfold B; rw [pow_succ]; ring
      rw [eq]
      have hb : B ≤ B * L := le_mul_of_one_le_right bp.le hl
      rw [abs_le] at h1 h3 ⊢
      cases j with
      | zero =>
        have he : v (i+1) 0 / (2:ℝ)^0 = -v i 0 - v i 1 := by rw [hv,row0,pow_zero,div_one]
        constructor <;> linarith
      | succ k =>
        have he : v (i+1) (k+1) / (2:ℝ)^(k+1) =
            2 * v i k - v i (k+1) - v i (k+2) := by
          rw [hv,rowS,mul_div_cancel_left₀ _ (by positivity)]
        have hk : |v i k| ≤ B := by
          apply (ih k (by omega) i (by omega)).trans
          unfold B
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith : 1 ≤ 4*L) (by omega)) (by positivity)
        rw [abs_le] at hk
        constructor <;> linarith

theorem reach_growth (n : ℕ) :
    (2:ℝ)^(n^2) ≤ |(A.op^n) pulse n|^2 := by
  rw [arrival,sq_abs]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,mul_pow,
      show (n+1)^2 = n^2 + (2*n+1) by ring,pow_add]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    have he : A.down n = 2^(n+2) := by simp [A,tangent,pow_succ]
    rw [he,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)


/-- Every nonzero Taylor argument gives an unbounded sequence of absolute
terms. This is growth of the time derivatives at the kick, not of the signal. -/
theorem no_taylor_bound (z : ℝ) (hz : z ≠ 0) (M : ℝ)
    (hb : ∀ i : ℕ, |moment A i / (i.factorial : ℝ) * z^i| ≤ M) : False := by
  let C := 1 + |M| + 2/|z|
  have hz' := abs_pos.mpr hz
  have hc : 1 ≤ C := by unfold C; linarith [abs_nonneg M,show 0 < 2/|z| by positivity]
  have hc' : 0 < C := by linarith
  have mc : M ≤ C := by unfold C; linarith [le_abs_self M,show 0 < 2/|z| by positivity]
  have cz : 2/|z| ≤ C := by unfold C; linarith [abs_nonneg M]
  let D := (4*C^3)^2
  have hd : 0 < D := by unfold D; positivity
  have tend := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (tend.eventually (gt_mem_nhds (show (0:ℝ) < 1/D by positivity)))).exists
  change (n:ℝ)^4 / 2^n < 1/D at he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let L := C * n
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le hc hn'
  have hm : ∀ i ≤ 2*n, |moment A i| ≤ C * L^i := by
    intro i hi
    have hf : (0:ℝ) < i.factorial := by positivity
    have h := (hb i).trans mc
    rw [abs_mul,abs_div,abs_pow,abs_of_pos hf] at h
    have hfac : (i.factorial : ℝ) ≤ (2 * (n:ℝ))^i := by
      exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left hi i)
    calc
      |moment A i| ≤ C * (i.factorial / |z|^i) := by
        field_simp at h ⊢
        nlinarith
      _ ≤ C * ((2 * (n:ℝ))^i / |z|^i) := by gcongr
      _ ≤ C * L^i := by
        rw [← div_pow,show 2 * (n:ℝ) / |z| = (2/|z|)*n by ring]
        unfold L
        gcongr
  have upper : |(A.op^n) pulse n| ≤ (4*C*L^2)^n := by
    apply (recover_bound hc' hl hm n n (by omega)).trans
    have hcN : C ≤ C^n := by simpa using pow_le_pow_right₀ hc (show 1 ≤ n from hn)
    calc
      _ ≤ C^n * L^n * (4*L)^n := by gcongr
      _ = _ := by rw [← mul_pow,← mul_pow]; ring
  have big : (4*C*L^2)^2 < 2^n := by
    rw [div_lt_div_iff₀ (by positivity) hd] at he
    calc
      (4*C*L^2)^2 = (n:ℝ)^4 * D := by unfold D L; ring
      _ < _ := by linarith
  have low := (reach_growth n).trans (pow_le_pow_left₀ (abs_nonneg _) upper 2)
  rw [← pow_mul, Nat.mul_comm n 2,pow_mul, sq n, pow_mul] at low
  exact (pow_lt_pow_left₀ big (by positivity) hn.ne').not_ge low

theorem zero_radius (x : ℝ → Profile) (h : Solution x) (z : ℝ) (hz : z ≠ 0) :
    ¬ Summable (fun i : ℕ =>
      iteratedDerivWithin i (fun t => x t 0) (Ici 0) 0 / (i.factorial : ℝ) * z^i) := by
  simp only [measured_moments x h]
  intro hs
  obtain ⟨M,hm⟩ := hs.tendsto_atTop_zero.abs.bddAbove_range
  exact no_taylor_bound z hz M (fun i => hm (mem_range_self i))

/-- Even redefining the past cannot make the measured future analytic at zero. -/
theorem no_analytic_extension (x : ℝ → Profile) (h : Solution x)
    (g : ℝ → ℝ) (hg : ∀ t ≥ 0, g t = x t 0) : ¬ AnalyticAt ℝ g 0 := by
  intro ha
  obtain ⟨z,hz,hs⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioi (0:ℝ)).and
      (ha.hasFPowerSeriesAt.eventually_hasSum.filter_mono nhdsWithin_le_nhds)).exists
  have he (k : ℕ) : iteratedDeriv k g 0 =
      iteratedDerivWithin k (fun t => x t 0) (Ici 0) 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ha.contDiffAt (mem_Ici.mpr le_rfl)]
    exact iteratedDerivWithin_congr (f := g) (g := fun t => x t 0)
      (s := Ici 0) (fun t ht => hg t ht) (mem_Ici.mpr le_rfl)
  apply zero_radius x h z (mem_Ioi.mp hz).ne'
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,he] using hs.summable

/-- A single bounded continuous-time response with no finite linear
realization of all its right derivatives at zero. -/
theorem infinite_time {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : ℝ → Profile) (h : Solution x) (B : Module.End ℝ E) (v : E) (c : E →ₗ[ℝ] ℝ)
    (same : ∀ k, c ((B^k) v) = iteratedDerivWithin k (fun t => x t 0) (Ici 0) 0) :
    ¬ FiniteDimensional ℝ E :=
  infinite_response (b := 2) (β := 0) (by norm_num) (by norm_num) (by norm_num)
    B v c (fun k => (same k).trans (measured_moments x h k))

/-- Every finite probe is analytic at every time. -/
theorem finite_analytic (N : ℕ) (hN : 0 < N) (t : ℝ) :
    AnalyticAt ℝ (fun s => trunc N s 0) t := by
  let v := fun i : Fin N => pulse i.val
  let P : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0,hN⟩
  let L := P.comp (ContinuousLinearMap.apply ℝ (Fin N → ℝ) v)
  have hu : AnalyticAt ℝ (fun s : ℝ => s • cut N) t := analyticAt_id.smul analyticAt_const
  have he := (L.analyticAt (NormedSpace.exp (t • cut N))).comp
    (f := fun s : ℝ => NormedSpace.exp (s • cut N))
    ((NormedSpace.exp_analytic (𝕂 := ℝ) (t • cut N)).comp (f := fun s : ℝ => s • cut N) hu)
  simp only [trunc,pad,dite_eq_left hN]
  exact he

def iterateCut (N : ℕ) (v : Profile) : ℕ → Profile
  | 0 => v
  | k+1 => fun j => if j < N then A.op (iterateCut N v k) j else 0

theorem finite_jet (N : ℕ) (hN : 0 < N) (k j : ℕ) :
    iteratedDeriv k (fun s => trunc N s j) 0 = finitePulse A N k j := by
  have d (i : ℕ) (s : ℝ) (m : ℕ) :
      HasDerivAt (fun t => iterateCut N (trunc N t) i m)
        (iterateCut N (trunc N s) (i+1) m) s := by
    induction i generalizing m with
    | zero =>
      by_cases hm : m < N
      · simpa only [iterateCut,ite_eq_left hm] using trunc_deriv N s m hm
      · simpa [iterateCut,hm,trunc,pad] using hasDerivAt_const s (0:ℝ)
    | succ i ih =>
      by_cases hm : m < N
      · have he := row_diff (x := fun t => iterateCut N (trunc N t) i)
          (v := iterateCut N (trunc N s) (i+1)) (j := m) (fun l _ => ih l)
        simpa only [iterateCut,ite_eq_left hm] using he
      · simpa only [iterateCut,ite_eq_right hm] using hasDerivAt_const s (0:ℝ)
  have he : iteratedDeriv k (fun s => trunc N s j) = fun s => iterateCut N (trunc N s) k j := by
    induction k with
    | zero => simp [iterateCut]
    | succ i ih => rw [iteratedDeriv_succ,ih]; exact funext fun t => (d i t j).deriv
  have hi : iterateCut N pulse k = finitePulse A N k := by
    clear he
    induction k with
    | zero => rfl
    | succ i ih => rw [iterateCut,finitePulse,ih]; rfl
  simp only [he,trunc_init N hN,hi]

/-- No Taylor coefficient below order 2N distinguishes an N-shell cut from
the infinite trajectory. At order 2N the difference of derivatives is exact. -/
theorem onset (x : ℝ → Profile) (hx : Solution x) (N : ℕ) (hN : 0 < N) :
    let D := fun k => iteratedDerivWithin k (fun s => x s 0) (Ici 0) 0 -
      iteratedDeriv k (fun s => trunc N s 0) 0
    (∀ k < 2*N, D k = 0) ∧ D (2*N) = (-2:ℝ)^N * 2^(N^2) := by
  dsimp only
  simp only [measured_moments x hx,finite_jet N hN]
  constructor
  · exact fun k hk => gap_zero A N k 0 (by omega)
  · rw [first_echo _ hN]
    clear hN
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ,ih,show (n+1)^2 = n^2 + (n+1) + n by ring,
        pow_add (2:ℝ), pow_add (2:ℝ), pow_succ (-2:ℝ)]
      simp only [A,tangent]
      ring

/-- A stronger weight on the difference of two trajectories controls
the error imported at the first omitted shell. -/
def boundary (u : Profile) : ℕ → ℝ
  | 0 => 0
  | j+1 => ((u j)^2 + 2*u j*u (j+1)) / 4^j

theorem error_balance (u : Profile) (j : ℕ) :
    2 * (u j * A.op u j / 8^j) ≤ boundary u j - boundary u (j+1) := by
  cases j with
  | zero => rw [row0]; simp only [boundary,pow_zero,div_one]; nlinarith [sq_nonneg (u 0)]
  | succ j =>
    rw [rowS,boundary,boundary,show (8:ℝ) = 2*4 by norm_num,mul_pow,
      ← mul_assoc,mul_right_comm (u (j+1)),mul_comm ((2:ℝ)^(j+1)) (4^(j+1)),
      mul_div_mul_right _ _ (by positivity : (2:ℝ)^(j+1) ≠ 0)]
    rw [pow_succ (4:ℝ)]
    field_simp
    nlinarith [sq_nonneg (2*u j + u (j+1))]

def EnergyBound (x : ℝ → Profile) : Prop :=
  ∀ t ≥ 0, ∀ m, ∑ j ∈ Finset.range m, part (x t) j ≤ 1

theorem boundary_bound (x : ℝ → Profile) (h : EnergyBound x) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    -boundary (x t - trunc N t) N ≤ 4 / 2^N := by
  cases N with
  | zero => norm_num [boundary]
  | succ n =>
    have he : part (x t) (n+1) ≤ 1 :=
      (Finset.single_le_sum (f := part (x t)) (fun i _ => by unfold part; positivity)
        (Finset.mem_range.mpr (show n+1 < n+2 by omega))).trans (h t ht (n+2))
    have hx := (div_le_iff₀ (show (0:ℝ) < 2^(n+1) by positivity)).mp he
    let u := x t - trunc (n+1) t
    have hu : u (n+1) = x t (n+1) := by simp [u,trunc,pad]
    rw [boundary,← neg_div]
    apply le_trans (b := (2:ℝ)^(n+1) / 4^n)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      change -((u n)^2 + 2*u n*u (n+1)) ≤ _
      rw [hu]
      nlinarith [sq_nonneg (u n + x t (n+1))]
    · rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,
        show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul,mul_comm n,pow_mul]; norm_num]
      exact le_of_eq (by ring)

/-- Uniform on each bounded time interval for any fixed observed shell.
The inequality controls values even though the high derivatives disagree. -/
theorem cut_error (x : ℝ → Profile) (h : Solution x) (hb : EnergyBound x) (N j : ℕ)
    (hj : j < N) (t : ℝ) (ht : 0 ≤ t) :
    (x t j - trunc N t j)^2 ≤ 8^j * (4 / 2^N * t) := by
  let u := fun s => x s - trunc N s
  let E := fun s => ∑ i ∈ Finset.range N, (u s i)^2 / 8^i
  let R := fun s => ∑ i ∈ Finset.range N, 2 * (u s i * A.op (u s) i / 8^i)
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : HasDerivWithinAt E (R s) (Ici 0) s := by
    unfold E R
    apply HasDerivWithinAt.fun_sum
    intro i hi
    have he : HasDerivWithinAt (fun z => u z i) (A.op (u s) i) (Ici 0) s := by
      simp only [u,map_sub,Pi.sub_apply]
      exact (h.2.2 s hs i).sub (trunc_deriv N s i (Finset.mem_range.mp hi)).hasDerivWithinAt
    convert (he.pow 2).div_const (8^i) using 1
    norm_num
    ring
  let F := fun s => E s - 4 / 2^N * s
  have hf (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt F (R s - 4 / 2^N) (Ici 0) s := by
    simpa [F,Pi.sub_def] using (hd s hs).sub ((hasDerivAt_id' s).const_mul (4 / 2^N)).hasDerivWithinAt
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (hf s hs).continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
    intro s hs
    have hs' := interior_subset hs
    rw [((hf s hs').hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv,sub_nonpos]
    apply (Finset.sum_le_sum (s := Finset.range N) (fun i _ => error_balance (u s) i)).trans
    rw [Finset.sum_range_sub',boundary,zero_sub]
    exact boundary_bound x hb N s hs'
  have h0 : F 0 = 0 := by simp [F,E,u,trunc_init N (by omega),h.1]
  have hle : E t ≤ 4 / 2^N * t := sub_nonpos.mp ((hm (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr ht) ht).trans_eq h0)
  have hs : (u t j)^2 / 8^j ≤ E t := Finset.single_le_sum
    (f := fun i => (u t i)^2 / 8^i) (fun i _ => by positivity) (Finset.mem_range.mpr hj)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 8^j)).mp (hs.trans hle)

theorem cut_limit (x : ℝ → Profile) (h : Solution x) (hb : EnergyBound x)
    (j : ℕ) (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => trunc n t j) atTop (𝓝 (x t j)) := by
  have hl : Tendsto (fun n : ℕ => (4:ℝ) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hr : Tendsto (fun n : ℕ => Real.sqrt (8^j * (4 / 2^n * t))) atTop (𝓝 0) := by
    simpa using ((hl.mul_const t).const_mul ((8:ℝ)^j)).sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hr
  filter_upwards [eventually_gt_atTop j] with n hn
  rw [dist_comm,Real.dist_eq,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cut_error x h hb n j hn t ht)

theorem unique_forward (x y : ℝ → Profile) (hx : Solution x) (hy : Solution y)
    (bx : EnergyBound x) (by' : EnergyBound y) (t : ℝ) (ht : 0 ≤ t) : x t = y t :=
  funext fun j => tendsto_nhds_unique (cut_limit x hx bx j t ht) (cut_limit y hy by' j t ht)
/-- Independent right derivatives at the endpoint can be replaced by
independent ordinary values strictly inside any positive time window. -/
theorem interior_samples {n : ℕ} [NeZero n] {T : ℝ} (ht : 0 < T)
    (v : ℕ → ℝ → Fin n → ℝ)
    (d : ∀ k t, 0 ≤ t → HasDerivWithinAt (v k) (v (k+1) t) (Ici 0) t)
    (hi : LinearIndependent ℝ (fun i : Fin n => v i.val 0)) :
    ∃ s : Fin n → Ioo 0 T, LinearIndependent ℝ (fun i => v 0 (s i)) := by
  classical
  let u := fun t : Ioo 0 T => v 0 t.val
  let S := Submodule.span ℝ (range u)
  have hc : IsClosed (S : Set (Fin n → ℝ)) := S.isClosed_of_finiteDimensional
  have hm (k : ℕ) (t : ℝ) (h0 : 0 ≤ t) (hT : t < T) : v k t ∈ S := by
    induction k generalizing t with
    | zero =>
      have hl := ((d 0 t h0).mono (show Ioi t ⊆ Ici 0 from
        fun z hz => h0.trans (le_of_lt hz))).continuousWithinAt
      apply hc.mem_of_tendsto hl
      filter_upwards [Ioo_mem_nhdsGT hT] with z hz
      exact Submodule.subset_span (mem_range_self (f := u) ⟨z,h0.trans_lt hz.1,hz.2⟩)
    | succ k ih =>
      have hl := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
        ((d k t h0).mono (fun z hz => h0.trans (le_of_lt hz)))
      apply hc.mem_of_tendsto hl
      filter_upwards [Ioo_mem_nhdsGT hT] with z hz
      rw [slope_def_module]
      exact S.smul_mem _ (S.sub_mem (ih z (h0.trans hz.1.le) hz.2) (ih t h0 hT))
  have htop : ⊤ ≤ S := by
    rw [← hi.span_eq_top_of_card_eq_finrank (by simp)]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hm i.val 0 le_rfl ht
  obtain ⟨κ,a,_,he,ha⟩ := exists_linearIndependent' ℝ u
  let b := Module.Basis.mk ha (by rw [he]; exact htop)
  let e := (Pi.basisFun ℝ (Fin n)).indexEquiv b
  exact ⟨a ∘ e,ha.comp e e.injective⟩

/-- One channel, ordinary positive times, no derivatives in the test.
Both sets of delays may be chosen inside an arbitrarily short interval.
The sampled matrix has full rank for any prescribed size. -/
theorem sample_rank (x : ℝ → Profile) (h : Solution x)
    (n : ℕ) [NeZero n] {T : ℝ} (ht : 0 < T) :
    ∃ s t : Fin n → Ioo 0 T,
      LinearIndependent ℝ (fun i j => x ((s i).val + (t j).val) 0) := by
  let v := fun (k : ℕ) (r : ℝ) (j : Fin n) => (A.op^(j.val+k)) (x r) 0
  have hd (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      HasDerivWithinAt (v k) (v (k+1) r) (Ici 0) r := by
    apply hasDerivWithinAt_pi.mpr
    intro j
    simpa only [v,← Nat.add_assoc] using jet_deriv x h (j.val+k) r hr 0
  have hi : LinearIndependent ℝ (fun i : Fin n => v i.val 0) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply hankel_kernel A n (fun j _ => by simp [A,tangent]) (fun j _ => by simp [A,tangent]) c
    intro i
    simpa only [v,h.1,moment,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
      congrFun hc i
  obtain ⟨t,ht'⟩ := interior_samples ht v hd hi
  let w := fun (k : ℕ) (r : ℝ) (j : Fin n) => (A.op^k) (x (r+(t j).val)) 0
  have dw (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      HasDerivWithinAt (w k) (w (k+1) r) (Ici 0) r := by
    apply hasDerivWithinAt_pi.mpr
    intro j
    have hp := (t j).property.1.le
    have hz := (jet_deriv x h k (r+(t j).val) (add_nonneg hr hp) 0).comp r
      ((hasDerivAt_id' r).add_const (t j).val).hasDerivWithinAt
      (show MapsTo (fun z => z+(t j).val) (Ici 0) (Ici 0) from fun _ hz => add_nonneg hz hp)
    simpa only [w,Function.comp_def,mul_one] using hz
  have hw : LinearIndependent ℝ (fun i : Fin n => w i.val 0) := by
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i => v 0 (t i))
    have hb : LinearIndependent ℝ B.row := ht'
    have hh : LinearIndependent ℝ B.col :=
      Matrix.linearIndependent_col_iff_isUnit.mpr (Matrix.linearIndependent_row_iff_isUnit.mp hb)
    change LinearIndependent ℝ (fun i j : Fin n => v 0 (t j) i) at hh
    simpa only [v,w,zero_add,add_zero] using hh
  obtain ⟨s,hs⟩ := interior_samples ht w dw hw
  exact ⟨s,t,by simpa [w] using hs⟩
/-- The sample times and a positive tolerance are fixed before the
approximating model is chosen. The tolerance can depend on the window and target size. -/
theorem robust_samples (x : ℝ → Profile) (h : Solution x)
    (n : ℕ) [NeZero n] {T : ℝ} (ht : 0 < T) :
    ∃ (s t : Fin n → Ioo 0 T) (ε : ℝ), 0 < ε ∧
      ∀ z : Fin n → Fin n → ℝ,
        (∀ i j, |z i j - x ((s i).val + (t j).val) 0| < ε) →
        LinearIndependent ℝ z := by
  obtain ⟨s,t,hi⟩ := sample_rank x h n ht
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hi.eventually
  refine ⟨s,t,ε,hε,fun z hz => hb ?_⟩
  exact (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j =>
    by rw [Real.dist_eq]; exact hz i j

/-- A factorization through linear state coordinates has to grow with
the requested resolution, even if the two factors depend arbitrarily on time. -/
theorem sample_dimension {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (x : ℝ → Profile) (h : Solution x) (n : ℕ) [NeZero n] {T : ℝ} (ht : 0 < T) :
    ∃ (s t : Fin n → Ioo 0 T) (ε : ℝ), 0 < ε ∧
      ∀ (u : Fin n → E) (v : Fin n → E →ₗ[ℝ] ℝ),
        (∀ i j, |v j (u i) - x ((s i).val + (t j).val) 0| < ε) →
        n ≤ Module.finrank ℝ E := by
  obtain ⟨s,t,ε,hε,hi⟩ := robust_samples x h n ht
  refine ⟨s,t,ε,hε,?_⟩
  intro u v he
  have hl : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp (hi (fun i j => v j (u i)) he) c
    ext j
    simpa only [map_sum,map_smul,map_zero,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using
      congrArg (v j) hc
  simpa using hl.fintype_card_le_finrank

end
end Unification.CascadeTime

#print axioms Unification.CascadeTime.row0
#print axioms Unification.CascadeTime.rowS
#print axioms Unification.CascadeTime.local_balance
#print axioms Unification.CascadeTime.dissipates
#print axioms Unification.CascadeTime.trunc_init
#print axioms Unification.CascadeTime.trunc_deriv
#print axioms Unification.CascadeTime.trunc_energy
#print axioms Unification.CascadeTime.trunc_bound
#print axioms Unification.CascadeTime.compact_limit
#print axioms Unification.CascadeTime.row_bound
#print axioms Unification.CascadeTime.row_diff
#print axioms Unification.CascadeTime.slope_error
#print axioms Unification.CascadeTime.row_cont
#print axioms Unification.CascadeTime.exists_solution
#print axioms Unification.CascadeTime.jet_deriv
#print axioms Unification.CascadeTime.jet
#print axioms Unification.CascadeTime.measured_moments
#print axioms Unification.CascadeTime.recover_bound
#print axioms Unification.CascadeTime.reach_growth
#print axioms Unification.CascadeTime.no_taylor_bound
#print axioms Unification.CascadeTime.zero_radius
#print axioms Unification.CascadeTime.no_analytic_extension
#print axioms Unification.CascadeTime.infinite_time
#print axioms Unification.CascadeTime.finite_analytic
#print axioms Unification.CascadeTime.finite_jet
#print axioms Unification.CascadeTime.onset
#print axioms Unification.CascadeTime.error_balance
#print axioms Unification.CascadeTime.boundary_bound
#print axioms Unification.CascadeTime.cut_error
#print axioms Unification.CascadeTime.cut_limit
#print axioms Unification.CascadeTime.unique_forward
#print axioms Unification.CascadeTime.interior_samples
#print axioms Unification.CascadeTime.sample_rank
#print axioms Unification.CascadeTime.robust_samples
#print axioms Unification.CascadeTime.sample_dimension
