import Unification.KineticExchange
import Mathlib.Analysis.Fourier.AddCircle

/-!
# One continuum shear model has infinitely many observable directions

A constant-rate exchange operator averages over one fixed circle of
velocity labels. Streaming uses their cosine. Even the mean for a
uniform preparation generates arbitrarily many independent traces
by time differentiation, for every nonzero streaming speed.
-/
namespace Unification.ContinuumShear
open Complex MeasureTheory AddCircle
noncomputable section

abbrev Angle := AddCircle (1:ℝ)
abbrev State := C(Angle, ℂ)

def mean : State →L[ℂ] ℂ :=
  LinearMap.mkContinuous ({
    toFun := fun h : State => ∫ x, h x ∂haarAddCircle
    map_add' := by
      intro h k
      exact integral_add (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := by
      intro c h
      exact integral_smul c (fun x => h x)
    } : State →ₗ[ℂ] ℂ) 1 (by
      intro h
      change ‖∫ x, h x ∂haarAddCircle‖ ≤ 1 * ‖h‖
      simpa using norm_integral_le_of_norm_le_const (μ := (haarAddCircle : Measure Angle))
        (f := fun x => h x) (Filter.Eventually.of_forall (fun x => h.norm_coe_le_norm x)))

/-- Real cosine of order n in the complex amplitude space. -/
def wave (n : ℕ) : State :=
  (2⁻¹:ℂ) • (fourier (n:ℤ) + fourier (-(n:ℤ)))

theorem mean_mode (n : ℤ) :
    mean (fourier n) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  change (∫ x : Angle, fourier n x ∂haarAddCircle) = _
  simpa [fourierCoeff,Pi.single_apply,eq_comm] using h

theorem mean_wave (n : ℕ) :
    mean (wave n) = if n = 0 then 1 else 0 := by
  rw [wave,map_smul,map_add,mean_mode,mean_mode]
  by_cases hn : n = 0 <;> simp [hn]
  norm_num

theorem wave_zero : wave 0 = 1 := by
  ext x : 1
  simp [wave]
  ring

theorem wave_step (n : ℕ) :
    wave 1 * wave (n+1) = (2⁻¹:ℂ) • (wave (n+2) + wave n) := by
  ext x : 1
  simp only [wave,ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have p : (n:ℤ) + 2 = 1 + (n+1) := by omega
  have q : -((n:ℤ)+2) = -1 + -(n+1) := by omega
  have a : (fourier (n:ℤ)) x = fourier (-1) x * fourier ((n:ℤ)+1) x := by
    rw [← fourier_add, show (-1:ℤ)+(n+1) = n by omega]
  have b : fourier (-(n:ℤ)) x = fourier 1 x * fourier (-((n:ℤ)+1)) x := by
    rw [← fourier_add, show (1:ℤ)+-(n+1) = -(n:ℤ) by omega]
  rw [q,p,fourier_add (m := 1),fourier_add (m := -1),a,b]
  ring

/-- Streaming by the cosine velocity plus relaxation to the angular mean. -/
def gen (d r : ℝ) : State →L[ℂ] State :=
  (-I*d) • (ContinuousLinearMap.mul ℂ State (wave 1)) +
    (r:ℂ) • (mean.smulRight (wave 0) - ContinuousLinearMap.id ℂ State)

def evolve {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (a : A) (t : ℝ) :=
  NormedSpace.exp (t • a)

theorem evolve_zero {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : A) :
    evolve a 0 = 1 := by simp [evolve]

def realGen (d r : ℝ) : State →L[ℝ] State := (gen d r).restrictScalars ℝ

def flow (d r t : ℝ) : State →L[ℝ] State := evolve (realGen d r) t

def probe (d r : ℝ) (h : State) (t : ℝ) := mean (flow d r t h)

theorem action (d r : ℝ) (h : State) :
    gen d r h = (-I*d) • (wave 1 * h) + (r:ℂ) • (mean h • wave 0 - h) := rfl

theorem start (d r : ℝ) : gen d r (wave 0) = (-I*d) • wave 1 := by
  rw [action,mean_wave,wave_zero]
  simp

theorem step (d r : ℝ) (n : ℕ) :
    gen d r (wave (n+1)) =
      (-I*d/2) • (wave (n+2) + wave n) - (r:ℂ) • wave (n+1) := by
  rw [action,mean_wave,wave_step,smul_smul,← div_eq_mul_inv]
  have hz : (0:ℂ) • wave 0 = 0 := by ext x : 1; simp
  rw [ite_eq_right (by omega : n+1 ≠ 0),hz,zero_sub,smul_neg,sub_eq_add_neg]

theorem solves (d r t : ℝ) (h : State) :
    HasDerivAt (fun s => flow d r s h) (gen d r (flow d r t h)) t := by
  have a := (hasDerivAt_exp_smul_const' (realGen d r) t).clm_apply (hasDerivAt_const t h)
  simp only [map_zero,add_zero] at a
  exact a

theorem response (d r t : ℝ) (h : State) :
    HasDerivAt (probe d r h) (probe d r (gen d r h) t) t := by
  have a := (hasDerivAt_exp_smul_const (realGen d r) t).clm_apply (hasDerivAt_const t h)
  simp only [map_zero,add_zero] at a
  exact (mean.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t a

def jets (d r : ℝ) (h : State) : ℕ → ℂ :=
  fun k => mean ((gen d r ^ k) h)

theorem jet_eq (d r : ℝ) (h : State) (k : ℕ) :
    iteratedDeriv k (probe d r h) 0 = jets d r h k := by
  have e : iteratedDeriv k (probe d r h) = probe d r ((gen d r ^ k) h) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ,ih,pow_succ']
      exact funext fun t => (response d r t _).deriv
  rw [e]
  simp [jets,probe,flow,evolve_zero]

theorem first_response (d r : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    jets d r (wave n) k = if k = n then (-I*d/2)^k else 0 := by
  induction k generalizing n with
  | zero => simpa [jets,eq_comm] using mean_wave n
  | succ k ih =>
    obtain _|n := n
    · omega
    have e : jets d r (wave (n+1)) (k+1) =
        (-I*d/2) * (jets d r (wave (n+2)) k + jets d r (wave n) k) -
          r * jets d r (wave (n+1)) k := by
      simp only [jets,pow_succ,mul_apply_eq_comp,step,map_sub,map_add,map_smul,
        smul_eq_mul]
    rw [e,ih (show k ≤ n+2 by omega),ih (show k ≤ n by omega),ih (show k ≤ n+1 by omega),
      ite_eq_right (by omega : k ≠ n+2),ite_eq_right (by omega : k ≠ n+1)]
    simp only [Nat.succ.injEq]
    split <;> ring

/-- Distinct hidden velocity harmonics produce independent time data even
though the observation is a single complex Fourier amplitude. -/
theorem independent {d : ℝ} (hd : d ≠ 0) (r : ℝ) :
    LinearIndependent ℂ (fun n : ℕ => jets d r (wave n)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  let a := s.filter (fun j => g j ≠ 0)
  have ha : a.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hgi⟩⟩
  let m := a.min' ha
  obtain ⟨hm,hgm⟩ := Finset.mem_filter.mp (a.min'_mem ha)
  have e := congrFun hg m
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  rw [Finset.sum_eq_single_of_mem m hm] at e
  · rw [first_response d r (le_refl m),ite_eq_left rfl] at e
    have hz : (-I*d/2:ℂ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hd))
        (by norm_num)
    exact mul_ne_zero hgm (pow_ne_zero m hz) e
  · intro j hj hjm
    by_cases hjg : g j = 0
    · rw [hjg,zero_mul]
    have hle : m ≤ j := a.min'_le j (Finset.mem_filter.mpr ⟨hj,hjg⟩)
    rw [first_response d r hle,ite_eq_right (Ne.symm hjm),mul_zero]

/-- Every finite-dimensional constant-coefficient linear model has
a finite-dimensional shift-closed space of scalar derivative sequences.
Even the single initially uniform wave violates this condition. -/
theorem infinite_record {d : ℝ} (hd : d ≠ 0) (r : ℝ)
    (S : Submodule ℂ (ℕ → ℂ))
    (shift : ∀ f ∈ S, (fun k => f (k+1)) ∈ S)
    (h0 : (fun k => iteratedDeriv k (probe d r (wave 0)) 0) ∈ S) :
    ¬ Module.Finite ℂ S := by
  simp only [jet_eq] at h0
  have hshift (h : State) (hS : jets d r h ∈ S) : jets d r (gen d r h) ∈ S := by
    have e : jets d r (gen d r h) = fun k => jets d r h (k+1) := by
      funext k
      rw [jets,jets,pow_succ]
      rfl
    rw [e]
    exact shift _ hS
  have hd' : -I*d ≠ (0:ℂ) :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hd)
  have scale (a : ℂ) (h : State) : jets d r (a • h) = a • jets d r h := by
    ext k : 1
    simp [jets]
  have all (n : ℕ) : jets d r (wave n) ∈ S := by
    induction n using Nat.twoStepInduction with
    | zero => exact h0
    | one =>
      have u := hshift (wave 0) h0
      rw [start,scale] at u
      simpa only [inv_smul_smul₀ hd'] using S.smul_mem (-I*d)⁻¹ u
    | more n hn hn' =>
      have u := hshift _ hn'
      have e : jets d r (gen d r (wave (n+1))) =
          (-I*d/2) • (jets d r (wave (n+2)) + jets d r (wave n)) -
            (r:ℂ) • jets d r (wave (n+1)) := by
        ext k : 1
        simp [jets,step,mul_add]
      rw [e] at u
      have hp := S.add_mem u (S.smul_mem (r:ℂ) hn')
      rw [sub_add_cancel] at hp
      have hq := S.smul_mem (-I*d/2)⁻¹ hp
      rw [inv_smul_smul₀ (div_ne_zero hd' (by norm_num))] at hq
      simpa only [add_sub_cancel_right] using S.sub_mem hq hn
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ => (⟨_,all n⟩ : S)) :=
    LinearIndependent.of_comp S.subtype (independent hd r)
  have := hli.finite
  exact not_finite ℕ

/-- An explicit finite realization would give such a shift-closed space.
This excludes matching even the derivatives at the initial instant. -/
theorem no_finite_realization {d : ℝ} (hd : d ≠ 0) (r : ℝ)
    {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (A : E →ₗ[ℂ] E) (b : E) (c : E →ₗ[ℂ] ℂ) :
    ¬ ∀ k : ℕ, iteratedDeriv k (probe d r (wave 0)) 0 = c ((A ^ k) b) := by
  intro he
  let L : E →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun x k => c ((A ^ k) x)
    map_add' := by intro x y; ext k : 1; simp
    map_smul' := by intro a x; ext k : 1; simp }
  have hs : ∀ f ∈ LinearMap.range L, (fun k => f (k+1)) ∈ LinearMap.range L := by
    rintro _ ⟨x,rfl⟩
    refine ⟨A x,?_⟩
    funext k
    change c ((A ^ k) (A x)) = c ((A ^ (k+1)) x)
    rw [pow_succ]
    rfl
  exact infinite_record hd r (LinearMap.range L) hs ⟨b,funext fun k => (he k).symm⟩
    (by infer_instance)

end
end Unification.ContinuumShear

#print axioms Unification.ContinuumShear.mean_mode
#print axioms Unification.ContinuumShear.mean_wave
#print axioms Unification.ContinuumShear.wave_zero
#print axioms Unification.ContinuumShear.wave_step
#print axioms Unification.ContinuumShear.evolve_zero
#print axioms Unification.ContinuumShear.action
#print axioms Unification.ContinuumShear.start
#print axioms Unification.ContinuumShear.step
#print axioms Unification.ContinuumShear.solves
#print axioms Unification.ContinuumShear.response
#print axioms Unification.ContinuumShear.jet_eq
#print axioms Unification.ContinuumShear.first_response
#print axioms Unification.ContinuumShear.independent
#print axioms Unification.ContinuumShear.infinite_record
#print axioms Unification.ContinuumShear.no_finite_realization
