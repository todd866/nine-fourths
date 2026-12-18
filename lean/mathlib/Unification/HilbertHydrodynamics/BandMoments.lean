import Unification.HilbertHydrodynamics.BandIntegral
import Unification.HilbertHydrodynamics.BandQuadrature
import Unification.HilbertHydrodynamics.BandCollision

/-!
# Transport from the prime occupation spectrum

At cutoff N = r^m use all occupations labelled by the integers in (N,rN].
Weight energy by the reciprocal label. One tick of the r clock translates
the phase packets exactly. For each fixed pair their energy Gram entry
converges to the Kronecker delta in units of log r.
-/

noncomputable section
namespace HilbertSpine.Band
open Filter Topology Observation Bath Unification.Primes

def sites (r : Nat.Primes) (m : ℕ) := Finset.range ((r.val - 1) * r.val ^ m)

def label (r : Nat.Primes) (m j : ℕ) : ℕ+ := ⟨r.val ^ m + j + 1, Nat.succ_pos _⟩

def size (r : Nat.Primes) (m j : ℕ) : ℝ := (r.val : ℝ)^m + j + 1

def level (r : Nat.Primes) (m j : ℕ) :=
  gasEnergy (primeFactorization (label r m j))

theorem level_eq (r : Nat.Primes) (m j : ℕ) : level r m j = Real.log (size r m j) := by
  rw [level, gasEnergy_factorization]
  change Real.log (((r.val^m + j + 1 : ℕ) : ℝ)) = _
  simp [size]

theorem size_gt (r : Nat.Primes) (m j : ℕ) : 1 < size r m j := by
  have hr : (0:ℝ) < r.val := by exact_mod_cast r.property.pos
  unfold size
  exact lt_add_of_pos_left _ (by positivity)

theorem level_pos (r : Nat.Primes) (m j : ℕ) : 0 < level r m j := by
  rw [level_eq]
  exact Real.log_pos (size_gt r m j)

def H (r : Nat.Primes) (m : ℕ) := ∑ j ∈ sites r m, (size r m j)⁻¹

theorem H_pos (r : Nat.Primes) (m : ℕ) : 0 < H r m := by
  apply Finset.sum_pos
  · exact fun j _ => inv_pos.mpr (zero_lt_one.trans (size_gt r m j))
  · exact ⟨0, Finset.mem_range.mpr (Nat.mul_pos (Nat.sub_pos_of_lt r.property.one_lt)
      (pow_pos r.property.pos _))⟩

def band (r : Nat.Primes) (m : ℕ) : Frame where
  sites := sites r m
  μ j := (size r m j)⁻¹ / H r m
  positive j := div_pos (inv_pos.mpr (zero_lt_one.trans (size_gt r m j))) (H_pos r m)
  total := by rw [← Finset.sum_div]; exact div_self (H_pos r m).ne'
  phase j := rotor (period r) (level r m j)
  unit _ := rotor_norm _ _

/-- The carrier at the lower band edge is exactly one. -/
theorem phase_label (r : Nat.Primes) (m j : ℕ) :
    (band r m).phase j = wave r (1 + ((j : ℝ) + 1) / (r.val:ℝ)^m) := by
  have hp : (0:ℝ) < r.val := by exact_mod_cast r.property.pos
  have hn := pow_pos hp m
  change rotor _ (level _ _ _) = _
  rw [level_eq]
  change wave r (size r m j) = _
  have eq : size r m j = (r.val:ℝ)^m * (1 + ((j : ℝ) + 1) / (r.val:ℝ)^m) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hn.ne']
    unfold size
    ring
  rw [eq, wave_mul r hn (by positivity), wave_scale, one_mul]

theorem raw_moment (r : Nat.Primes) (m : ℕ) (k : ℤ) :
    bandSum r (r.val^m) (integrand r k) =
      ∑ j ∈ sites r m, ((size r m j : ℝ) : ℂ)⁻¹ * (band r m).phase j ^ k := by
  unfold bandSum sites
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [integrand, phase_label, Nat.cast_pow]
  have hn : (r.val:ℂ)^m ≠ 0 := pow_ne_zero m (by exact_mod_cast r.property.pos.ne')
  have eq : ((1 + ((j : ℝ) + 1) / (r.val:ℝ)^m : ℝ) : ℂ) * (r.val:ℂ)^m =
      (size r m j : ℂ) := by
    unfold size
    push_cast
    field_simp
    ring
  rw [div_div, eq, inv_mul_eq_div]

theorem raw_limit (r : Nat.Primes) (k : ℤ) :
    Tendsto (fun m : ℕ => bandSum r (r.val ^ m) (integrand r k)) atTop
      (𝓝 (if k = 0 then (modeEnergy r : ℂ) else 0)) := by
  rw [← mellin]
  exact (quadrature r (integrand_continuous r k)).comp
    (tendsto_pow_atTop_atTop_of_one_lt r.property.one_lt)

theorem mass_limit (r : Nat.Primes) :
    Tendsto (fun m => (H r m : ℂ)) atTop (𝓝 (modeEnergy r : ℂ)) := by
  simpa only [raw_moment, zpow_zero, mul_one, H, Complex.ofReal_sum, Complex.ofReal_inv,
    ite_true] using raw_limit r 0

theorem moments (r : Nat.Primes) (k : ℤ) :
    Tendsto (fun m => moment (band r m) k) atTop (𝓝 (if k = 0 then 1 else 0)) := by
  have h := (raw_limit r k).div (mass_limit r) (Complex.ofReal_ne_zero.mpr (modeEnergy_pos r).ne')
  have norm : (if k = 0 then (modeEnergy r : ℂ) else 0) / (modeEnergy r : ℂ) =
      if k = 0 then 1 else 0 := by
    split
    · exact div_self (Complex.ofReal_ne_zero.mpr (modeEnergy_pos r).ne')
    · exact zero_div _
  rw [norm] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  change bandSum r (r.val ^ m) (integrand r k) / (H r m : ℂ) = moment (band r m) k
  rw [raw_moment, Finset.sum_div]
  unfold moment mean
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((((size r m j)⁻¹ / H r m : ℝ) : ℂ)) * (band r m).phase j ^ k
  rw [Complex.ofReal_div, Complex.ofReal_inv, div_mul_eq_mul_div]

end HilbertSpine.Band

#print axioms HilbertSpine.Band.level_eq
#print axioms HilbertSpine.Band.size_gt
#print axioms HilbertSpine.Band.level_pos
#print axioms HilbertSpine.Band.H_pos
#print axioms HilbertSpine.Band.phase_label
#print axioms HilbertSpine.Band.raw_moment
#print axioms HilbertSpine.Band.raw_limit
#print axioms HilbertSpine.Band.mass_limit
#print axioms HilbertSpine.Band.moments
