import Unification.RegistrationSpine.MemoryBoundary

/-!
# Exact signal threshold for immediate protection after disconnection

Compare a global driven minimum to the undriven energy ceiling. This
criterion tests a specified preparation. Motion and eventual loss of a
sign in a particular environment are separate questions.
-/
namespace Unification.RegistrationSpine.MemoryThreshold
open PhaseMemory MemorySelection MemoryBoundary CommitInformation Real
noncomputable section
variable {q a h η : ℝ} {x : State} {b : Bool}

theorem strict_comparison (best : Best b q η x) (hi : q < 1)
    (ha : (1+q)*a = 3*q-1) (unit : a^2+h^2 = 1)
    (ne : a*(2-q)*η ≠ 2*(1+q)*(1-q)*h) :
    energy q x - 4 < η*(orient b x-h) := by
  obtain ⟨w,e⟩ := on_edge b hi ha unit
  have o : orient b (edge b q a h) = h := oriented_point ..
  by_contra! ge
  apply ne
  apply edge_best (b := b) hi unit
  refine ⟨w,fun y hy => le_trans ?_ (best.2 y hy)⟩
  rw [e,o]
  linarith

theorem classification (best : Best b q η x) (pos : 0 < η) (lo : 0 < q) (hi : q < 1)
    (ha : (1+q)*a = 3*q-1) (pa : 0 ≤ a) (ph : 0 < h) (unit : a^2+h^2 = 1) :
    (energy q x < 4 ↔ a*(2-q)*η < 2*(1+q)*(1-q)*h) ∧
    (4 < energy q x ↔ 2*(1+q)*(1-q)*h < a*(2-q)*η) := by
  obtain ⟨w,e⟩ := on_edge b hi ha unit
  have o : orient b (edge b q a h) = h := oriented_point ..
  have c := best.2 _ w
  rw [e,o] at c
  have cap : energy q x - 4 ≤ η*(orient b x-h) := by linarith
  have m : 0 < (1+q)*(1-q) := mul_pos (by linarith) (by linarith)
  have v : 0 < 2-q := by linarith
  have av := mul_nonneg pa v.le
  have bound : 2*(1+q)*(1-q)*h*(orient b x-h) + (1+q)*(1-q)*(orient b x-h)^2 ≤
      a*(2-q)*(energy q x-4) := by
    linarith [mul_le_mul_of_nonneg_left (tangent b best.1 unit) m.le,
      mul_le_mul_of_nonneg_left (support best.1 ha) pa]
  have gap := mul_nonneg m.le (sq_nonneg (orient b x-h))
  have sign : 0 ≤ (a*(2-q)*η - 2*(1+q)*(1-q)*h)*(orient b x-h) := by
    linarith [mul_le_mul_of_nonneg_left cap av]
  have p : 0 < 2*(1+q)*(1-q)*h := by
    linarith [mul_pos m ph]
  rcases lt_trichotomy (a*(2-q)*η) (2*(1+q)*(1-q)*h) with small | same | large
  · have d : orient b x-h ≤ 0 := by
      by_contra! gt
      exact sign.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr small) gt)
    have sc := strict_comparison best hi ha unit small.ne
    have low : energy q x < 4 := by linarith [mul_nonpos_of_nonneg_of_nonpos pos.le d]
    exact ⟨iff_of_true low small,iff_of_false low.not_gt small.not_gt⟩
  · have z : orient b x-h = 0 := by
      by_contra ne
      have gt := mul_pos m (sq_pos_of_ne_zero ne)
      have j := mul_le_mul_of_nonneg_left cap av
      linarith [congrArg (fun t => t * (orient b x-h)) same]
    rw [z] at bound cap
    have avp : 0 < a*(2-q) := pos_of_mul_pos_left (p.trans_eq same.symm) pos.le
    have eq : energy q x = 4 := by
      by_contra ne
      have neg : energy q x - 4 < 0 := by exact sub_neg.mpr (lt_of_le_of_ne (by linarith) ne)
      linarith [mul_neg_of_pos_of_neg avp neg]
    simp [eq,same]
  have d : 0 < orient b x-h := by
    by_contra! le
    have sc := strict_comparison best hi ha unit large.ne'
    have j := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr large.le) le
    have avp : 0 < a*(2-q) := pos_of_mul_pos_left (p.trans large) pos.le
    linarith [mul_lt_mul_of_pos_left sc avp]
  have upper : 4 < energy q x := by
    by_contra! le
    linarith [mul_pos p d,mul_nonpos_of_nonneg_of_nonpos av (sub_nonpos.mpr le)]
  exact ⟨iff_of_false upper.not_gt large.not_gt,iff_of_true upper large⟩

theorem low_fraction (best : Best b q η x) (pos : 0 < η) (lo : q < 1/3) :
    energy q x < 4 := by
  have u : (0:ℝ)^2+1^2 = 1 := by norm_num
  have v : (4/5:ℝ)^2+(-3/5)^2 = 1 := by norm_num
  have c := best.2 _ (valid_point b u v)
  rw [point_energy b _ _ _ _ _ u,oriented_point] at c
  have bound : orient b x ≤ 1 := by
    have j := best.1.1
    rw [Complex.normSq_apply] at j
    cases b <;> simp [orient,side] <;> nlinarith [sq_nonneg x.1.re]
  linarith [mul_le_of_le_one_right pos.le bound]

def cut (q : ℝ) := (3*q-1)/(1+q)
def margin (q g : ℝ) :=
  2*(1+q)*(1-q)*sqrt (1-cut q ^ 2) - cut q*(2-q)*(4*g*q)

/-- Positive margin is the exact test for the strict sublevel.
At zero margin every optimum has undriven energy exactly four. -/
theorem release {m : ℂ} {g : ℝ} (lo : 0 < Complex.normSq m) (hi : Complex.normSq m < 1)
    (pos : 0 < g) (valid : Valid x)
    (opt : ∀ y, Valid y → drive m (encode m b) g x ≤ drive m (encode m b) g y) :
    (energy (Complex.normSq m) x < 4 ↔ 0 < margin (Complex.normSq m) g) ∧
    (4 < energy (Complex.normSq m) x ↔ margin (Complex.normSq m) g < 0) := by
  let q := Complex.normSq m
  have best : Best b q (4*g*q) x := by
    refine ⟨valid,fun y hy => ?_⟩
    simpa only [interference] using opt y hy
  have p : 0 < 4*g*q := mul_pos (by positivity) lo
  change 0 < q at lo
  change q < 1 at hi
  have u : 0 < 1+q := by linarith
  have v : 0 < 2-q := by linarith
  rcases lt_or_ge q (1/3) with low | high
  · have e := low_fraction best p low
    have j : cut q < 0 := div_neg_of_neg_of_pos (by linarith) u
    have r : 0 < margin q g :=
      sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos j v) p)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sqrt_nonneg _)))
    exact ⟨iff_of_true e r,iff_of_false e.not_gt r.not_gt⟩
  have ha : (1+q)*cut q = 3*q-1 := mul_div_cancel₀ _ u.ne'
  have pa : 0 ≤ cut q := div_nonneg (by linarith) u.le
  have lt : cut q < 1 := (div_lt_iff₀ u).mpr (by linarith)
  have hp : 0 < 1-cut q ^ 2 := by nlinarith
  have unit : cut q ^ 2 + (sqrt (1-cut q ^ 2))^2 = 1 := by rw [sq_sqrt hp.le]; ring
  simpa only [margin,sub_pos,sub_neg] using classification best p lo hi ha pa (sqrt_pos.mpr hp) unit

open AlignmentArrow AlignmentPotential PrimeCapture CommonReceiver

/-- For any fixed positive signal coupling there are arbitrarily large
labels where the selected sign lies above the protective ceiling. -/
theorem overdrive {k : ℕ} (p : Fin (k+1) → Nat.Primes) {i j l : Fin (k+1)}
    (ij : p i ≠ p j) (il : p i ≠ p l) (jl : p j ≠ p l)
    {g : ℝ} (pos : 0 < g) (L : ℝ) :
    ∃ s > L, let m := mean (wave (phases p s))
             0 < Complex.normSq m ∧ Complex.normSq m < 1 ∧
             ∀ bit : Bool, ∀ y, Valid y →
               (∀ z, Valid z → drive m (encode m bit) g y ≤ drive m (encode m bit) g z) →
               readBit y = bit ∧ 4 < PhaseMemory.energy (Complex.normSq m) y := by
  have ct : ContinuousAt (fun t => margin t g) 1 := by
    unfold margin cut
    fun_prop (disch := norm_num)
  obtain ⟨δ,d,near⟩ := Metric.continuousAt_iff.mp ct (4*g) (by positivity)
  obtain ⟨s,hs,z⟩ := threshold p (a := max 0 (1-δ)) (by simp [d]) (max 0 L)
  have n : 0 < (↑(k+1:ℕ) : ℝ) := by positivity
  have v := no_exact (by omega) p (ne_of_gt ((le_max_left 0 L).trans_lt hs)) ij il jl
  let m := mean (wave (phases p s))
  have e : received (phases p s) = (↑(k+1:ℕ) : ℝ) * Complex.normSq m := rfl
  rw [e] at z v
  have w := (mul_lt_mul_iff_right₀ n).mp z
  have lo := (le_max_left _ _).trans_lt w
  have hi : Complex.normSq m < 1 := (mul_lt_mul_iff_right₀ n).mp (by rw [mul_one]; exact v)
  have diff : dist (Complex.normSq m) 1 < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hi)]
    linarith [le_max_right (0:ℝ) (1-δ)]
  have close := near diff
  have lim : margin 1 g = -(4*g) := by norm_num [margin,cut]
  change dist (margin (Complex.normSq m) g) (margin 1 g) < 4*g at close
  rw [lim,Real.dist_eq] at close
  have neg : margin (Complex.normSq m) g < 0 := by linarith [(abs_lt.mp close).2]
  refine ⟨s,(le_max_right _ _).trans_lt hs,lo,hi,?_⟩
  intro bit y valid opt
  have sy := (select bit valid lo hi pos (opt _ (well_valid lo.le hi.le bit))).1
  refine ⟨?_,(release lo hi pos valid opt).2.mpr neg⟩
  cases bit
  · have hz : side y < 0 := neg_pos.mp sy
    simp [readBit,hz.not_gt]
  · have hz : 0 < side y := sy
    simp [readBit,hz]

end
end Unification.RegistrationSpine.MemoryThreshold
#print axioms Unification.RegistrationSpine.MemoryThreshold.strict_comparison
#print axioms Unification.RegistrationSpine.MemoryThreshold.classification
#print axioms Unification.RegistrationSpine.MemoryThreshold.low_fraction
#print axioms Unification.RegistrationSpine.MemoryThreshold.release
#print axioms Unification.RegistrationSpine.MemoryThreshold.overdrive
