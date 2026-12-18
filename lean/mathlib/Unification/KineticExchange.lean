import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A colliding gas with arbitrarily delayed information in its shear velocity

Each longitudinal stream has two transverse signs. A pair exchanges
its transverse signs at a uniform rate. This conserves momentum and
kinetic energy but also conserves each stream total in a collision.
The spatial harmonic sector with constant stream totals has a linear
amplitude equation. We use the matrix exponential to solve it globally.
-/
namespace Unification.KineticExchange
open Complex Filter Set Topology
noncomputable section

abbrev Slot (n : ℕ) := Fin (n+1)
abbrev State (n : ℕ) := Slot n → ℂ

variable {n : ℕ}

def speed (j : Slot n) : ℝ := (j.val:ℝ) - (n:ℝ)/2
def size (n : ℕ) : ℝ := n+1
def moment (k : ℕ) (h : State n) := ∑ j, (speed j : ℂ)^k * h j
def avg (h : State n) := moment 0 h / (size n : ℂ)
def seed (n : ℕ) : State n := fun j =>
  (((-1:ℤ)^(n-j.val) * (n.choose j.val:ℤ) : ℤ) : ℂ)

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem zeroth (h : State n) : moment 0 h = ∑ j, h j := by simp [moment]

theorem avg_sum (h : State n) : avg h * (size n : ℂ) = ∑ j, h j := by
  rw [avg,zeroth,div_mul_cancel₀ _ (ofReal_ne_zero.mpr (size_pos n).ne')]

/-- Alternating binomial populations annihilate every lower power and
give exactly n factorial on the first surviving one. -/
theorem seed_moment (n k : ℕ) (hk : k ≤ n) :
    moment k (seed n) = if k = n then (n.factorial:ℂ) else 0 := by
  have he : moment k (seed n) =
      (fwdDiff (1:ℂ))^[n] (fun x : ℂ => x^k) (-(n:ℂ)/2) := by
    rw [fwdDiff_iter_eq_sum_shift]
    unfold moment seed
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [zsmul_eq_mul,nsmul_eq_mul,mul_one,speed,ofReal_sub,ofReal_natCast,
      ofReal_div,ofReal_ofNat]
    rw [show -(n:ℂ)/2 + j.val = j.val - (n:ℂ)/2 by ring,mul_comm]
  rw [he]
  rcases hk.eq_or_lt with heq | hlt
  · subst k
    rw [fwdDiff_iter_eq_factorial]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt hlt,ite_eq_right hlt.ne]
    rfl

theorem centered (n : ℕ) : ∑ j : Slot n, speed j = 0 := by
  unfold speed
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : (∑ j : Fin (n+1), (j.val:ℝ)) * 2 = (n:ℝ)*(n+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)),← Nat.cast_sum]
    have hn := Finset.sum_range_id_mul_two (n+1)
    simp only [Nat.add_sub_cancel] at hn
    rw [mul_comm (n:ℝ)]
    exact_mod_cast hn
  push_cast
  linarith

/-- d sets the transport speed and r the collision rate. -/
def rhs (d r : ℝ) (h : State n) : State n := fun j =>
  (-I*d) * speed j * h j + r * (avg h - h j)

def gen (n : ℕ) (d r : ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap ({
    toFun := rhs d r
    map_add' := by
      intro f g
      have he : avg (f+g) = avg f + avg g := by
        simp only [avg,zeroth,Pi.add_apply,Finset.sum_add_distrib,add_div]
      ext j : 1
      simp only [rhs,he,Pi.add_apply]
      ring
    map_smul' := by
      intro c f
      have he : avg (c • f) = (c:ℂ) * avg f := by
        simp only [avg,zeroth,Pi.smul_apply,real_smul,← Finset.mul_sum]
        ring
      ext j : 1
      simp only [rhs,he,Pi.smul_apply,real_smul,RingHom.id_apply]
      ring } : State n →ₗ[ℝ] State n)

def flow (d r : ℝ) (h : State n) (t : ℝ) : State n :=
  NormedSpace.exp (t • gen n d r) h

theorem initial (d r : ℝ) (h : State n) : flow d r h 0 = h := by
  unfold flow
  have he : (0:ℝ) • gen n d r = 0 := zero_smul ℝ (gen n d r)
  rw [he,NormedSpace.exp_zero]
  rfl

theorem solves (d r : ℝ) (h : State n) (t : ℝ) :
    HasDerivAt (flow d r h) (rhs d r (flow d r h t)) t := by
  have hh := (hasDerivAt_exp_smul_const' (gen n d r) t).clm_apply (hasDerivAt_const t h)
  simp only [map_zero,add_zero] at hh
  exact hh

theorem component (d r : ℝ) (h : State n) (t : ℝ) (j : Slot n) :
    HasDerivAt (fun s => flow d r h s j) (rhs d r (flow d r h t) j) t := by
  let P : State n →L[ℝ] ℂ := ContinuousLinearMap.proj j
  exact P.hasFDerivAt.comp_hasDerivAt t (solves d r h t)

theorem moment_deriv (d r : ℝ) (h : State n) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => moment k (flow d r h s)) (moment k (rhs d r (flow d r h t))) t := by
  unfold moment
  exact HasDerivAt.fun_sum fun j _ => (component d r h t j).const_mul _

theorem hierarchy (d r : ℝ) (h : State n) (k : ℕ) :
    moment k (rhs d r h) = (-I*d) * moment (k+1) h +
      r * ((∑ j : Slot n, (speed j:ℂ)^k) * avg h - moment k h) := by
  unfold moment rhs
  rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem moment_jet (d r : ℝ) (h : State n) (k l : ℕ) :
    iteratedDeriv l (fun t => moment k (flow d r h t)) 0 =
      moment k ((gen n d r ^ l) h) := by
  have hd (m : ℕ) (t : ℝ) : HasDerivAt (fun s => (gen n d r ^ m) (flow d r h s))
      ((gen n d r ^ (m+1)) (flow d r h t)) t := by
    rw [pow_succ]
    exact (gen n d r ^ m).hasFDerivAt.comp_hasDerivAt t (solves d r h t)
  have e : iteratedDeriv l (fun t => moment k (flow d r h t)) =
      fun t => moment k ((gen n d r ^ l) (flow d r h t)) := by
    induction l with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ,ih]
      ext t : 1
      apply HasDerivAt.deriv
      unfold moment
      apply HasDerivAt.fun_sum
      intro j _
      let P : State n →L[ℝ] ℂ := ContinuousLinearMap.proj j
      exact (P.hasFDerivAt.comp_hasDerivAt t (hd m t)).const_mul _
  rw [e]
  simp only [initial]

/-- The first nonzero derivative travels down the moment hierarchy
one level per differentiation. Its coefficient is independent of r. -/
theorem front (d r : ℝ) (a : ℂ) (h : State n)
    (hi : ∀ k ≤ n, moment k h = if k = n then a else 0)
    (l k : ℕ) (hle : k+l ≤ n) :
    moment k ((gen n d r ^ l) h) = if k+l = n then (-I*d)^l * a else 0 := by
  induction l generalizing k with
  | zero => simpa using hi k hle
  | succ l ih =>
    rw [pow_succ']
    change moment k (rhs d r ((gen n d r ^ l) h)) = _
    rw [hierarchy,avg,ih 0 (by omega),ih k (by omega),ih (k+1) (by omega),
      ite_eq_right (by omega : 0+l ≠ n),ite_eq_right (by omega : k+l ≠ n)]
    rw [show k+1+l = k+(l+1) by omega]
    split <;> ring

theorem first_response (n : ℕ) (d r : ℝ) (l k : ℕ) (hle : k+l ≤ n) :
    iteratedDeriv l (fun t => moment k (flow d r (seed n) t)) 0 =
      if k+l = n then (-I*d)^l * (n.factorial:ℂ) else 0 := by
  rw [moment_jet,front d r _ _ (seed_moment n) l k hle]

theorem difference (n : ℕ) {d : ℝ} (hd : d ≠ 0) (r : ℝ) :
    let u := fun t => moment 0 (flow d r (seed n) t)
    let v := fun t => moment 0 (flow d r (-(seed n)) t)
    (∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0) ∧
      iteratedDeriv n u 0 ≠ iteratedDeriv n v 0 := by
  have hn (k : ℕ) : iteratedDeriv k (fun t => moment 0 (flow d r (-(seed n)) t)) 0 =
      -iteratedDeriv k (fun t => moment 0 (flow d r (seed n) t)) 0 := by
    rw [moment_jet,moment_jet,map_neg,zeroth,zeroth]
    simp
  dsimp only
  constructor
  · intro k hk
    rw [hn,first_response n d r k 0 (by omega),ite_eq_right (by omega : 0+k ≠ n),neg_zero]
  · rw [hn,first_response n d r n 0 (by omega),ite_eq_left (zero_add n)]
    have hne : (-I*d)^n * (n.factorial:ℂ) ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
        (ofReal_ne_zero.mpr hd))) (by exact_mod_cast (Nat.factorial_pos n).ne')
    intro he
    exact hne (by linear_combination he / 2)

def energy (h : State n) : ℝ := ∑ j, ‖h j‖^2

theorem centered_sum (h : State n) : ∑ j, (avg h - h j) = 0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← avg_sum h]
  simp [size,mul_comm]

theorem re_deriv {f : ℝ → ℂ} {g : ℂ} {t : ℝ} (h : HasDerivAt f g t) :
    HasDerivAt (fun s => (f s).re) g.re t := reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem im_deriv {f : ℝ → ℂ} {g : ℂ} {t : ℝ} (h : HasDerivAt f g t) :
    HasDerivAt (fun s => (f s).im) g.im t := imCLM.hasFDerivAt.comp_hasDerivAt t h

def work (x y : ℂ) := x.re * y.re + x.im * y.im

theorem work_sum (h : State n) : ∑ j, work (avg h) (avg h - h j) = 0 := by
  have he := congrArg reCLM (centered_sum h)
  have hi := congrArg imCLM (centered_sum h)
  rw [map_sum,map_zero] at he hi
  unfold work
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change ∑ j, (avg h - h j).re = 0 at he
  change ∑ j, (avg h - h j).im = 0 at hi
  rw [he,hi]; ring

theorem cell (d r : ℝ) (h : State n) (j : Slot n) :
    work (h j) (rhs d r h j) =
      r * (work (avg h) (avg h - h j) - ‖avg h - h j‖^2) := by
  simp only [work,rhs,Complex.sq_norm,normSq_apply,add_re,add_im,mul_re,mul_im,
    sub_re,sub_im,neg_re,neg_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

theorem dissipation (d r : ℝ) (h : State n) (t : ℝ) :
    HasDerivAt (fun s => energy (flow d r h s))
      (-2*r * ∑ j, ‖avg (flow d r h t) - flow d r h t j‖^2) t := by
  let v := flow d r h t
  have hd : HasDerivAt (fun s => energy (flow d r h s))
      (∑ j, 2 * work (v j) (rhs d r v j)) t := by
    unfold energy
    apply HasDerivAt.fun_sum
    intro j _
    have he := component d r h t j
    have hr := re_deriv he
    have hi := im_deriv he
    simp only [Complex.sq_norm,normSq_apply]
    convert (hr.mul hr).add (hi.mul hi) using 1
    unfold work v
    ring
  simp_rw [cell] at hd
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,work_sum,zero_sub] at hd
  convert hd using 1
  unfold v
  ring

theorem energy_bound (d : ℝ) {r : ℝ} (hr : 0 ≤ r) (h : State n) {t : ℝ} (ht : 0 ≤ t) :
    energy (flow d r h t) ≤ energy h := by
  have ha : Antitone (fun s => energy (flow d r h s)) := by
    apply antitone_of_deriv_nonpos (fun s => (dissipation d r h s).differentiableAt)
    intro s
    rw [(dissipation d r h s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  simpa [initial] using ha ht

theorem component_bound (d : ℝ) {r : ℝ} (hr : 0 ≤ r) (h : State n) {t : ℝ} (ht : 0 ≤ t)
    (j : Slot n) : ‖flow d r h t j‖ ≤ Real.sqrt (energy h) := by
  rw [← Real.sqrt_sq (norm_nonneg (flow d r h t j))]
  apply Real.sqrt_le_sqrt
  exact (Finset.single_le_sum (f := fun i => ‖flow d r h t i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (energy_bound d hr h ht)

/-! The actual quadratic exchange equation, in population variables. -/

def carrier (x : ℝ) := Complex.exp ((x:ℂ)*I)
def signal (z : ℂ) (x : ℝ) : ℝ := (carrier x * z).re
def pop (B σ : ℝ) (h : State n) (j : Slot n) (x : ℝ) := B + σ * signal (h j) x
def reservoir (B σ : ℝ) (h : State n) (x : ℝ) := B + σ * signal (avg h) x

theorem carrier_deriv (x : ℝ) : HasDerivAt carrier (carrier x * I) x := by
  have hh : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 x := by
    simpa using! ofRealCLM.hasDerivAt (x := x)
  simpa only [carrier,one_mul] using! (hh.mul_const I).cexp

theorem signal_sum (h : State n) (x : ℝ) :
    ∑ j, signal (h j) x = size n * signal (avg h) x := by
  change (∑ j, reCLM (carrier x * h j)) = _
  rw [← map_sum,← Finset.mul_sum,← avg_sum,← mul_assoc]
  change ((carrier x * avg h) * (size n : ℂ)).re = _
  rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,mul_comm]
  rfl

theorem reservoir_eq (B σ : ℝ) (h : State n) (x : ℝ) :
    reservoir B σ h x = (∑ j, pop B σ h j x) / size n := by
  rw [eq_div_iff (size_pos n).ne']
  simp only [pop,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,signal_sum,reservoir,size]
  push_cast
  ring

theorem carrier_norm (x : ℝ) : ‖carrier x‖ = 1 := by simp [carrier,norm_exp]

theorem positive {B σ r t : ℝ} (d : ℝ) (h : State n) (hB : Real.sqrt (energy h) < B)
    (hσ : |σ| = 1) (hr : 0 ≤ r) (ht : 0 ≤ t) (j : Slot n) (x : ℝ) :
    0 < pop B σ (flow d r h t) j x := by
  have hn : |σ * signal (flow d r h t j) x| < B := by
    rw [abs_mul,hσ,one_mul]
    apply lt_of_le_of_lt (abs_re_le_norm _)
    rw [norm_mul,carrier_norm,one_mul]
    exact (component_bound d hr h ht j).trans_lt hB
  unfold pop
  linarith [(abs_lt.mp hn).1]

/-- In a binary encounter the two transverse components are interchanged.
Each longitudinal component is unchanged. -/
theorem exchange_invariants (v w p q : ℝ) :
    (v,p) + (w,q) = (v,q) + (w,p) ∧
    (v^2+p^2)+(w^2+q^2) = (v^2+q^2)+(w^2+p^2) := by
  constructor
  · ext <;> simp [add_comm]
  · ring

def collision (B r σ : ℝ) (h : State n) (j : Slot n) (x : ℝ) :=
  r / (2*B) * (pop B (-σ) h j x * reservoir B σ h x -
    pop B σ h j x * reservoir B (-σ) h x)

theorem collision_eq {B : ℝ} (hb : 0 < B) (r σ : ℝ) (h : State n) (j : Slot n) (x : ℝ) :
    collision B r σ h j x = r * σ * (signal (avg h) x - signal (h j) x) := by
  unfold collision pop reservoir
  field_simp
  ring

/-- At σ = ±1 this is the gain-minus-loss equation for transverse exchange. -/
theorem kinetic_equation {B : ℝ} (hb : 0 < B) (d r σ : ℝ) (h : State n) (j : Slot n)
    (x t : ℝ) :
    deriv (fun s => pop B σ (flow d r h s) j x) t +
      d * speed j * deriv (pop B σ (flow d r h t) j) x =
      collision B r σ (flow d r h t) j x := by
  have ht := ((re_deriv ((component d r h t j).const_mul (carrier x))).const_mul σ).const_add B
  have hx := ((re_deriv ((carrier_deriv x).mul_const (flow d r h t j))).const_mul σ).const_add B
  have hd : deriv (fun s => pop B σ (flow d r h s) j x) t =
      σ * (carrier x * rhs d r (flow d r h t) j).re := ht.deriv
  have he : deriv (pop B σ (flow d r h t) j) x =
      σ * (carrier x * I * flow d r h t j).re := hx.deriv
  rw [hd,he,collision_eq hb]
  simp only [signal,rhs,mul_re,mul_im,add_re,add_im,sub_re,sub_im,
    ofReal_re,ofReal_im,neg_re,neg_im,I_im,I_re]
  ring

/-- Full raw velocity moment of powers (k,l) of the two components. -/
def raw (B : ℝ) (k l : ℕ) (h : State n) (x : ℝ) : ℝ :=
  ∑ j, (speed j)^k * (pop B 1 h j x + (-1:ℝ)^l * pop B (-1) h j x)

theorem raw_eq (B : ℝ) (k l : ℕ) (h : State n) (x : ℝ) :
    raw B k l h x = (∑ j : Slot n, (speed j)^k * (B * (1 + (-1:ℝ)^l))) +
      (1-(-1:ℝ)^l) * signal (moment k h) x := by
  have hs : signal (moment k h) x = ∑ j, (speed j)^k * signal (h j) x := by
    change reCLM (carrier x * ∑ j, (speed j:ℂ)^k * h j) = _
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm,← ofReal_pow]
    change ((↑(speed j ^ k) : ℂ) * (carrier x * h j)).re = _
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    rfl
  rw [hs,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold raw
  apply Finset.sum_congr rfl
  intro j _
  unfold pop
  ring

/-- All raw moment fields through total order n are identical. -/
theorem matching (B : ℝ) (n k l : ℕ) (hle : k+l ≤ n) :
    raw B k l (seed n) = raw B k l (-(seed n)) := by
  ext x
  rw [raw_eq,raw_eq]
  by_cases hl : l = 0
  · simp [hl]
  · have hz : moment k (seed n) = 0 := by
      rw [seed_moment n k (by omega),ite_eq_right (by omega : k ≠ n)]
    have hn : moment k (-(seed n)) = -moment k (seed n) := by simp [moment]
    rw [hn,hz,neg_zero]

theorem next_flux (B : ℝ) (n : ℕ) :
    raw B n 1 (seed n) 0 - raw B n 1 (-(seed n)) 0 = 4 * (n.factorial:ℝ) := by
  have hn : moment n (-(seed n)) = -moment n (seed n) := by simp [moment]
  rw [raw_eq,raw_eq,hn,seed_moment n n le_rfl]
  simp [signal,carrier]; ring

/-- Even a law that can read the entire spatial moment fields through
order n cannot return the derivative of the last retained shear mode
for both inputs. The amplitude encodes the two real quadratures. -/
theorem no_law (B : ℝ) (m : ℕ) {d : ℝ} (hd : d ≠ 0) (r : ℝ) :
    ¬ ∃ law : ((a : Fin (m+2)) → Fin (m+2-a.val) → ℝ → ℝ) → ℂ,
      ∀ h : State (m+1), h = seed (m+1) ∨ h = -seed (m+1) →
        law (fun a b => raw B a.val b.val h) =
          deriv (fun s => moment m (flow d r h s)) 0 := by
  rintro ⟨law,hl⟩
  have e := hl _ (Or.inl rfl)
  have f := hl _ (Or.inr rfl)
  have same : (fun (a : Fin (m+2)) (b : Fin (m+2-a.val)) =>
      raw B a.val b.val (seed (m+1))) =
      (fun (a : Fin (m+2)) (b : Fin (m+2-a.val)) =>
      raw B a.val b.val (-seed (m+1))) :=
    funext fun a => funext fun b => matching _ _ _ _ (by omega)
  rw [same,f,(moment_deriv _ _ _ _ _).deriv,(moment_deriv _ _ _ _ _).deriv,
    initial,initial,hierarchy,hierarchy] at e
  have neg (k : ℕ) : moment k (-seed (m+1)) = -moment k (seed (m+1)) := by simp [moment]
  simp only [avg,neg,seed_moment (m+1) (m+1) le_rfl,
    seed_moment (m+1) m (by omega),seed_moment (m+1) 0 (by omega),
    ite_eq_right (by omega : 0 ≠ m+1),ite_eq_right (by omega : m ≠ m+1),ite_true] at e
  have hn : (-I*d) * ((m+1).factorial:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hd))
      (by exact_mod_cast (Nat.factorial_pos (m+1)).ne')
  apply hn
  linear_combination -e / 2

end
end Unification.KineticExchange

#print axioms Unification.KineticExchange.size_pos
#print axioms Unification.KineticExchange.zeroth
#print axioms Unification.KineticExchange.avg_sum
#print axioms Unification.KineticExchange.seed_moment
#print axioms Unification.KineticExchange.centered
#print axioms Unification.KineticExchange.initial
#print axioms Unification.KineticExchange.solves
#print axioms Unification.KineticExchange.component
#print axioms Unification.KineticExchange.moment_deriv
#print axioms Unification.KineticExchange.hierarchy
#print axioms Unification.KineticExchange.moment_jet
#print axioms Unification.KineticExchange.front
#print axioms Unification.KineticExchange.first_response
#print axioms Unification.KineticExchange.difference
#print axioms Unification.KineticExchange.centered_sum
#print axioms Unification.KineticExchange.re_deriv
#print axioms Unification.KineticExchange.im_deriv
#print axioms Unification.KineticExchange.work_sum
#print axioms Unification.KineticExchange.cell
#print axioms Unification.KineticExchange.dissipation
#print axioms Unification.KineticExchange.energy_bound
#print axioms Unification.KineticExchange.component_bound
#print axioms Unification.KineticExchange.carrier_deriv
#print axioms Unification.KineticExchange.signal_sum
#print axioms Unification.KineticExchange.reservoir_eq
#print axioms Unification.KineticExchange.carrier_norm
#print axioms Unification.KineticExchange.positive
#print axioms Unification.KineticExchange.exchange_invariants
#print axioms Unification.KineticExchange.collision_eq
#print axioms Unification.KineticExchange.kinetic_equation
#print axioms Unification.KineticExchange.raw_eq
#print axioms Unification.KineticExchange.matching
#print axioms Unification.KineticExchange.next_flux
#print axioms Unification.KineticExchange.no_law
