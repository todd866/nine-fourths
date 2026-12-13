import Unification.RegistrationSpine.RobustCommit
import Unification.RegistrationSpine.CommitWindow

/-!
# When a finite-tolerance memory can tick

The calibration g = δ = 1/16 is an example in memory energy units.
A valid interval guarantees static preparation and resistance to a
bounded disturbance. Nothing forces an actual trajectory to write.
-/
namespace Unification.RegistrationSpine.CommitClock
open PhaseBlind PowerTail PowerWait RobustCommit CommitWindow PhaseMemory
  TimeInfiniteD PrimeBathArrow Set Filter Real
open scoped Topology
noncomputable section
variable {P : ℕ} {θ : PrimeTorus} {g δ t : ℝ}

def ready (P : ℕ) (θ : PrimeTorus) (g δ : ℝ) : Set ℝ :=
  {t | ∀ b, Reliable (signal P θ t) g δ b}

theorem norm_le (n : 0 < Nat.primeCounting P) (θ : PrimeTorus) (t : ℝ) :
    ‖signal P θ t‖ ≤ 1 := by
  have w : ∑ p ∈ primeFinset P, weight P p = 1 :=
    equalWeights_sum_sq (Finset.card_pos.mp (by rwa [card_primeFinset]))
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  refine Eq.trans ?_ w
  apply Finset.sum_congr rfl
  intro p _
  rw [norm_mul,norm_mul,norm_primeMode,unitPhase,Circle.norm_coe,mul_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ weight P p from sq_nonneg _)]

theorem necessary (n : 0 < Nat.primeCounting P) (pos : 0 < g) (pd : 0 < δ)
    (h : t ∈ ready P θ g δ) :
    δ < 8*g*power P θ t ∧ δ < (1-power P θ t)^2 := by
  have d := headroom pd.le (h false)
  unfold barrier at d
  rw [Complex.normSq_eq_norm_sq] at d
  have hi : Complex.normSq (signal P θ t) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have u := pow_le_pow_left₀ (norm_nonneg _) (norm_le n θ t) 2
    rw [one_pow] at u
    exact lt_of_le_of_ne u (fun eq => by rw [eq] at d; linarith)
  have e := required pos hi (h false)
  rw [Complex.normSq_eq_norm_sq] at e
  exact ⟨e,d⟩

theorem rare (n : 0 < Nat.primeCounting P) (θ : PrimeTorus) (pos : 0 < g) (pd : 0 < δ) :
    limsup (occupation (ready P θ g δ)) atTop ≤
      4*exp (-(δ/(16*g) * Nat.primeCounting P)) := by
  let r := sqrt (δ/(16*g))
  have pr : 0 < r := by unfold r; positivity
  have sq : r^2 = δ/(16*g) := sq_sqrt (by positivity)
  have sub : ready P θ g δ ⊆ bright P θ r := by
    intro t h
    change 2*r^2 ≤ power P θ t
    rw [sq]
    have e := (necessary n pos pd h).1
    field_simp
    linarith
  have cont : Continuous (fun a : ℝ => 4 * exp (-(a^2 * Nat.primeCounting P))) := by fun_prop
  rw [← sq]
  apply ge_of_tendsto (cont.continuousWithinAt (s := Iio r) (x := r))
  filter_upwards [Ioo_mem_nhdsLT pr] with a h
  refine AlignmentRare.limsup_le_of_forall ((eventually_gt_atTop (0:ℝ)).mono
    (fun _ ht => div_nonneg MeasureTheory.measureReal_nonneg ht.le)) ?_
  intro ε e
  filter_upwards [eventual n θ h.1 h.2 e,eventually_gt_atTop (0:ℝ)] with T hT p
  exact (occupation_mono sub p.le).trans hT

theorem no_uniform_clock (pos : 0 < g) (pd : 0 < δ) {L : ℝ} (pl : 0 < L) :
    ∀ᶠ P : ℕ in atTop, ∀ θ : PrimeTorus, ∀ A : ℝ,
      ∃ a ≥ A, ∀ t ∈ Ioc a (a+L), t ∉ ready P θ g δ := by
  let v := sqrt (δ/(8*g))
  have pv : 0 < v := by unfold v; positivity
  have eq : v^2 = δ/(8*g) := sq_sqrt (by positivity)
  have e : sqrt 2 * (v/(2*sqrt 2)) + v/2 = v := by field_simp; ring
  filter_upwards [gaps (show 0 < v/(2*sqrt 2) by positivity) (half_pos pv) pl,
    eventually_ge_atTop 2] with P late hp
  intro θ A
  obtain ⟨a,ha,cut⟩ := late θ A
  refine ⟨a,ha,fun t ht useIt => ?_⟩
  have small := cut t ht
  rw [e] at small
  have ub := pow_le_pow_left₀ (norm_nonneg _) small.le 2
  rw [eq,le_div_iff₀ (by positivity)] at ub
  have lb := (necessary (count_pos hp) pos pd useIt).1
  unfold power at lb
  linarith

theorem band (lo : 15/32 ≤ power P θ t) (hi : power P θ t ≤ 17/32) :
    t ∈ ready P θ (1/16) (1/16) := by
  let q := Complex.normSq (signal P θ t)
  have hq : q = power P θ t := Complex.normSq_eq_norm_sq _
  rw [← hq] at lo hi
  have l : 0 ≤ q := by linarith
  have u : q < 1 := by linarith
  have p : 3/5 < height q := by
    have e := height_sq l u.le
    have v : 0 ≤ height q := Real.sqrt_nonneg _
    nlinarith
  intro b
  apply sufficient (by norm_num) u _ _ b
  · change 1/16 < 4*(1/16)*q*height q
    nlinarith
  change 4*(1/16)*q+1/16 ≤ (1-q)^2
  nlinarith

theorem margin_window (hp : 2 ≤ P) (mid : power P θ t = 1/2) :
    Icc (t-1/(64*log P)) (t+1/(64*log P)) ⊆ ready P θ (1/16) (1/16) := by
  have lp : 0 < log P := log_pos (by exact_mod_cast (show 1 < P by omega))
  intro s hs
  have w : |s-t| ≤ 1/(64*log P) := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have a := (abs_norm_sub_norm_le (signal P θ s) (signal P θ t)).trans
    ((movement (count_pos hp) θ s t).trans (mul_le_mul_of_nonneg_left w lp.le))
  rw [show log P*(1/(64*log P)) = 1/64 by field_simp] at a
  have p := norm_le (count_pos hp) θ s
  have v := norm_le (count_pos hp) θ t
  have eq : |power P θ s - power P θ t| ≤ 1/32 := by
    unfold power
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖signal P θ s‖ + ‖signal P θ t‖)]
    exact (mul_le_mul (show ‖signal P θ s‖ + ‖signal P θ t‖ ≤ 2 by linarith) a
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [abs_le] at eq
  exact band (by linarith) (by linarith)

theorem excluded (n : 0 < Nat.primeCounting P)
    (outside : power P θ t ≤ 1/8 ∨ 3/4 ≤ power P θ t) :
    t ∉ ready P θ (1/16) (1/16) := by
  intro h
  obtain ⟨w,v⟩ := necessary n (by norm_num) (by norm_num) h
  have u : power P θ t ≤ 1 := by
    have e := pow_le_pow_left₀ (norm_nonneg _) (norm_le n θ t) 2
    rw [one_pow] at e
    exact e
  rcases outside with low | high
  · linarith
  nlinarith

/-- Two disjoint preparation intervals with a forbidden label
between them, uniformly across initial phases and starting labels. -/
theorem paired (hp : 2 ≤ P) (n : 2 ≤ Nat.primeCounting P) :
    let w := 1/(64*log P)
    ∃ L > (0:ℝ), ∀ θ : PrimeTorus, ∀ a : ℝ, ∃ i t j : ℝ,
      a < i-w ∧ i+w < t ∧ t < j-w ∧ j+w ≤ a+L ∧
      Icc (i-w) (i+w) ⊆ ready P θ (1/16) (1/16) ∧
      t ∉ ready P θ (1/16) (1/16) ∧
      Icc (j-w) (j+w) ⊆ ready P θ (1/16) (1/16) := by
  intro w
  obtain ⟨L,p,h⟩ := excursions n
  refine ⟨L,p,fun θ a => ?_⟩
  obtain ⟨s,t,u,as',st,tu,last,ls,high,lu⟩ := h θ a
  have ci := (continuous_power P θ).continuousOn (s := Icc s t)
  have cj := (continuous_power P θ).continuousOn (s := Icc t u)
  obtain ⟨i,hi,mi⟩ := intermediate_value_Icc st.le ci
    (show (1/2 : ℝ) ∈ Icc _ _ from ⟨by linarith,by linarith⟩)
  obtain ⟨j,hj,mj⟩ := intermediate_value_Icc' tu.le cj
    (show (1/2 : ℝ) ∈ Icc _ _ from ⟨by linarith,by linarith⟩)
  have first := margin_window hp mi
  have second := margin_window hp mj
  have noS := excluded (count_pos hp) (Or.inl ls.le)
  have noT := excluded (count_pos hp) (Or.inr high.le)
  have noU := excluded (count_pos hp) (Or.inl lu.le)
  have wp : 0 < w := by
    have l : 0 < log P := log_pos (by exact_mod_cast (show 1 < P by omega))
    unfold w
    positivity
  refine ⟨i,t,j,?_,?_,?_,?_,first,noT,second⟩
  · by_contra! bad
    exact noS (first ⟨bad.trans as'.le,hi.1.trans (le_add_of_nonneg_right wp.le)⟩)
  · by_contra! bad
    exact noT (first ⟨(sub_le_self i wp.le).trans hi.2,bad⟩)
  · by_contra! bad
    exact noT (second ⟨bad,hj.1.trans (le_add_of_nonneg_right wp.le)⟩)
  · by_contra! bad
    exact noU (second ⟨(sub_le_self j wp.le).trans hj.2,last.trans bad.le⟩)

/-- A single phase history already forces an exponential lower bound
on any label length guaranteed to contain a reliable writing opportunity. -/
theorem exponential (hp : 2 ≤ P) (θ : PrimeTorus) {L : ℝ} (pl : 0 < L)
    (small : 4 * exp (-((Nat.primeCounting P : ℝ)/25)) < 1/2)
    (cover : ∀ a : ℝ, 0 ≤ a → ∃ t ∈ Ioc a (a+L), t ∈ ready P θ (1/16) (1/16)) :
    sqrt 2/80 * (exp ((Nat.primeCounting P : ℝ)/25) / log P) ≤ L := by
  have j : (1/5:ℝ)^2 * Nat.primeCounting P = (Nat.primeCounting P : ℝ)/25 := by ring
  rw [← j,show sqrt 2/80 = (sqrt 2/20)/4 by ring]
  apply wait_bound hp θ (by norm_num) (by positivity) (by rw [j]; exact small) pl
  intro a ha
  obtain ⟨t,ht,hit⟩ := cover a ha
  refine ⟨t,ht,?_⟩
  have lb := (necessary (count_pos hp) (by norm_num) (by norm_num) hit).1
  unfold power at lb
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), norm_nonneg (signal P θ t),
    Real.sqrt_nonneg 2]

end
end Unification.RegistrationSpine.CommitClock
#print axioms Unification.RegistrationSpine.CommitClock.norm_le
#print axioms Unification.RegistrationSpine.CommitClock.necessary
#print axioms Unification.RegistrationSpine.CommitClock.rare
#print axioms Unification.RegistrationSpine.CommitClock.no_uniform_clock
#print axioms Unification.RegistrationSpine.CommitClock.band
#print axioms Unification.RegistrationSpine.CommitClock.margin_window
#print axioms Unification.RegistrationSpine.CommitClock.excluded
#print axioms Unification.RegistrationSpine.CommitClock.paired
#print axioms Unification.RegistrationSpine.CommitClock.exponential
