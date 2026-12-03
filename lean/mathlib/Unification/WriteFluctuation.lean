import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Rev
import Unification.Landauer

/-!
# Finite write fluctuations

A forward step evolves the state at the current energy and then switches the
energy at the new state. Its reverse switches first and then uses the same
kernel with the endpoints exchanged. The free-energy bounds concern mean work.
-/

namespace Unification.WriteFluctuation

open Finset Filter Landauer
open scoped BigOperators Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- A path with one state before the protocol and one after each of its `n` steps. -/
abbrev Trajectory (Ω : Type*) (n : ℕ) := Fin (n + 1) → Ω

/-- The unnormalized Gibbs weight of a state. -/
def boltzmann (bath : ThermalBath) (E : Ω → ℝ) (x : Ω) : ℝ :=
  Real.exp (-E x / bath.kT)

/-- The partition function of an energy landscape. -/
def partition (bath : ThermalBath) (E : Ω → ℝ) : ℝ :=
  ∑ x, boltzmann bath E x

theorem partition_pos [Nonempty Ω] (bath : ThermalBath) (E : Ω → ℝ) :
    0 < partition bath E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The normalized Gibbs distribution of an energy landscape. -/
def gibbs [Nonempty Ω] (bath : ThermalBath) (E : Ω → ℝ) : ProbDist Ω where
  prob x := boltzmann bath E x / partition bath E
  nonneg x := div_nonneg (Real.exp_nonneg _) (partition_pos bath E).le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (partition_pos bath E).ne'

/-- Free energy at equilibrium for the given landscape. -/
def freeEnergy (bath : ThermalBath) (E : Ω → ℝ) : ℝ :=
  -bath.kT * Real.log (partition bath E)

/-- A protocol with `n` steps. Each kernel is a normalized distribution for
    each starting state and is reversible at the energy before its switch. -/
structure Protocol (Ω : Type*) [Fintype Ω] [Nonempty Ω] (bath : ThermalBath) (n : ℕ) where
  energy : Fin (n + 1) → Ω → ℝ
  kernel : Fin n → Ω → ProbDist Ω
  detailedBalance : ∀ i x y,
    (gibbs bath (energy i.castSucc)).prob x * (kernel i x).prob y =
      (gibbs bath (energy i.castSucc)).prob y * (kernel i y).prob x

private theorem sum_cons (f : Trajectory Ω (n + 1) → ℝ) :
    ∑ x, f x = ∑ a : Ω, ∑ x : Trajectory Ω n, f (Fin.cons a x) := by
  calc
    ∑ x, f x = ∑ z : Ω × Trajectory Ω n, f (Fin.cons z.1 z.2) :=
      (Fin.consEquiv (fun _ => Ω)).sum_comp f |>.symm
    _ = _ := Fintype.sum_prod_type _

private theorem pathWeight_sum (p : ProbDist Ω) (K : Fin n → Ω → ProbDist Ω) :
    ∑ x : Trajectory Ω n, p.prob (x 0) * ∏ i, (K i (x i.castSucc)).prob (x i.succ) = 1 := by
  induction n generalizing p with
  | zero =>
    simpa using Fintype.sum_equiv (Equiv.funUnique (Fin 1) Ω)
      (fun x => p.prob (x 0)) p.prob (fun _ => rfl) |>.trans p.sum_eq_one
  | succ n ih =>
    rw [sum_cons]
    simp only [Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_succ,
      ← Fin.succ_castSucc]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact p.sum_eq_one

/-- The path law for any initial distribution and sequence of normalized kernels. -/
def pathDist (p : ProbDist Ω) (K : Fin n → Ω → ProbDist Ω) : ProbDist (Trajectory Ω n) where
  prob x := p.prob (x 0) * ∏ i, (K i (x i.castSucc)).prob (x i.succ)
  nonneg x := mul_nonneg (p.nonneg (x 0)) (Finset.prod_nonneg fun i _ => (K i _).nonneg _)
  sum_eq_one := pathWeight_sum p K

/-- Reverse the order of the states on a trajectory. -/
def reverseTrajectory : Trajectory Ω n ≃ Trajectory Ω n where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private theorem chain_product (f : Fin (n + 1) → ℝ) (a b : Fin n → ℝ)
    (h : ∀ i, f i.castSucc * a i = f i.succ * b i) :
    f 0 * (∏ i, a i) = f (Fin.last n) * ∏ i, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => b i.succ)
      (fun i => by simpa only [Fin.succ_castSucc] using h i.succ)
    have hhead := h 0
    rw [Fin.castSucc_zero] at hhead
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc, hhead,
      mul_right_comm, htail, mul_right_comm, mul_assoc, Fin.succ_last]

variable [Nonempty Ω] {bath : ThermalBath}

namespace Protocol

variable (P : Protocol Ω bath n)

/-- Work at a switch, evaluated at the state reached by the kernel step. -/
def jump (x : Trajectory Ω n) (i : Fin n) : ℝ :=
  P.energy i.succ (x i.succ) - P.energy i.castSucc (x i.succ)

/-- Total work done on the system by the switches. -/
def work (x : Trajectory Ω n) : ℝ := ∑ i, P.jump x i

/-- The final equilibrium free energy minus the initial equilibrium free energy. -/
def deltaF : ℝ :=
  freeEnergy bath (P.energy (Fin.last n)) - freeEnergy bath (P.energy 0)

/-- Forward trajectory law, initialized at equilibrium for the initial energy. -/
def forward : ProbDist (Trajectory Ω n) :=
  pathDist (gibbs bath (P.energy 0)) P.kernel

/-- Reverse trajectory law, initialized at equilibrium for the final energy.
    The reverse first undoes the switch and then applies the corresponding kernel. -/
def reverse : ProbDist (Trajectory Ω n) :=
  pathDist (gibbs bath (P.energy (Fin.last n))) (fun i => P.kernel i.rev)

theorem reverse_prob (x : Trajectory Ω n) :
    P.reverse.prob (reverseTrajectory x) =
      (gibbs bath (P.energy (Fin.last n))).prob (x (Fin.last n)) *
        ∏ i, (P.kernel i (x i.succ)).prob (x i.castSucc) := by
  unfold reverse pathDist reverseTrajectory
  dsimp only [Equiv.coe_fn_mk]
  rw [Fin.rev_zero]
  congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by
    simp only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]

/-- Forward expectation of a real trajectory observable. -/
def expect (f : Trajectory Ω n → ℝ) : ℝ :=
  ∑ x, P.forward.prob x * f x

theorem partition_telescope :
    (∏ i : Fin n, partition bath (P.energy i.succ) / partition bath (P.energy i.castSucc)) =
      partition bath (P.energy (Fin.last n)) / partition bath (P.energy 0) := by
  apply (eq_div_iff (partition_pos bath (P.energy 0)).ne').2
  rw [mul_comm]
  simpa using chain_product (fun i => partition bath (P.energy i))
    (fun i => partition bath (P.energy i.succ) / partition bath (P.energy i.castSucc))
    (fun _ => 1) (fun i => by field_simp [(partition_pos bath (P.energy i.castSucc)).ne'])

theorem exp_neg_deltaF :
    Real.exp (-P.deltaF / bath.kT) =
      partition bath (P.energy (Fin.last n)) / partition bath (P.energy 0) := by
  have h : -P.deltaF / bath.kT =
      Real.log (partition bath (P.energy (Fin.last n))) -
        Real.log (partition bath (P.energy 0)) := by
    unfold deltaF freeEnergy
    field_simp [bath.kT_pos.ne']
    ring
  rw [h, Real.exp_sub, Real.exp_log (partition_pos bath _),
    Real.exp_log (partition_pos bath _)]

private theorem tilted_step (x : Trajectory Ω n) (i : Fin n) :
    boltzmann bath (P.energy i.castSucc) (x i.castSucc) *
        ((P.kernel i (x i.castSucc)).prob (x i.succ) * Real.exp (-P.jump x i / bath.kT)) =
      boltzmann bath (P.energy i.succ) (x i.succ) * (P.kernel i (x i.succ)).prob (x i.castSucc) := by
  have h := P.detailedBalance i (x i.castSucc) (x i.succ)
  change
    (boltzmann bath (P.energy i.castSucc) (x i.castSucc) /
      partition bath (P.energy i.castSucc)) * _ =
    (boltzmann bath (P.energy i.castSucc) (x i.succ) /
      partition bath (P.energy i.castSucc)) * _ at h
  have hZ := (partition_pos bath (P.energy i.castSucc)).ne'
  field_simp [hZ] at h
  rw [← mul_assoc, h, mul_right_comm]
  congr 1
  unfold boltzmann jump
  rw [← Real.exp_add]
  congr 1
  ring

/-- The tilted path identity includes zero-weight paths, so it can be summed directly. -/
theorem tilted_path (x : Trajectory Ω n) :
    P.forward.prob x * Real.exp (-P.work x / bath.kT) =
      P.reverse.prob (reverseTrajectory x) *
        ∏ i : Fin n, partition bath (P.energy i.succ) / partition bath (P.energy i.castSucc) := by
  have h := chain_product (fun i => boltzmann bath (P.energy i) (x i)) _ _ (P.tilted_step x)
  have hexp : Real.exp (-P.work x / bath.kT) =
      ∏ i, Real.exp (-P.jump x i / bath.kT) := by
    unfold work
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  rw [hexp, P.reverse_prob, P.partition_telescope]
  change
    (boltzmann bath (P.energy 0) (x 0) / partition bath (P.energy 0)) * _ * _ =
    (boltzmann bath (P.energy (Fin.last n)) (x (Fin.last n)) /
      partition bath (P.energy (Fin.last n))) * _ * _
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  field_simp [(partition_pos bath (P.energy 0)).ne',
    (partition_pos bath (P.energy (Fin.last n))).ne']
  simpa only [neg_div] using h

/-- Crooks' ratio for every path with positive probability under the reverse protocol. -/
theorem crooks (x : Trajectory Ω n) (hx : 0 < P.reverse.prob (reverseTrajectory x)) :
    P.forward.prob x / P.reverse.prob (reverseTrajectory x) =
      Real.exp ((P.work x - P.deltaF) / bath.kT) := by
  apply (div_eq_iff hx.ne').2
  have h := P.tilted_path x
  rw [P.partition_telescope, ← P.exp_neg_deltaF] at h
  rw [show (P.work x - P.deltaF) / bath.kT =
    -P.deltaF / bath.kT - (-P.work x / bath.kT) by ring, Real.exp_sub]
  rw [div_mul_eq_mul_div, mul_comm (Real.exp _)]
  exact (eq_div_iff (Real.exp_ne_zero (-P.work x / bath.kT))).2 h

/-- The exponential work average is the telescoping product of partition ratios. -/
theorem jarzynski_partition_product :
    P.expect (fun x => Real.exp (-P.work x / bath.kT)) =
      ∏ i : Fin n, partition bath (P.energy i.succ) / partition bath (P.energy i.castSucc) := by
  unfold expect
  simp_rw [P.tilted_path]
  rw [← Finset.sum_mul]
  have h := Fintype.sum_equiv (reverseTrajectory (Ω := Ω) (n := n))
    (fun x => P.reverse.prob (reverseTrajectory x)) P.reverse.prob (fun _ => rfl)
  rw [h, P.reverse.sum_eq_one, one_mul]

/-- Jarzynski's equality for the forward protocol. -/
theorem jarzynski :
    P.expect (fun x => Real.exp (-P.work x / bath.kT)) = Real.exp (-P.deltaF / bath.kT) := by
  rw [P.jarzynski_partition_product, P.partition_telescope, P.exp_neg_deltaF]

/-- The mean work is at least the equilibrium free-energy increase. -/
theorem second_law_average : P.deltaF ≤ P.expect P.work := by
  have h := ConvexOn.map_sum_le convexOn_exp (t := Finset.univ) (w := P.forward.prob)
    (p := fun x => -P.work x / bath.kT)
    (fun x _ => P.forward.nonneg x) P.forward.sum_eq_one (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  change Real.exp (∑ x, P.forward.prob x * (-P.work x / bath.kT)) ≤
    P.expect (fun x => Real.exp (-P.work x / bath.kT)) at h
  have hmean : (∑ x, P.forward.prob x * (-P.work x / bath.kT)) =
      -P.expect P.work / bath.kT := by
    unfold expect
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hmean, P.jarzynski, Real.exp_le_exp] at h
  exact neg_le_neg_iff.mp ((div_le_div_iff_of_pos_right bath.kT_pos).mp h)

end Protocol

/-- A latch raises the energy of `true` by `depth` and leaves `false` at zero. -/
def latchEnergy (depth : ℝ) (b : Bool) : ℝ := if b then depth else 0

/-- The free-energy cost of a bit latch from a flat energy landscape. -/
def landauerBound (bath : ThermalBath) (depth : ℝ) : ℝ :=
  -bath.kT * Real.log ((1 + Real.exp (-depth / bath.kT)) / 2)

theorem latch_partition (bath : ThermalBath) (depth : ℝ) :
    partition bath (latchEnergy depth) = 1 + Real.exp (-depth / bath.kT) := by
  simp [partition, boltzmann, latchEnergy, add_comm]

/-- The initial equilibrium law of an unbiased bit is the uniform bit law used
    in the Clausius erasure theorem. -/
theorem gibbs_flat_bit (bath : ThermalBath) :
    gibbs bath (latchEnergy 0) = ProbDist.uniformBit := by
  have hZ : partition bath (latchEnergy 0) = 2 := by rw [latch_partition]; norm_num
  ext b
  change boltzmann bath (latchEnergy 0) b / partition bath (latchEnergy 0) =
    (Fintype.card Bool : ℝ)⁻¹
  rw [hZ]
  norm_num [boltzmann, latchEnergy, one_div]

/-- The mean work for any protocol with these latch endpoints satisfies the
    finite-depth Landauer bound. -/
theorem landauer_from_jarzynski (P : Protocol Bool bath n) (depth : ℝ)
    (h₀ : P.energy 0 = latchEnergy 0) (h₁ : P.energy (Fin.last n) = latchEnergy depth) :
    landauerBound bath depth ≤ P.expect P.work := by
  have hZ : partition bath (latchEnergy 0) = 2 := by rw [latch_partition]; norm_num
  have hF : P.deltaF = landauerBound bath depth := by
    unfold Protocol.deltaF freeEnergy landauerBound
    rw [h₀, h₁, hZ, latch_partition, Real.log_div (by positivity) (by norm_num)]
    ring
  rw [← hF]
  exact P.second_law_average

private theorem exp_neg_depth_tendsto (bath : ThermalBath) :
    Tendsto (fun d : ℝ => Real.exp (-d / bath.kT)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const bath.kT_pos)

/-- At equilibrium the latch approaches the point-mass endpoint of ideal bit erasure. -/
theorem gibbs_latch_tendsto_pointMass (bath : ThermalBath) (b : Bool) :
    Tendsto (fun depth => (gibbs bath (latchEnergy depth)).prob b) atTop
      (𝓝 ((ProbDist.pointMass false).prob b)) := by
  have hExp := exp_neg_depth_tendsto bath
  have hZ := hExp.const_add 1
  cases b
  · have h : Tendsto (fun d : ℝ => (1 + Real.exp (-d / bath.kT))⁻¹) atTop
        (𝓝 ((1 + 0 : ℝ)⁻¹)) := hZ.inv₀ (by norm_num)
    simpa [gibbs, boltzmann, latchEnergy, latch_partition, ProbDist.pointMass] using h
  · have h : Tendsto (fun d : ℝ => Real.exp (-d / bath.kT) / (1 + Real.exp (-d / bath.kT)))
        atTop (𝓝 (0 / (1 + 0))) := hExp.div hZ (by norm_num)
    simpa [gibbs, boltzmann, latchEnergy, latch_partition, ProbDist.pointMass] using h

/-- The finite-depth bound approaches the same `k_B T ln 2` as ideal bit erasure. -/
theorem landauer_bound_tendsto (bath : ThermalBath) :
    Tendsto (landauerBound bath) atTop (𝓝 (bath.kT * Real.log 2)) := by
  have hExp := exp_neg_depth_tendsto bath
  have hRatio :
      Tendsto (fun d : ℝ => (1 + Real.exp (-d / bath.kT)) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using (hExp.const_add 1).div_const 2
  have hBound := (hRatio.log (by norm_num)).const_mul (-bath.kT)
  unfold landauerBound
  simpa [Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 0)] using hBound

/-- An instantaneous latch, whose kernel holds the state while the energy changes. -/
def instantLatch (bath : ThermalBath) (depth : ℝ) : Protocol Bool bath 1 where
  energy := Fin.cons (latchEnergy 0) (fun _ => latchEnergy depth)
  kernel _ x := ProbDist.pointMass x
  detailedBalance i x y := by
    by_cases h : x = y
    · subst y
      rfl
    · simp [ProbDist.pointMass, h, Ne.symm h]

theorem instantLatch_work (bath : ThermalBath) (depth : ℝ) (x : Trajectory Bool 1) :
    (instantLatch bath depth).work x = latchEnergy depth (x (Fin.last 1)) := by
  simp [instantLatch, Protocol.work, Protocol.jump, latchEnergy]

/-- A sudden latch pays the full energy jump with probability one half. -/
theorem instantLatch_expect_work (bath : ThermalBath) (depth : ℝ) :
    (instantLatch bath depth).expect (instantLatch bath depth).work = depth / 2 := by
  unfold Protocol.expect
  simp_rw [instantLatch_work]
  rw [sum_cons]
  simp_rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [Protocol.forward, pathDist, instantLatch, gibbs_flat_bit, ProbDist.uniformBit,
    ProbDist.uniform, ProbDist.pointMass, latchEnergy, div_eq_mul_inv, mul_comm]

/-- A constant `false` trajectory has positive probability and zero work, while
    the mean obeys the finite-depth Landauer bound. At sufficient depth the mean
    also reaches or exceeds the ideal erasure cost. -/
theorem single_write_can_beat_landauer (bath : ThermalBath) (depth : ℝ) :
    let P := instantLatch bath depth
    (∃ x, 0 < P.forward.prob x ∧ P.work x < bath.kT * Real.log 2) ∧
      landauerBound bath depth ≤ P.expect P.work ∧
      (bath.kT * Real.log 2 ≤ depth / 2 → bath.kT * Real.log 2 ≤ P.expect P.work) := by
  dsimp only
  refine ⟨?_, landauer_from_jarzynski (instantLatch bath depth) depth rfl rfl, ?_⟩
  · refine ⟨fun _ => false, ?_, ?_⟩
    · change 0 < (gibbs bath (latchEnergy 0)).prob false *
        (∏ i : Fin 1, (ProbDist.pointMass false).prob false)
      rw [gibbs_flat_bit]
      norm_num [ProbDist.uniformBit, ProbDist.uniform, ProbDist.pointMass]
    · rw [instantLatch_work]
      exact mul_pos bath.kT_pos (Real.log_pos (by norm_num))
  · rw [instantLatch_expect_work]
    exact id

end

end Unification.WriteFluctuation
