import Unification.Spine.PhaseAlignment

/-!
# An exact two-mode intensity history for a square-summable ensemble

Sum the pair interactions over any index set. The three entries of the
second moment matrix suffice to predict every total intensity. A pair
of modes can realise those entries, even for an infinite input. Matching
these histories does not identify the individual oscillators.
-/

noncomputable section
namespace Unification.PhaseMoments
open PhaseAlignment

variable {I : Type*}

def total (z : State I) := ∑' i, dot z i i

/-- The same all-pairs rule with unconditional sums. Convergence for
square-summable inputs at each step is proved below. -/
def advance (z : State I) : State I :=
  ⟨fun i => (∑' j, dot z i j*z.x j)/total z,
   fun i => (∑' j, dot z i j*z.y j)/total z⟩

def evolve (z : State I) : ℕ → State I
  | 0 => z
  | n+1 => advance (evolve z n)

def Square (z : State I) :=
  Summable (fun i => z.x i^2) ∧ Summable (fun i => z.y i^2)

structure Matches (z : State I) (w : State (Fin 2)) : Prop where
  xx : HasSum (fun i => z.x i^2) (a w)
  yy : HasSum (fun i => z.y i^2) (b w)
  xy : HasSum (fun i => z.x i*z.y i) (d w)

theorem product_sum (z : State I) (h : Square z) :
    Summable (fun i => z.x i*z.y i) := by
  refine Summable.of_norm_bounded (h.1.add h.2) fun i => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (z.x i+z.y i),sq_nonneg (z.x i-z.y i)]

/-- Products of any two linear observations have absolutely convergent sums. -/
theorem bilinear (z : State I) {A B D : ℝ}
    (hx : HasSum (fun i => z.x i^2) A) (hy : HasSum (fun i => z.y i^2) B)
    (hm : HasSum (fun i => z.x i*z.y i) D) (p q r s : ℝ) :
    HasSum (fun i => (p*z.x i+q*z.y i)*(r*z.x i+s*z.y i))
      (p*r*A + q*s*B + (p*s+q*r)*D) := by
  exact (((hx.mul_left (p*r)).add (hy.mul_left (q*s))).add
    (hm.mul_left (p*s+q*r))).congr_fun fun _ => by ring

/-- Construct the two columns directly. The zero first row is allowed. -/
theorem realise (z : State I) (h : Square z) : ∃ w, Matches z w := by
  let A := ∑' i, z.x i^2
  let B := ∑' i, z.y i^2
  let D := ∑' i, z.x i*z.y i
  have hx : HasSum (fun i => z.x i^2) A := h.1.hasSum
  have hy : HasSum (fun i => z.y i^2) B := h.2.hasSum
  have hm : HasSum (fun i => z.x i*z.y i) D := (product_sum z h).hasSum
  have ha : 0 ≤ A := hx.nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ B := hy.nonneg fun _ => sq_nonneg _
  have quad (t : ℝ) : 0 ≤ t^2*A + B - 2*t*D := by
    have u := (bilinear z hx hy hm t (-1) t (-1)).nonneg fun _ => mul_self_nonneg _
    linarith only [u]
  let c := D / Real.sqrt A
  have fact : Real.sqrt A * c = D ∧ 0 ≤ B-c^2 := by
    rcases ha.eq_or_lt with e|e
    · have eq : D = 0 := by
        by_contra dn
        have u := quad ((B+1)/(2*D))
        rw [← e,mul_zero,zero_add] at u
        have f : 2*((B+1)/(2*D))*D = B+1 := by field_simp
        linarith only [u,f]
      simp [c,eq,hb]
    · have pos := Real.sqrt_pos.mpr e
      unfold c
      refine ⟨by field_simp,?_⟩
      rw [div_pow,Real.sq_sqrt ha]
      have u := quad (D/A)
      field_simp at u ⊢
      linarith only [u]
  let w : State (Fin 2) := ⟨![Real.sqrt A,0],![c,Real.sqrt (B-c^2)]⟩
  refine ⟨w,?_,?_,?_⟩
  · have t : a w = A := by simp [a,w,Fin.sum_univ_two,Real.sq_sqrt ha]
    rw [t]
    exact hx
  · have t : b w = B := by simp [b,w,Fin.sum_univ_two,Real.sq_sqrt fact.2]
    rw [t]
    exact hy
  · have t : d w = D := by simp [d,w,Fin.sum_univ_two,fact.1]
    rw [t]
    exact hm

variable {z : State I} {w : State (Fin 2)}

theorem Matches.intensity (h : Matches z w) : HasSum (fun i => dot z i i) (energy w) := by
  simpa only [dot,← pow_two,energy] using h.xx.add h.yy

theorem Matches.projections (h : Matches z w) (i : I) :
    HasSum (fun j => dot z i j*z.x j) (a w*z.x i+d w*z.y i) ∧
    HasSum (fun j => dot z i j*z.y j) (d w*z.x i+b w*z.y i) := by
  constructor
  · simpa [dot,mul_comm,add_comm] using bilinear z h.xx h.yy h.xy (z.x i) (z.y i) 1 0
  · simpa [dot,mul_comm,add_comm] using bilinear z h.xx h.yy h.xy (z.x i) (z.y i) 0 1

def transform (p q r s : ℝ) (v : State I) : State I :=
  ⟨fun i => p*v.x i+q*v.y i,fun i => r*v.x i+s*v.y i⟩

theorem Matches.linear (h : Matches z w) (p q r s : ℝ) :
    Matches (PhaseMoments.transform p q r s z) (PhaseMoments.transform p q r s w) := by
  have obs (u v t l : ℝ) :
      HasSum (fun i => (u*z.x i+v*z.y i)*(t*z.x i+l*z.y i))
        (∑ i, (u*w.x i+v*w.y i)*(t*w.x i+l*w.y i)) := by
    have e := bilinear w (A := a w) (B := b w) (D := d w)
      (hasSum_fintype _) (hasSum_fintype _) (hasSum_fintype _) u v t l
    rw [← e.unique (hasSum_fintype _)]
    exact bilinear z h.xx h.yy h.xy u v t l
  constructor
  · simpa only [PhaseMoments.transform,a,pow_two] using obs p q p q
  · simpa only [PhaseMoments.transform,b,pow_two] using obs r s r s
  · exact obs p q r s

theorem Matches.next (h : Matches z w) : Matches (advance z) (step w) := by
  have e : advance z = transform (a w/energy w) (d w/energy w)
      (d w/energy w) (b w/energy w) z := by
    simp only [advance,total,h.intensity.tsum_eq,transform,State.mk.injEq]
    constructor <;> funext i
    · rw [(h.projections i).1.tsum_eq]
      ring
    · rw [(h.projections i).2.tsum_eq]
      ring
  have f : step w = transform (a w/energy w) (d w/energy w)
      (d w/energy w) (b w/energy w) w := by
    simp only [step,transform,State.mk.injEq]
    constructor <;> funext i <;> ring
  rw [e,f]
  exact h.linear _ _ _ _

theorem Matches.all (h : Matches z w) (n : ℕ) : Matches (evolve z n) (run w n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

/-- The same two fixed initial modes work for the entire history.
Only intensities and second moments are matched. -/
theorem two_modes (v : State I) (h : Square v) :
    ∃ w : State (Fin 2), ∀ n : ℕ, Matches (evolve v n) (run w n) ∧
      total (evolve v n) = energy (run w n) := by
  obtain ⟨w,p⟩ := realise v h
  exact ⟨w,fun n => ⟨p.all n,(p.all n).intensity.tsum_eq⟩⟩

def reading (v : State I) (n : ℕ) :=
  indexOf (total (evolve v n)) (total (evolve v (n+1)))

/-- The finite intensity counter extends to arbitrary square-summable inputs
whose two principal powers are positive and distinct. -/
theorem count (v : State I) (h : Square v)
    (full : (∑' i, v.x i*v.y i)^2 < (∑' i, v.x i^2)*(∑' i, v.y i^2))
    (unequal : (∑' i, v.x i^2) ≠ (∑' i, v.y i^2) ∨ (∑' i, v.x i*v.y i) ≠ 0)
    (n : ℕ) : reading v n = reading v 0 + n := by
  obtain ⟨w,p⟩ := realise v h
  rw [p.xx.tsum_eq,p.yy.tsum_eq,p.xy.tsum_eq] at full unequal
  have hn : ¬ Balanced w := fun e => unequal.elim (· e.1) (· e.2)
  have lag : ∃ i j, current w i j ≠ 0 := by
    by_contra! e
    have u := currents w
    simp [e] at u
    linarith only [full,u]
  obtain ⟨i,j,e⟩ := lag
  have eq (k : ℕ) : reading v k = readingAt w k := by
    rw [reading,readingAt,total,total,(p.all k).intensity.tsum_eq,(p.all (k+1)).intensity.tsum_eq]
  rw [eq,eq,observable_count w hn e]

/-- A countably infinite example. Every labelled oscillator is active. -/
def tailModes : State ℕ := ⟨fun n => (1/2:ℝ)^n, fun n => (-1/2:ℝ)^n⟩

theorem infinite_witness :
    (∀ n, 0 < dot tailModes n n) ∧
    Square tailModes ∧
    (∃ w : State (Fin 2), ∀ n, total (evolve tailModes n) = energy (run w n)) ∧
    (∀ n, reading tailModes n = reading tailModes 0 + n) := by
  have geom (r c : ℝ) (hr : |r| < 1) (hc : (1-r)⁻¹ = c) :
      HasSum (fun n : ℕ => r^n) c := by
    rw [← hc]
    exact hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs])
  have hx : HasSum (fun i => tailModes.x i ^ 2) (4/3) :=
    (geom (1/4) (4/3) (by norm_num) (by norm_num)).congr_fun fun n => by
      simp only [tailModes]
      rw [← pow_mul,mul_comm n,pow_mul]
      norm_num
  have hy : HasSum (fun i => tailModes.y i ^ 2) (4/3) :=
    (geom (1/4) (4/3) (by norm_num) (by norm_num)).congr_fun fun n => by
      simp only [tailModes]
      rw [← pow_mul,mul_comm n,pow_mul]
      norm_num
  have hm : HasSum (fun i => tailModes.x i * tailModes.y i) (4/5) :=
    (geom (-1/4) (4/5) (by norm_num) (by norm_num)).congr_fun fun n => by
      simp only [tailModes,← mul_pow]
      norm_num
  have h : Square tailModes := ⟨hx.summable,hy.summable⟩
  obtain ⟨w,t⟩ := two_modes tailModes h
  refine ⟨fun n => ?_,h,⟨w,fun n => (t n).2⟩,count tailModes h ?_ ?_⟩
  · simp only [dot,tailModes,← pow_two]
    exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  · rw [hx.tsum_eq,hy.tsum_eq,hm.tsum_eq]
    norm_num
  · exact Or.inr (by rw [hm.tsum_eq]; norm_num)

/-- An intervention sets one specified amplitude to zero and leaves
every other amplitude unchanged. -/
def mute [DecidableEq I] (v : State I) (i : I) : State I :=
  ⟨fun j => if j = i then 0 else v.x j, fun j => if j = i then 0 else v.y j⟩

theorem mute_total [DecidableEq I] (v : State I) (h : Square v) (i : I) :
    total (mute v i) = total v - dot v i i := by
  obtain ⟨w,p⟩ := realise v h
  have u : HasSum (fun j => dot (mute v i) j j) (energy w - dot v i i) := by
    refine (p.intensity.sub (hasSum_ite_eq i (dot v i i))).congr_fun fun j => ?_
    by_cases e : j = i <;> simp [mute,dot,e]
  rw [total,total,u.tsum_eq,p.intensity.tsum_eq]

theorem tail_power (n : ℕ) : dot tailModes n n = 2*(1/4:ℝ)^n := by
  simp only [dot,tailModes,← mul_pow]
  norm_num
  ring

/-- The first m removals are separated by at least the final adjacent
spacing. Any list of fewer than m predicted totals misses one intervention
even at a positive tolerance below half that spacing. -/
theorem finite_test {J : Type*} [Fintype J] (predict : J → ℝ)
    (m : ℕ) (size : Fintype.card J < m) {ε : ℝ} (small : 2*ε < 3/2*(1/4:ℝ)^(m-2)) :
    ∃ n : Fin m, ∀ j : J, ε < |total (mute tailModes n.val) - predict j| := by
  have mono : StrictAnti (fun k : ℕ => (1/4:ℝ)^k) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have sep (n l : Fin m) (p : n < l) :
      2*ε < total (mute tailModes l.val) - total (mute tailModes n.val) := by
    have a : n.val ≤ m-2 := by omega
    have b : n.val+1 ≤ l.val := p
    have u : (1/4:ℝ)^l.val ≤ (1/4:ℝ)^(n.val+1) := mono.antitone b
    have v : (1/4:ℝ)^(m-2) ≤ (1/4:ℝ)^n.val := mono.antitone a
    rw [pow_succ] at u
    rw [mute_total tailModes infinite_witness.2.1,mute_total tailModes infinite_witness.2.1,
      tail_power,tail_power]
    linarith only [u,v,small]
  by_contra! bad
  choose f hf using bad
  have diff (n l : Fin m) (p : n < l) : f n ≠ f l := by
    intro e
    have h := (abs_le.mp (hf n)).1
    rw [e] at h
    linarith only [sep n l p,h,(abs_le.mp (hf l)).2]
  have inj : Function.Injective f := by
    intro n l eq
    rcases lt_trichotomy n l with a|a|a
    · exact (diff n l a eq).elim
    · exact a
    · exact (diff l n a eq.symm).elim
  have u := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at u
  exact size.not_ge u

/-- No finite family with one removal action per mode reproduces all
interventions. The apparatus needs independent access to the modes. -/
theorem separates {J : Type*} [Fintype J] [DecidableEq J] (v : State J) :
    ∃ n : ℕ, ∀ j : J, total (mute tailModes n) ≠ total (mute v j) := by
  obtain ⟨n,h⟩ := finite_test (fun j => total (mute v j)) (Fintype.card J + 1)
    (Nat.lt_succ_self _) (ε := 0) (by rw [mul_zero]; positivity)
  exact ⟨n.val,fun j => sub_ne_zero.mp (abs_pos.mp (h j))⟩

/-- For this rule two positive consecutive readings fix all future
totals. This comparison is between potentially different index sets. -/
theorem forecast {J : Type*} (u : State I) (v : State J) (hu : Square u) (hv : Square v)
    (hp : 0 < total u) (e : total u = total v) (f : total (advance u) = total (advance v))
    (n : ℕ) : total (evolve u n) = total (evolve v n) := by
  obtain ⟨x,m⟩ := two_modes u hu
  obtain ⟨y,k⟩ := two_modes v hv
  have a0 : total u = energy x := (m 0).2
  have b0 : total v = energy y := (k 0).2
  have a1 : total (advance u) = energy (step x) := (m 1).2
  have b1 : total (advance v) = energy (step y) := (k 1).2
  have p : 0 < energy x := a0 ▸ hp
  have q : 0 < energy y := (e.trans b0) ▸ hp
  have eq (i : ℕ) : energy (run x i) = energy (run y i) ∧
      energy (step (run x i)) = energy (step (run y i)) := by
    induction i with
    | zero => exact ⟨a0.symm.trans (e.trans b0),a1.symm.trans (f.trans b1)⟩
    | succ i ih =>
      have t := three_readings (run x i) (run_positive x p i)
      have s := three_readings (run y i) (run_positive y q i)
      rw [ih.1,ih.2] at t
      have r := run_positive y q i
      have d := step_positive _ r
      refine ⟨ih.2,?_⟩
      exact sub_right_injective (mul_left_cancel₀ (show 9*energy (run y i)*energy (step (run y i)) ≠ 0 by positivity)
        (t.trans s.symm))
  exact (m n).2.trans ((eq n).1.trans (k n).2.symm)

end Unification.PhaseMoments

#print axioms Unification.PhaseMoments.product_sum
#print axioms Unification.PhaseMoments.bilinear
#print axioms Unification.PhaseMoments.realise
#print axioms Unification.PhaseMoments.Matches.intensity
#print axioms Unification.PhaseMoments.Matches.projections
#print axioms Unification.PhaseMoments.Matches.linear
#print axioms Unification.PhaseMoments.Matches.next
#print axioms Unification.PhaseMoments.Matches.all
#print axioms Unification.PhaseMoments.two_modes
#print axioms Unification.PhaseMoments.count
#print axioms Unification.PhaseMoments.infinite_witness
#print axioms Unification.PhaseMoments.mute_total
#print axioms Unification.PhaseMoments.tail_power
#print axioms Unification.PhaseMoments.finite_test
#print axioms Unification.PhaseMoments.separates
#print axioms Unification.PhaseMoments.forecast
