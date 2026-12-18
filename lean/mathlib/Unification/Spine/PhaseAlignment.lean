import Unification.Spine.ChannelSelection

/-!
# From a phase comparison to two observable sums

One event replaces each real quadrature pair by the mean of its
projections on the ensemble, weighted by squared amplitude. This is
a specified relaxation rule. A finite centred ensemble with unequal
principal powers selects two opposite signs in the limit. The index
counts updates without assigning them any duration.
-/

noncomputable section
namespace Unification.PhaseAlignment
open Filter Topology

variable {I : Type*}

structure State (I : Type*) where
  x : I → ℝ
  y : I → ℝ

def dot (z : State I) (i j : I) := z.x i*z.x j + z.y i*z.y j
def current (z : State I) (i j : I) := z.x i*z.y j - z.y i*z.x j
def mag (z : State I) (i : I) := Real.sqrt (dot z i i)
def response (z : State I) (i j : I) := (mag z i*mag z j-dot z i j)/2

def turn (c s : ℝ) (z : State I) : State I :=
  ⟨fun i => c*z.x i+s*z.y i, fun i => c*z.y i-s*z.x i⟩

theorem dot_turn (z : State I) {c s : ℝ} (h : c^2+s^2=1) (i j : I) :
    dot (turn c s z) i j = dot z i j := by
  simp only [dot,turn]
  linarith only [congrArg (fun t => t*(z.x i*z.x j+z.y i*z.y j)) h]

theorem response_turn (z : State I) {c s : ℝ} (h : c^2+s^2=1) (i j : I) :
    response (turn c s z) i j = response z i j := by
  simp only [response,mag,dot_turn z h]

theorem lag_identity (z : State I) (i j : I) :
    dot z i j ^ 2 + current z i j ^ 2 = dot z i i * dot z j j := by
  unfold dot current
  ring

section Finite
variable [Fintype I]

def a (z : State I) := ∑ i, z.x i ^ 2
def b (z : State I) := ∑ i, z.y i ^ 2
def d (z : State I) := ∑ i, z.x i * z.y i
def energy (z : State I) := a z+b z
def Centred (z : State I) := (∑ i, z.x i) = 0 ∧ (∑ i, z.y i) = 0
def Balanced (z : State I) := a z = b z ∧ d z = 0

theorem powers (z : State I) : 0 ≤ a z ∧ 0 ≤ b z :=
  ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

theorem centred_turn (z : State I) (h : Centred z) (c s : ℝ) : Centred (turn c s z) := by
  simp only [Centred,turn,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    h.1,h.2,mul_zero,add_zero,sub_zero,and_self]

theorem moments (z : State I) (c s : ℝ) :
    a (turn c s z) = c^2*a z + s^2*b z + 2*c*s*d z ∧
    b (turn c s z) = c^2*b z + s^2*a z - 2*c*s*d z ∧
    d (turn c s z) = (c^2-s^2)*d z - c*s*(a z-b z) := by
  simp only [a,b,d,turn,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine ⟨?_,?_,?_⟩ <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem energy_turn (z : State I) {c s : ℝ} (h : c^2+s^2=1) :
    energy (turn c s z) = energy z := by
  obtain ⟨e,f,_⟩ := moments z c s
  unfold energy
  linarith only [e,f,congrArg (fun t => t*(a z+b z)) h]

/-- A principal frame exists without a supplied direction. -/
theorem axes (z : State I) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ d (turn c s z) = 0 := by
  by_cases e : d z = 0
  · exact ⟨1,0,by norm_num,by rw [(moments z 1 0).2.2,e]; ring⟩
  let w := a z-b z
  let t := Real.sqrt (w^2+4*d z^2)
  let u := t+w
  let v := 2*d z
  have et : t^2 = w^2+4*d z^2 := Real.sq_sqrt (by positivity)
  have ev : v ≠ 0 := mul_ne_zero (by norm_num) e
  let r := Real.sqrt (u^2+v^2)
  have pr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have er : r^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have q : (u^2-v^2)*d z = u*v*(a z-b z) := by
    change (u^2-v^2)*d z = u*v*w
    unfold u v
    linarith only [congrArg (fun k => k*d z) et]
  refine ⟨u/r,v/r,?_,?_⟩
  · field_simp
    linarith only [er]
  · rw [(moments z _ _).2.2]
    field_simp
    linarith only [q]

theorem principal (z : State I) (h : ¬ Balanced z) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ d (turn c s z) = 0 ∧ b (turn c s z) < a (turn c s z) := by
  obtain ⟨c,s,hcs,e⟩ := axes z
  obtain ⟨p,q,u⟩ := moments z c s
  have f : a (turn c s z) ≠ b (turn c s z) := by
    intro eq
    have r : (c^2-s^2)*(a z-b z)+4*c*s*d z = 0 := by linarith only [p,q,eq]
    have v : (c^2-s^2)*d z-c*s*(a z-b z) = 0 := by linarith only [u,e]
    have w : (c^2-s^2)^2+4*(c*s)^2=1 := by
      linarith only [congrArg (fun t => t^2) hcs]
    apply h
    constructor
    · linarith only [congrArg (fun t => t*(a z-b z)) w,congrArg (fun t => (c^2-s^2)*t) r,
        congrArg (fun t => 4*c*s*t) v]
    · linarith only [congrArg (fun t => t*d z) w,congrArg (fun t => c*s*t) r,
        congrArg (fun t => (c^2-s^2)*t) v]
  rcases lt_or_gt_of_ne f with lt | gt
  · obtain ⟨p',q',u'⟩ := moments z (-s) c
    exact ⟨-s,c,by linarith,by linarith only [u',u,e],by linarith only [p,q,p',q',lt]⟩
  · exact ⟨c,s,hcs,e,gt⟩

/-- Mean projection across occupied modes. Division by zero at the
    zero state gives zero in Lean. All ratios below require positive power. -/
def step (z : State I) : State I :=
  ⟨fun i => (a z*z.x i+d z*z.y i)/energy z,
   fun i => (d z*z.x i+b z*z.y i)/energy z⟩

theorem interactions (z : State I) (i : I) :
    (step z).x i = (∑ j, dot z i j*z.x j)/energy z ∧
    (step z).y i = (∑ j, dot z i j*z.y j)/energy z := by
  unfold step a b d
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  constructor <;> congr 1 <;> exact Finset.sum_congr rfl fun j _ => by unfold dot; ring

theorem step_turn (z : State I) {c s : ℝ} (h : c^2+s^2=1) :
    step (turn c s z) = turn c s (step z) := by
  obtain ⟨p,q,u⟩ := moments z c s
  have et := energy_turn z h
  simp only [step,turn,State.mk.injEq] at *
  constructor <;> funext i
  · rw [p,u,et]
    simp only [← mul_div_assoc,← add_div]
    congr 1
    linarith only [congrArg (fun t => t*(c*(a z*z.x i+d z*z.y i)+s*(d z*z.x i+b z*z.y i))) h]
  · rw [q,u,et]
    simp only [← mul_div_assoc,← sub_div]
    congr 1
    linarith only [congrArg (fun t => t*(c*(d z*z.x i+b z*z.y i)-s*(a z*z.x i+d z*z.y i))) h]

def scaleXY (u v : ℝ) (z : State I) : State I :=
  ⟨fun i => u*z.x i, fun i => v*z.y i⟩

theorem scaled (z : State I) (u v : ℝ) :
    a (scaleXY u v z) = u^2 * a z ∧ b (scaleXY u v z) = v^2 * b z ∧
    d (scaleXY u v z) = u*v*d z := by
  simp only [a,b,d,scaleXY,mul_pow,Finset.mul_sum,true_and]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem aligned_step (z : State I) (hd : d z = 0) :
    step z = scaleXY (a z/energy z) (b z/energy z) z := by
  simp only [step,scaleXY,hd,zero_mul,zero_add,add_zero,State.mk.injEq]
  constructor <;> funext i <;> ring

theorem aligned_powers (z : State I) (hd : d z = 0) :
    a (step z) = a z^3/energy z^2 ∧ b (step z) = b z^3/energy z^2 ∧ d (step z) = 0 := by
  rw [aligned_step z hd]
  obtain ⟨p,q,u⟩ := scaled z (a z/energy z) (b z/energy z)
  rw [p,q,u,hd]
  exact ⟨by ring,by ring,by ring⟩

/-- An ensemble with equal principal powers has no preferred axis.
    Its phases do not change. Even so it loses three quarters of its norm squared. -/
theorem balanced_control (z : State I) (h : Balanced z) (hp : 0 < energy z) :
    step z = scaleXY (1/2) (1/2) z ∧ energy (step z) = energy z/4 := by
  have eq : a z / energy z = 1/2 := (div_eq_iff hp.ne').mpr (by unfold energy; linarith [h.1])
  have s : step z = scaleXY (1/2) (1/2) z := by
    rw [aligned_step z h.2,← h.1,eq]
  obtain ⟨p,q,_⟩ := scaled z (1/2) (1/2)
  exact ⟨s,by rw [s]; unfold energy; rw [p,q]; ring⟩

theorem currents (z : State I) :
    (∑ i, ∑ j, current z i j ^ 2) = 2*(a z*b z-d z^2) := by
  have e (i : I) : (∑ j, current z i j ^ 2) =
      z.x i^2*b z + z.y i^2*a z - 2*(z.x i*z.y i)*d z := by
    simp only [a,b,d,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold current; ring
  simp_rw [e, mul_assoc (2:ℝ) _ (d z)]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.sum_mul]
  change a z*b z+b z*a z-2*(d z*d z) = _
  ring

/-- Exact loss of the specified squared-amplitude budget. Calling this
    loss heat would require a model of the degrees of freedom receiving it. -/
theorem loss (z : State I) (hp : 0 < energy z) :
    energy z - energy (step z) = 3*(∑ i, ∑ j, current z i j ^ 2)/(2*energy z) := by
  have sq (U V : ℝ) :
      (∑ i, ((U*z.x i+V*z.y i)/energy z)^2)*energy z^2 =
        U^2*a z + 2*U*V*d z + V^2*b z := by
    simp only [a,b,d,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  have t : energy (step z)*energy z^2 =
      (a z^2*a z + 2*a z*d z*d z + d z^2*b z) +
      (d z^2*a z + 2*d z*b z*d z + b z^2*b z) := by
    change (a (step z)+b (step z))*energy z^2 = _
    rw [add_mul]
    exact congrArg₂ (· + ·) (sq (a z) (d z)) (sq (d z) (b z))
  rw [currents]
  field_simp
  apply mul_right_cancel₀ hp.ne'
  unfold energy at t ⊢
  linarith only [t]

def run (z : State I) : ℕ → State I
  | 0 => z
  | n+1 => step (run z n)

theorem run_turn (z : State I) {c s : ℝ} (h : c^2+s^2=1) (n : ℕ) :
    run (turn c s z) n = turn c s (run z n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,step_turn _ h,run]

def ratio (z : State I) := b z / a z

theorem ratio_step (z : State I) (hd : d z = 0) (ha : 0 < a z) :
    ratio (step z) = ratio z ^ 3 := by
  obtain ⟨p,q,_⟩ := aligned_powers z hd
  have u : 0 < energy z := add_pos_of_pos_of_nonneg ha (powers z).2
  unfold ratio
  rw [q,p]
  field_simp

theorem evolution (z : State I) (hd : d z = 0) (ha : 0 < a z) (n : ℕ) :
    d (run z n) = 0 ∧ 0 < a (run z n) ∧ ratio (run z n) = ratio z ^ (3^n) := by
  induction n with
  | zero => simpa [run] using And.intro hd ha
  | succ n ih =>
    obtain ⟨e,f,g⟩ := ih
    have u : 0 < energy (run z n) := add_pos_of_pos_of_nonneg f (powers _).2
    obtain ⟨p,_,r⟩ := aligned_powers _ e
    rw [run,ratio_step _ e f,g,pow_succ (3:ℕ) n,← pow_mul]
    exact ⟨r,by rw [p]; positivity,rfl⟩

/-! ### Convergence without renormalising the output -/

def keep (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => keep r n / (1+r^(3^n))

def fade (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => fade r n * (r^(3^n)/(1+r^(3^n)))

theorem retained_bound {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (n : ℕ) :
    0 < keep r n ∧ keep r n ≤ 1 ∧ 1-r ≤ keep r n * (1-r^(3^n)) := by
  induction n with
  | zero => simp [keep]
  | succ n ih =>
    let u := r^(3^n)
    have h : 0 ≤ u := by unfold u; positivity
    have e : 0 < 1+u := by positivity
    rw [keep,pow_succ (3:ℕ) n,pow_mul]
    refine ⟨div_pos ih.1 e,(div_le_self ih.1.le (by linarith : 1 ≤ 1+u)).trans ih.2.1,?_⟩
    change 1-r ≤ keep r n/(1+u)*(1-u^3)
    apply ih.2.2.trans
    change keep r n*(1-u) ≤ _
    rw [div_mul_eq_mul_div,le_div_iff₀ e]
    have le : u ≤ 1 := pow_le_one₀ hr hu.le
    linarith only [mul_nonneg ih.1.le (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr le))]

theorem amplitude_limits {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    ∃ m : ℝ, 1-r ≤ m ∧ 0 < m ∧ Tendsto (keep r) atTop (𝓝 m) ∧
      Tendsto (fade r) atTop (𝓝 0) := by
  have low (n : ℕ) : 1-r ≤ keep r n := by
    obtain ⟨hp,_,hb⟩ := retained_bound hr hu n
    exact hb.trans (mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity)))
  have anti : Antitone (keep r) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [keep]
    exact div_le_self (retained_bound hr hu n).1.le (le_add_of_nonneg_right (by positivity))
  have lim := tendsto_atTop_ciInf anti
    (show BddBelow (Set.range (keep r)) from ⟨1-r,by rintro _ ⟨n,rfl⟩; exact low n⟩)
  have p := ge_of_tendsto lim (Eventually.of_forall low)
  have b (n : ℕ) : 0 ≤ fade r n ∧ fade r n ≤ 1 := by
    induction n with
    | zero => simp [fade]
    | succ n ih =>
      rw [fade]
      exact ⟨mul_nonneg ih.1 (by positivity),
        (mul_le_of_le_one_right ih.1 (div_le_one_of_le₀
          (le_add_of_nonneg_left zero_le_one) (by positivity))).trans ih.2⟩
  refine ⟨_,p,(sub_pos.mpr hu).trans_le p,lim,?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  have up : Tendsto (fun n : ℕ => r^(3^n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hu).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3:ℕ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (fun n => (b (n+1)).1)
  intro n
  change fade r (n+1) ≤ r^(3^n)
  rw [fade]
  exact (mul_le_of_le_one_left (by positivity) (b n).2).trans
    (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem factors (z : State I) (hd : d z = 0) (ha : 0 < a z) (n : ℕ) (i : I) :
    (run z n).x i = keep (ratio z) n*z.x i ∧ (run z n).y i = fade (ratio z) n*z.y i := by
  induction n with
  | zero => simp [run,keep,fade]
  | succ n ih =>
    obtain ⟨e,p,eq⟩ := evolution z hd ha n
    have en : 0 < energy (run z n) := add_pos_of_pos_of_nonneg p (powers _).2
    have h : 0 < 1+ratio (run z n) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (powers _).2 p.le)
    have m : a (run z n)/energy (run z n) = 1/(1+ratio (run z n)) := by
      rw [div_eq_div_iff en.ne' h.ne']
      unfold energy ratio
      field_simp
    have q : b (run z n)/energy (run z n) =
        ratio (run z n)/(1+ratio (run z n)) := by
      rw [div_eq_div_iff en.ne' h.ne']
      unfold energy ratio
      field_simp
    rw [run,aligned_step _ e,m,q,eq,keep,fade]
    simp only [scaleXY,ih.1,ih.2]
    constructor <;> ring

/-- With unequal principal powers, a nonzero part of the original
    dominant amplitude survives. The common scale is chosen by the dynamics. -/
theorem locks (z : State I) (hd : d z = 0) (gt : b z < a z) :
    ∃ m : ℝ, 1-ratio z ≤ m ∧ 0 < m ∧ ∀ i,
      Tendsto (fun n => (run z n).x i) atTop (𝓝 (m*z.x i)) ∧
      Tendsto (fun n => (run z n).y i) atTop (𝓝 0) := by
  have p := (powers z).2.trans_lt gt
  obtain ⟨m,bound,pos,km,fm⟩ := amplitude_limits
    (div_nonneg (powers z).2 p.le) ((div_lt_one p).mpr gt)
  refine ⟨m,bound,pos,fun i => ?_⟩
  simp_rw [(factors z hd p _ i).1,(factors z hd p _ i).2]
  exact ⟨km.mul_const _,by simpa [ratio] using fm.mul_const (z.y i)⟩

end Finite

/-! ### A response read directly from phase contrasts -/

open ChannelSelection

theorem dot_self (z : State I) (i : I) : 0 ≤ dot z i i :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem dot_bound (z : State I) (i j : I) : |dot z i j| ≤ mag z i * mag z j := by
  unfold mag
  rw [← Real.sqrt_mul (dot_self _ _),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith only [lag_identity z i j,sq_nonneg (current z i j)])

def kernel (z : State I) : Kernel I where
  K := response z
  symm i j := by unfold response dot; ring
  nn i j := div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (dot_bound _ _ _))) (by norm_num)
  single i := by
    unfold response mag
    rw [← pow_two,Real.sq_sqrt (dot_self _ _),sub_self,zero_div]

def line (w : I → ℝ) : State I := ⟨w,fun _ => 0⟩
def posPart (t : ℝ) := (|t|+t)/2
def negPart (t : ℝ) := (|t|-t)/2

theorem line_formula (w : I → ℝ) (i j : I) :
    (kernel (line w)).K i j =
      posPart (w i)*negPart (w j) + negPart (w i)*posPart (w j) := by
  have e (k : I) : mag (line w) k = |w k| := by
    simp only [mag,dot,line,zero_mul,add_zero]
    rw [← pow_two,Real.sqrt_sq_eq_abs]
  change response (line w) i j = _
  rw [response,e,e]
  simp only [line,dot,posPart,negPart]
  ring

/-- The family of additive probes is constructed from the limiting
    signs. It is not a hypothesis on the original oscillators. -/
def detectors (w : I → ℝ) : Probes (kernel (line w)) Ratio :=
  realise _ (fun i => posPart (w i)) (fun i => negPart (w i))
    (fun i => by unfold posPart; linarith [neg_le_abs (w i)])
    (fun i => by unfold negPart; linarith [le_abs_self (w i)]) (line_formula w)

def gain (w : I → ℝ) (g : ℝ) (i : I) : ℝ := if 0 < w i then g else 1/g

theorem preserved (w : I → ℝ) {g : ℝ} (hg : 1 < g) (i j : I) :
    gain w g i * gain w g j * (kernel (line w)).K i j = (kernel (line w)).K i j := by
  have gp : 0 < g := by linarith
  rw [line_formula]
  unfold gain
  split
  next hi =>
    split
    next hj => simp [negPart,abs_of_pos hi,abs_of_pos hj]
    next => rw [mul_one_div,div_self gp.ne',one_mul]
  next hi =>
    split
    next => rw [one_div,inv_mul_cancel₀ gp.ne',one_mul]
    next hj => simp [posPart,abs_of_nonpos (not_lt.mp hi),abs_of_nonpos (not_lt.mp hj)]

def changeOfSigns (w : I → ℝ) {g : ℝ} (hg : 1 < g) {i j : I}
    (hi : 0 < w i) (hj : w j < 0) : Change (kernel (line w)) where
  g := gain w g
  pos k := by
    have p : 0 < g := by linarith
    unfold gain
    split <;> positivity
  keep := preserved w hg
  a := i
  b := j
  amplified := by simpa [gain,hi] using hg
  signal := by
    rw [line_formula]
    simp only [posPart,negPart,abs_of_pos hi,abs_of_neg hj]
    nlinarith [mul_neg_of_pos_of_neg hi hj]

variable [Fintype I]

theorem both_signs (z : State I) (hz : Centred z) (ha : 0 < a z) :
    (∃ i, 0 < z.x i) ∧ ∃ j, z.x j < 0 := by
  have impossible (h : ∀ i, z.x i = 0) : False := by simp [a,h] at ha
  constructor
  · by_contra! h
    have zero : (∑ i, -z.x i) = 0 := by rw [Finset.sum_neg_distrib,hz.1,neg_zero]
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (h i))).mp zero
    exact impossible fun i => neg_eq_zero.mp (e i (Finset.mem_univ i))
  · by_contra! h
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hz.1
    exact impossible fun i => e i (Finset.mem_univ i)

theorem response_limit (z : State I) (w : I → ℝ)
    (h : ∀ i, Tendsto (fun n => (run z n).x i) atTop (𝓝 (w i)) ∧
      Tendsto (fun n => (run z n).y i) atTop (𝓝 0)) (i j : I) :
    Tendsto (fun n => response (run z n) i j) atTop (𝓝 ((kernel (line w)).K i j)) := by
  have dp (k l : I) : Tendsto (fun n => dot (run z n) k l) atTop (𝓝 (dot (line w) k l)) :=
    ((h k).1.mul (h l).1).add ((h k).2.mul (h l).2)
  exact (((dp i i).sqrt.mul (dp j j).sqrt).sub (dp i j)).div_const 2

/-- A non-isotropic centred ensemble produces the two probe hypotheses
    in the limit. The numerical gain is free, not selected by settling. -/
theorem selection (z : State I) (hz : Centred z) (hn : ¬ Balanced z) :
    ∃ w : I → ℝ, (∑ i, w i) = 0 ∧ (∃ i, 0 < w i) ∧ (∃ j, w j < 0) ∧
      (∀ i j, Tendsto (fun n => response (run z n) i j) atTop (𝓝 ((kernel (line w)).K i j))) ∧
      Nonempty (Probes (kernel (line w)) Ratio) ∧
      ∀ g : ℝ, 1 < g → ∃ G : Change (kernel (line w)), G.g G.a = g := by
  obtain ⟨c,s,u,hd,gt⟩ := principal z hn
  let v := turn c s z
  have h := centred_turn z hz c s
  obtain ⟨⟨i,p⟩,⟨j,q⟩⟩ := both_signs v h ((powers v).2.trans_lt gt)
  obtain ⟨m,_,hm,lim⟩ := locks v hd gt
  let w := fun i => m*v.x i
  have a0 : 0 < w i := mul_pos hm p
  have b0 : w j < 0 := mul_neg_of_pos_of_neg hm q
  refine ⟨w,by unfold w; rw [← Finset.mul_sum,h.1,mul_zero],⟨i,a0⟩,⟨j,b0⟩,?_,
    ⟨detectors w⟩,?_⟩
  · intro k l
    have e := response_limit v w lim k l
    unfold v at e
    simp_rw [run_turn z u,response_turn _ u] at e
    exact e
  · intro g hg
    exact ⟨changeOfSigns w hg a0 b0,by simp [changeOfSigns,gain,a0]⟩

/-! ### Finite observations versus the exact limit -/

omit [Fintype I] in
theorem dim_zero (z : State I) {i j : I} (h : (kernel z).K i j = 0) :
    current z i j = 0 ∧ 0 ≤ dot z i j := by
  change response z i j = 0 at h
  unfold response at h
  have e : dot z i j = mag z i * mag z j := by linarith only [h]
  have w : dot z i j ^ 2 = dot z i i*dot z j j := by
    rw [e,mul_pow,mag,mag,Real.sq_sqrt (dot_self _ _),Real.sq_sqrt (dot_self _ _)]
  exact ⟨sq_eq_zero_iff.mp (by linarith only [lag_identity z i j,w]),
    by rw [e]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩

omit [Fintype I] in
theorem lit (z : State I) {i j : I} (h : 0 < (kernel z).K i j) : 0 < dot z i i := by
  by_contra! e
  have a := le_antisymm e (dot_self z i)
  have u := dot_bound z i j
  change 0 < response z i j at h
  rw [response] at h
  unfold mag at h u
  rw [a,Real.sqrt_zero,zero_mul] at h u
  linarith only [h,u,neg_le_abs (dot z i j)]

omit [Fintype I] in
theorem current_relation (z : State I) (i j k : I) :
    current z i k*dot z j j =
      current z i j*dot z j k + current z j k*dot z i j := by
  unfold current dot
  ring

/-- A centred ensemble with an exact gain symmetry has zero pair
    currents. The proof uses only the symmetry, not the common probes. -/
theorem collinear (z : State I) (hc : Centred z) (G : Change (kernel z)) (i j : I) :
    current z i j = 0 := by
  let u := G.a
  let v := G.b
  have uv : 0 < (kernel z).K u v := G.signal
  have vv : 0 < dot z v v := lit z (i := v) (j := u) (by rw [(kernel z).symm]; exact uv)
  have alt (k : I) : current z u k = 0 ∨ (current z v k = 0 ∧ 0 ≤ dot z v k) := by
    rcases ((kernel z).nn u k).eq_or_lt with e | p
    · exact Or.inl (dim_zero z e.symm).1
    rcases ((kernel z).nn v k).eq_or_lt with e | q
    · exact Or.inr (dim_zero z e.symm)
    exact False.elim (distinct G (same G p q))
  have nn (k : I) : 0 ≤ current z u k*current z u v := by
    rcases alt k with e | ⟨e,r⟩
    · rw [e,zero_mul]
    have eq := current_relation z u v k
    rw [e,zero_mul,add_zero] at eq
    apply nonneg_of_mul_nonneg_right _ vv
    linarith only [congrArg (fun t => t*current z u v) eq,mul_nonneg (sq_nonneg (current z u v)) r]
  have zero : ∑ k, current z u k*current z u v = 0 := by
    rw [← Finset.sum_mul]
    simp only [current,Finset.sum_sub_distrib,← Finset.mul_sum,hc.1,hc.2,mul_zero,sub_zero,zero_mul]
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp zero v (Finset.mem_univ v)
  have f (k : I) : current z u k = 0 := by
    rcases alt k with h | ⟨h,_⟩
    · exact h
    have r := current_relation z u v k
    rw [mul_self_eq_zero.mp e,h,zero_mul,zero_mul,add_zero] at r
    exact (mul_eq_zero.mp r).resolve_right vv.ne'
  have r := current_relation z i u j
  rw [show current z i u = -current z u i by unfold current; ring,f i,f j] at r
  exact (mul_eq_zero.mp (show current z i j*dot z u u = 0 by simpa using r)).resolve_right
    (lit z uv).ne'

theorem centred_step (z : State I) (hc : Centred z) : Centred (step z) := by
  simp only [Centred,step,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    hc.1,hc.2,mul_zero,add_zero,zero_mul,and_self]

theorem current_step (z : State I) (i j : I) :
    current (step z) i j = ((a z*b z-d z^2)/energy z^2) * current z i j := by
  simp only [step,current]
  ring

theorem signal_persists (z : State I) {i j : I} (h : current z i j ≠ 0) :
    current (step z) i j ≠ 0 := by
  have p : 0 < ∑ i, ∑ j, current z i j ^ 2 :=
    Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero h⟩⟩
  rw [currents] at p
  have dpos : 0 < a z*b z-d z^2 := by linarith
  have ep : 0 < energy z := by
    have r : 0 < a z := pos_of_mul_pos_left (by linarith [sq_nonneg (d z)] :
      0 < a z*b z) (powers z).2
    exact add_pos_of_pos_of_nonneg r (powers z).2
  rw [current_step]
  exact mul_ne_zero (div_pos dpos (sq_pos_of_pos ep)).ne' h

theorem finite_obstruction (z : State I) (hc : Centred z)
    {i j : I} (h : current z i j ≠ 0) (n : ℕ) :
    ¬ Nonempty (Change (kernel (run z n))) := by
  have e : Centred (run z n) ∧ current (run z n) i j ≠ 0 := by
    induction n with
    | zero => exact ⟨hc,h⟩
    | succ n ih => exact ⟨centred_step _ ih.1,signal_persists _ ih.2⟩
  rintro ⟨g⟩
  exact e.2 (collinear _ e.1 g i j)

/-! ### Tests using only the total intensity -/

theorem step_positive (z : State I) (hp : 0 < energy z) : 0 < energy (step z) := by
  have h := loss z hp
  rw [currents] at h
  have t : (energy z-energy (step z))*energy z = 3*(a z*b z-d z^2) := by
    field_simp at h
    linarith only [h]
  apply pos_of_mul_pos_left _ hp.le
  have u : 0 < energy z^2 := sq_pos_of_pos hp
  unfold energy at u t ⊢
  linarith only [t,u,sq_nonneg (a z-b z),sq_nonneg (d z)]

theorem run_positive (z : State I) (hz : 0 < energy z) (n : ℕ) :
    0 < energy (run z n) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact step_positive _ ih

/-- A test with no phase fit or free rate parameter. It involves
    only the total intensities at three successive events. -/
theorem three_readings (z : State I) (hp : 0 < energy z) :
    9*energy z*energy (step z)*(energy (step z)-energy (step (step z))) =
      (energy z-energy (step z))^3 := by
  have h := step_positive z hp
  have e : (∑ i, ∑ j, current (step z) i j ^ 2) =
      ((a z*b z-d z^2)/energy z^2)^2 * (∑ i, ∑ j, current z i j ^ 2) := by
    simp only [current_step,mul_pow,Finset.mul_sum]
  rw [loss _ h,loss z hp,e,currents]
  field_simp
  ring

/-- In a principal frame, the double logarithm of the power ratio
    reads an event index up to an additive offset. Both axes must be lit. -/
def counter (z : State I) := Real.log (-Real.log (ratio z)) / Real.log 3

theorem count_events (z : State I) (hd : d z = 0)
    (hb : 0 < b z) (gt : b z < a z) (n : ℕ) :
    counter (run z n) = counter z + n := by
  have ha := hb.trans gt
  have hr : 0 < ratio z := div_pos hb ha
  have hu : ratio z < 1 := (div_lt_one ha).mpr gt
  have hn := neg_pos.mpr (Real.log_neg hr hu)
  have lp := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  unfold counter
  rw [(evolution z hd ha n).2.2,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_neg,Real.log_mul (by positivity) hn.ne',Real.log_pow]
  field_simp
  ring

/-- No regeneration is included. A register costing at least ε per
    event cannot be funded indefinitely by the amplitude lost here. -/
theorem paid_events (z : State I) {ε : ℝ} (he : 0 < ε) (n : ℕ)
    (charge : ∀ i < n, ε ≤ energy (run z i)-energy (run z (i+1))) :
    (n : ℝ) ≤ energy z / ε := by
  have e : (n:ℝ)*ε + energy (run z n) ≤ energy z := by
    induction n with
    | zero => simp [run]
    | succ k ih =>
      have p := ih (fun i h => charge i (by omega))
      rw [Nat.cast_succ]
      linarith only [p,charge k (by omega)]
  rw [le_div_iff₀ he]
  exact le_trans (le_add_of_nonneg_right (add_nonneg (powers _).1 (powers _).2)) e

/-- Even if only some events are counted, any fixed resolution sees
    only finitely many releases. The ordinal above can continue to grow. -/
theorem finite_visible (z : State I) (hp : 0 < energy z) {ε : ℝ} (he : 0 < ε) :
    Set.Finite {n : ℕ | ε ≤ energy (run z n)-energy (run z (n+1))} := by
  have p := run_positive z hp
  let f := fun n => energy (run z n)
  have anti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    apply sub_nonneg.mp
    change 0 ≤ energy (run z n)-energy (step (run z n))
    rw [loss _ (p n)]
    have u := p n
    positivity
  have l := tendsto_atTop_ciInf anti
    (show BddBelow (Set.range f) from ⟨0,by rintro _ ⟨n,rfl⟩; exact (p n).le⟩)
  have h := l.sub ((tendsto_add_atTop_iff_nat 1).mpr l)
  rw [sub_self] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun ge => (hN n ge).not_ge hn

/-! ### The local optimisation and its cost -/

/-- A candidate new amplitude (u,v) tries to retain the in-phase
    projection of i against each old j while damping its quadrature.
    Equal weight for these two penalties is an assumption. -/
def penalty (z : State I) (i : I) (u v : ℝ) :=
  ∑ j, ((u*z.x j+v*z.y j-dot z i j)^2 + (u*z.y j-v*z.x j)^2)

theorem expand_penalty (z : State I) (i : I) (u v : ℝ) :
    penalty z i u v = (u^2+v^2)*energy z - 2*u*(∑ j, dot z i j*z.x j)
      - 2*v*(∑ j, dot z i j*z.y j) + ∑ j, dot z i j ^ 2 := by
  simp only [penalty,energy,a,b,← Finset.sum_add_distrib,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact excess above the optimum. There is a unique minimiser when
    total intensity is positive. -/
theorem best_response (z : State I) (hp : 0 < energy z) (i : I) (u v : ℝ) :
    penalty z i u v - penalty z i ((step z).x i) ((step z).y i) =
      energy z*((u-(step z).x i)^2+(v-(step z).y i)^2) := by
  obtain ⟨x,y⟩ := interactions z i
  rw [expand_penalty,expand_penalty,x,y]
  field_simp
  ring

theorem unique_response (z : State I) (hp : 0 < energy z) (i : I) (u v : ℝ) :
    penalty z i u v ≤ penalty z i ((step z).x i) ((step z).y i) ↔
      u = (step z).x i ∧ v = (step z).y i := by
  constructor
  · intro h
    have e := best_response z hp i u v
    have p := nonpos_of_mul_nonpos_right (show
      energy z*((u-(step z).x i)^2+(v-(step z).y i)^2) ≤ 0 by linarith only [e,h]) hp
    exact ⟨by nlinarith [sq_nonneg (v-(step z).y i)],by nlinarith [sq_nonneg (u-(step z).x i)]⟩
  · rintro ⟨rfl,rfl⟩
    exact le_rfl

theorem intensity_sum (z : State I) : ∑ i, dot z i i = energy z := by
  simp only [dot,← pow_two,energy,a,b,Finset.sum_add_distrib]

theorem residual (z : State I) (hp : 0 < energy z) (i : I) :
    penalty z i ((step z).x i) ((step z).y i) + ∑ j, current z i j ^ 2 =
    energy z * (dot z i i - dot (step z) i i) := by
  have e := best_response z hp i 0 0
  have eq : penalty z i 0 0 + ∑ j, current z i j ^ 2 = dot z i i * energy z := by
    rw [penalty,← Finset.sum_add_distrib,← intensity_sum z,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simpa using lag_identity z i j
  unfold dot at e eq ⊢
  linarith only [eq,e]

/-- The minimum total residual equals half the sum of squared pair
    currents. This allocates a mathematical budget, with no assumption
    about which degrees of freedom could store the lost intensity. -/
theorem split (z : State I) (hp : 0 < energy z) :
    2*(∑ i, penalty z i ((step z).x i) ((step z).y i)) =
      ∑ i, ∑ j, current z i j ^ 2 := by
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) (fun i _ => residual z hp i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,intensity_sum,intensity_sum] at e
  have le := loss z hp
  rw [eq_div_iff (by positivity)] at le
  linarith only [e,le]

/-! ### Finite reversibility -/

theorem step_mixed (z : State I) :
    d (step z)*energy z^2 = d z*(a z^2+a z*b z+b z^2+d z^2) := by
  have f (p q r s : ℝ) :
      (∑ i, ((p*z.x i+q*z.y i)/energy z)*((r*z.x i+s*z.y i)/energy z)) *
          energy z^2 = p*r*a z+(p*s+q*r)*d z+q*s*b z := by
    by_cases e : energy z = 0
    · have h1 : a z = 0 := by unfold energy at e; linarith [powers z]
      have h2 : b z = 0 := by unfold energy at e; linarith [powers z]
      have h3 : d z = 0 := by
        have u : 0 ≤ ∑ i, ∑ j, current z i j ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [currents,h1] at u
        nlinarith
      simp [h1,h2,h3,e]
    · simp only [a,b,d,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  exact (f (a z) (d z) (d z) (b z)).trans (by ring)

theorem back_axes (z : State I) (h : d (step z) = 0) : d z = 0 := by
  have e := step_mixed z
  rw [h,zero_mul] at e
  by_contra ne
  have p : 0 < a z^2+a z*b z+b z^2+d z^2 := by
    have u := (powers z).1
    have v := (powers z).2
    positivity
  exact (mul_ne_zero ne p.ne') e.symm

theorem recover_axis (x y : I → ℝ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (balance : (∑ i, x i ^ 2)*v = (∑ i, y i ^ 2)*u)
    (out : ∀ i, ((∑ j, x j^2)/u)*x i = ((∑ j, y j^2)/v)*y i) : x = y := by
  have eq := (div_eq_div_iff hu.ne' hv.ne').mpr balance
  funext i
  by_cases z : (∑ j, x j^2) = 0
  · have w := (mul_eq_zero.mp (by rw [← balance,z,zero_mul] : (∑ j, y j^2)*u = 0)).resolve_right hu.ne'
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).mp z i (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (y k)).mp w i (Finset.mem_univ _)
    exact (sq_eq_zero_iff.mp a).trans (sq_eq_zero_iff.mp b).symm
  have e := out i
  rw [← eq] at e
  exact mul_left_cancel₀ (div_ne_zero z hu.ne') e

theorem recover_frame (z w : State I) (hz : 0 < energy z) (hw : 0 < energy w)
    (dz : d z = 0) (dw : d w = 0) (e : step z = step w) : z = w := by
  obtain ⟨az,bz,_⟩ := aligned_powers z dz
  obtain ⟨aw,bw,_⟩ := aligned_powers w dw
  rw [e,aw] at az
  rw [e,bw] at bz
  have eq : (a z*b w)^3 = (a w*b z)^3 := by
    rw [mul_pow,mul_pow]
    have p := (div_eq_div_iff (by positivity) (by positivity)).mp az
    have q := (div_eq_div_iff (by positivity) (by positivity)).mp bz
    apply mul_right_cancel₀ (show energy z^2 ≠ 0 by positivity)
    linarith only [congrArg (fun t => t*b z^3) p,congrArg (fun t => t*a z^3) q]
  have cross := (pow_left_inj₀ (mul_nonneg (powers z).1 (powers w).2)
    (mul_nonneg (powers w).1 (powers z).2) (by decide : (3 : ℕ) ≠ 0)).mp eq
  rw [aligned_step _ dz,aligned_step _ dw] at e
  simp only [scaleXY,State.mk.injEq] at e
  have x := recover_axis z.x w.x _ _ hz hw
    (show a z*energy w = a w*energy z by unfold energy; linarith only [cross]) (congrFun e.1)
  have y := recover_axis z.y w.y _ _ hz hw
    (show b z*energy w = b w*energy z by unfold energy; linarith only [cross]) (congrFun e.2)
  cases z
  cases w
  exact (State.mk.injEq ..).mpr ⟨x,y⟩

/-- No two positive-power inputs merge at a finite update. The decrease
    in squared amplitude does not imply logical erasure. -/
theorem recover (z w : State I) (hz : 0 < energy z) (hw : 0 < energy w)
    (e : step z = step w) : z = w := by
  obtain ⟨c,s,h,zero⟩ := axes (step z)
  have eq : step (turn c s z) = step (turn c s w) := by rw [step_turn _ h,e,step_turn _ h]
  have d1 : d (step (turn c s z)) = 0 := by rw [step_turn _ h,zero]
  have d2 : d (step (turn c s w)) = 0 := eq ▸ d1
  have u := recover_frame (turn c s z) (turn c s w)
    (by rw [energy_turn _ h]; exact hz) (by rw [energy_turn _ h]; exact hw)
    (back_axes _ d1) (back_axes _ d2) eq
  have undo (v : State I) : turn c (-s) (turn c s v) = v := by
    cases v with
    | mk x y =>
      simp only [turn,State.mk.injEq]
      constructor
      · funext i
        linarith only [congrArg (fun t => t*x i) h]
      · funext i
        linarith only [congrArg (fun t => t*y i) h]
  exact (undo z).symm.trans ((congrArg (turn c (-s)) u).trans (undo w))

/-! ### What an intensity observer can reconstruct -/

/-- Consecutive readings determine the absolute principal contrast.
    This is a function of the readings alone. -/
def contrastOf (x y : ℝ) := Real.sqrt ((4*y-x)/(3*x))
def indexOf (x y : ℝ) :=
  let q := contrastOf x y
  Real.log (-Real.log ((1-q)/(1+q))) / Real.log 3

theorem contrast_eq (z : State I) (hd : d z = 0) (h : b z < a z) :
    contrastOf (energy z) (energy (step z)) = (a z-b z)/energy z := by
  have ha := (powers z).2.trans_lt h
  have hp : 0 < energy z := add_pos_of_pos_of_nonneg ha (powers z).2
  have e := loss z hp
  rw [currents,hd,eq_div_iff (by positivity)] at e
  have t : (4*energy (step z)-energy z)/(3*energy z) = ((a z-b z)/energy z)^2 := by
    field_simp
    unfold energy at e ⊢
    linarith only [e]
  rw [contrastOf,t,Real.sqrt_sq (div_pos (sub_pos.mpr h) hp).le]

theorem index_eq (z : State I) (hd : d z = 0) (h : b z < a z) :
    indexOf (energy z) (energy (step z)) = counter z := by
  have ha := (powers z).2.trans_lt h
  have hp : 0 < energy z := add_pos_of_pos_of_nonneg ha (powers z).2
  have e : (1-(a z-b z)/energy z)/(1+(a z-b z)/energy z) = ratio z := by
    have u := sub_pos.mpr h
    unfold ratio
    rw [div_eq_div_iff (by positivity) ha.ne']
    field_simp
    unfold energy
    ring
  simp only [indexOf,contrast_eq z hd h,e,counter]

def readingAt (z : State I) (n : ℕ) := indexOf (energy (run z n)) (energy (run z (n+1)))

theorem reading_turn (z : State I) {c s : ℝ} (h : c^2+s^2=1) (n : ℕ) :
    readingAt (turn c s z) n = readingAt z n := by
  simp only [readingAt,run_turn z h,energy_turn _ h]

/-- Exact update count from two pairs of readings, without observing
    the phases. A rank-one or isotropic input is explicitly excluded. -/
theorem observable_count (z : State I) (hn : ¬ Balanced z)
    {i j : I} (h : current z i j ≠ 0) (n : ℕ) :
    readingAt z n = readingAt z 0 + n := by
  obtain ⟨c,s,hcs,hd,gt⟩ := principal z hn
  let v := turn c s z
  have nv : current v i j ≠ 0 := by
    have e : current v i j = current z i j := by
      simp only [v,current,turn]
      linarith only [congrArg (fun t => t*(z.x i*z.y j-z.y i*z.x j)) hcs]
    exact e.symm ▸ h
  have hb : 0 < b v := by
    have u : 0 < ∑ k, ∑ l, current v k l ^ 2 :=
      Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero nv⟩⟩
    rw [currents] at u
    exact pos_of_mul_pos_right (by linarith [sq_nonneg (d v)] : 0 < a v*b v) (powers v).1
  have ha : 0 < a v := hb.trans gt
  have e (k : ℕ) : readingAt v k = counter (run v k) := by
    obtain ⟨a0,p,r⟩ := evolution v hd ha k
    have t : ratio (run v k) < 1 := by
      rw [r]
      exact pow_lt_one₀ (div_nonneg hb.le ha.le) ((div_lt_one ha).mpr gt) (by positivity)
    exact index_eq (run v k) a0 ((div_lt_one p).mp t)
  rw [← reading_turn z hcs n,← reading_turn z hcs 0,e n,e 0]
  exact count_events v hd hb gt n

/-- Optional measurement rule. Assign the principal power fractions
    as the success and error probabilities of a binary report. -/
def powerLink (z : State I) (hb : 0 < b z) (gt : b z < a z) : RecordTree.Link where
  q := (a z-b z)/energy z
  pos := div_pos (sub_pos.mpr gt) (add_pos (hb.trans gt) hb)
  lt := (div_lt_one (add_pos (hb.trans gt) hb)).mpr (by linarith)

/-- A conditional link between the first calibrated squared gap and
    fractional release, with no identification of the latter as heat. -/
theorem gap_release (z : State I) (hd : d z = 0) (hb : 0 < b z) (gt : b z < a z) :
    (1+RecordTree.localGapSq (powerLink z hb gt))*(energy z-energy (step z)) =
      3*energy z/4 := by
  let L := powerLink z hb gt
  have hp : 0 < energy z := add_pos (hb.trans gt) hb
  have v : L.q ^ 2 = (4*energy (step z)-energy z)/(3*energy z) := by
    have g : (a z-b z)/energy z = L.q := rfl
    rw [← g,← contrast_eq z hd gt,contrastOf,Real.sq_sqrt]
    have q := loss z hp
    rw [currents,hd,eq_div_iff (by positivity)] at q
    apply div_nonneg _ (by positivity)
    apply nonneg_of_mul_nonneg_right _ hp
    unfold energy at q ⊢
    linarith only [q,sq_nonneg (a z-b z)]
  have u : 0 < 1-L.q^2 := by nlinarith [L.pos,L.lt]
  rw [eq_div_iff (by positivity)] at v
  rw [RecordTree.first_gap]
  change (1+L.q^2/(1-L.q^2))*(energy z-energy (step z)) = _
  field_simp
  linarith only [v]


/-! ### What can a finite measurement forget? -/

/-- Losing intensity is compatible with injectivity at every finite depth. -/
theorem recover_run (z w : State I) (hz : 0 < energy z) (hw : 0 < energy w) (n : ℕ)
    (h : run z n = run w n) : z = w := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih (recover _ _ (run_positive z hz n) (run_positive w hw n) h)

/-- Distinct weak patterns of equal power are indistinguishable in
the intensity trace. Even their signed quadratures eventually agree to
any fixed positive tolerance, although the exact states remain distinct. -/
theorem hidden_patterns (z w : State I) (dz : d z = 0) (dw : d w = 0)
    (hz : b z < a z) (hx : z.x = w.x) (hb : b z = b w) (ne : z ≠ w)
    {ε : ℝ} (he : 0 < ε) :
    (∀ n, run z n ≠ run w n ∧ energy (run z n) = energy (run w n) ∧
      (run z n).x = (run w n).x) ∧
    ∀ᶠ n in atTop, ∀ i, |(run z n).y i - (run w n).y i| < ε := by
  have ha : a z = a w := by unfold a; rw [hx]
  have hw : b w < a w := by rw [← hb,← ha]; exact hz
  have p := (powers z).2.trans_lt hz
  have q := (powers w).2.trans_lt hw
  have r : ratio z = ratio w := by unfold ratio; rw [ha,hb]
  constructor
  · intro n
    have eqx : (run z n).x = (run w n).x := by
      funext i
      rw [(factors z dz p n i).1,(factors w dw q n i).1,r,hx]
    refine ⟨fun e => ne (recover_run z w (add_pos_of_pos_of_nonneg p (powers z).2)
      (add_pos_of_pos_of_nonneg q (powers w).2) n e),?_,eqx⟩
    have eqa : a (run z n) = a (run w n) := by unfold a; rw [eqx]
    have eqb : b (run z n) = b (run w n) := by
      have u := (evolution z dz p n).2.2
      rw [r,← (evolution w dw q n).2.2] at u
      unfold ratio at u
      rw [eqa] at u
      exact (div_left_inj₀ (evolution w dw q n).2.1.ne').mp u
    rw [energy,energy,eqa,eqb]
  · obtain ⟨_,_,_,lz⟩ := locks z dz hz
    obtain ⟨_,_,_,lw⟩ := locks w dw hw
    apply eventually_all.mpr
    intro i
    have h := ((lz i).2.sub (lw i).2).abs
    rw [sub_zero,abs_zero] at h
    exact h.eventually (gt_mem_nhds he)

/-- One fixed limiting gain passes every positive absolute tolerance on
all pairs at once, with an active signal bounded away from zero. -/
theorem effective_symmetry (z : State I) {D : Kernel I} (G : Change D)
    (lim : ∀ i j, Tendsto (fun n => response (run z n) i j) atTop (𝓝 (D.K i j)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, D.K G.a G.b / 2 < response (run z n) G.a G.b ∧
      ∀ i j, |G.g i * G.g j * response (run z n) i j - response (run z n) i j| < ε := by
  refine ((lim G.a G.b).eventually (lt_mem_nhds (half_lt_self G.signal))).and ?_
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have h := (((lim i j).const_mul (G.g i * G.g j)).sub (lim i j)).abs
  rw [G.keep i j,sub_self,abs_zero] at h
  exact h.eventually (gt_mem_nhds he)

/-! ### A conservative pair exchange as a control -/

/-- Squared magnitude of the first output of (u z + i v w, u w + i v z). -/
def mixPower (u v x y a b : ℝ) := (u*x-v*b)^2 + (u*y+v*a)^2

/-- A separate interaction can transfer intensity without losing any.
For equal input powers, exact (anti)alignment gives zero net exchange. -/
theorem exchange (u v x y a b : ℝ) (h : u^2+v^2=1) :
    mixPower u v x y a b + mixPower u v a b x y = x^2+y^2+a^2+b^2 ∧
    mixPower u v x y a b - (x^2+y^2) =
      v^2*(a^2+b^2-(x^2+y^2)) - 2*u*v*(x*b-y*a) := by
  unfold mixPower
  constructor
  · linarith only [congrArg (fun t => t*(x^2+y^2+a^2+b^2)) h]
  · linarith only [congrArg (fun t => t*(x^2+y^2)) h]

/-! ### A signed readout and an exact noise threshold

A detector can be given the normalised signed currents. Their squared
norm accounts for two thirds of the lost intensity. This is a specified
readout with an external orientation convention. The update alone does
not postulate that these signals are collected or stored. -/

def mirror (z : State I) : State I := scaleXY 1 (-1) z

theorem mirror_step (z : State I) : step (mirror z) = mirror (step z) := by
  obtain ⟨x,y,t⟩ := scaled z 1 (-1)
  simp only [mirror,step,energy,x,y,t]
  simp only [scaleXY,State.mk.injEq]
  constructor <;> funext i <;> ring

theorem mirror_run (z : State I) (n : ℕ) : run (mirror z) n = mirror (run z n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,mirror_step,run]

theorem mirror_energy (z : State I) : energy (mirror z) = energy z := by
  obtain ⟨x,y,_⟩ := scaled z 1 (-1)
  rw [mirror,energy,x,y,energy]
  ring

/-- All ordinary response pairs and the entire clock trace are blind
to a common reversal of phase orientation. -/
theorem blind (z : State I) (n : ℕ) :
    energy (run (mirror z) n) = energy (run z n) ∧
    ∀ i j, response (run (mirror z) n) i j = response (run z n) i j := by
  have e (w : State I) (i j : I) : dot (mirror w) i j = dot w i j := by
    simp [dot,mirror,scaleXY]
  rw [mirror_run]
  exact ⟨mirror_energy _,fun i j => by simp only [response,mag,e]⟩

def signed (z : State I) (i j : I) := current z i j / Real.sqrt (energy z)

def traceAt (z : State I) (n : ℕ) (i j : I) := signed (run z n) i j

theorem opposite_trace (z : State I) (n : ℕ) (i j : I) :
    traceAt (mirror z) n i j = -traceAt z n i j := by
  rw [traceAt,traceAt,mirror_run,signed,signed,mirror_energy]
  simp only [mirror,scaleXY,current]
  ring

/-- A power balance for the signed channel. The complementary third
is the summed minimum fitting penalty divided by total intensity. -/
theorem signed_power (z : State I) (hp : 0 < energy z) :
    3 * (∑ i, ∑ j, signed z i j ^ 2) = 2 * (energy z - energy (step z)) := by
  simp only [signed,div_pow,Real.sq_sqrt hp.le,loss z hp]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  ring

def noiseCost (z : State I) (N : ℕ) (read : ℕ → I → I → ℝ) :=
  ∑ n ∈ Finset.range N, ∑ i, ∑ j, (read n i j - traceAt z n i j)^2

theorem silent_cost (z : State I) (hp : 0 < energy z) (N : ℕ) :
    3 * noiseCost z N 0 = 2 * (energy z - energy (run z N)) := by
  induction N with
  | zero => simp [noiseCost,run]
  | succ n ih =>
    unfold noiseCost at ih ⊢
    rw [Finset.sum_range_succ,mul_add,ih,run]
    simp only [Pi.zero_apply,zero_sub,neg_sq,traceAt]
    linarith only [signed_power (run z n) (run_positive z hp n)]

/-- Resolving a binary alternative means the allowed noisy traces are disjoint.
The budget covers the entire observation window and all ordered pairs. -/
def Resolves (z w : State I) (N : ℕ) (B : ℝ) :=
  ¬ ∃ read, noiseCost z N read ≤ B ∧ noiseCost w N read ≤ B

theorem mirror_threshold (z : State I) (hp : 0 < energy z) (N : ℕ) (B : ℝ) :
    Resolves z (mirror z) N B ↔ 3 * B < 2 * (energy z - energy (run z N)) := by
  have zero := silent_cost z hp N
  constructor
  · intro h
    by_contra! e
    have u : noiseCost z N 0 ≤ B := by linarith only [zero,e]
    refine h ⟨0,u,?_⟩
    simpa only [noiseCost,opposite_trace,Pi.zero_apply,zero_sub,neg_sq,neg_neg] using u
  · rintro h ⟨read,f,g⟩
    have e : 2 * noiseCost z N 0 ≤ noiseCost z N read + noiseCost (mirror z) N read := by
      simp only [noiseCost,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => ?_
      rw [opposite_trace]
      simp only [Pi.zero_apply]
      linarith only [sq_nonneg (read n i j)]
    linarith only [e,zero,h,f,g]

/-- At fixed input power, increasing this calibrated gap reduces the
tolerable total squared error for a single comparison with its mirror. -/
theorem gap_threshold (z : State I) (hd : d z = 0) (hb : 0 < b z)
    (gt : b z < a z) (B : ℝ) :
    Resolves z (mirror z) 1 B ↔
      2 * (1 + RecordTree.localGapSq (powerLink z hb gt)) * B < energy z := by
  have hp : 0 < energy z := add_pos (hb.trans gt) hb
  have p : 0 < 1 + RecordTree.localGapSq (powerLink z hb gt) := by
    unfold RecordTree.localGapSq
    positivity
  rw [mirror_threshold z hp,run,run,← mul_lt_mul_iff_right₀ p]
  have g := gap_release z hd hb gt
  constructor <;> intro h <;> linarith only [g,h]

/-- No later event can release more than one quarter of the previous
release. The balanced ensemble realises equality. -/
theorem decay (z : State I) (hp : 0 < energy z) :
    0 ≤ energy z - energy (step z) ∧
    4 * (energy (step z) - energy (step (step z))) ≤ energy z - energy (step z) := by
  have e := loss z hp
  have nn : 0 ≤ energy z - energy (step z) := by rw [e]; positivity
  rw [currents,eq_div_iff (by positivity)] at e
  have lo : energy z ≤ 4 * energy (step z) := by
    apply le_of_mul_le_mul_right _ hp
    unfold energy at e ⊢
    linarith only [e,sq_nonneg (a z-b z),sq_nonneg (d z)]
  have aux : 4 * (energy z - energy (step z))^2 ≤ 9 * energy z * energy (step z) := by
    linarith only [mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ 4*energy z-energy (step z) by linarith only [nn,hp])]
  have p := step_positive z hp
  refine ⟨nn,le_of_mul_le_mul_right ?_ (show 0 < 9*energy z*energy (step z) by positivity)⟩
  linarith only [three_readings z hp,mul_le_mul_of_nonneg_right aux nn]

/-- Even collecting every subsequent signed reading gives at most
four thirds of the first reading's squared signal, for any finite window. -/
theorem window_bound (z : State I) (hp : 0 < energy z) (N : ℕ) :
    3 * noiseCost z N 0 ≤ 4 * noiseCost z 1 0 := by
  have telescope (n : ℕ) : 3 * (energy z - energy (run z n)) ≤
      4 * ((energy z - energy (step z)) - (energy (run z n) - energy (run z (n+1)))) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,run,run]
      rw [run] at ih
      linarith only [ih,(decay (run z n) (run_positive z hp n)).2]
  have f := silent_cost z hp 1
  rw [run,run] at f
  have nn := (decay (run z N) (run_positive z hp N)).1
  have t := telescope N
  rw [run] at t
  linarith only [silent_cost z hp N,f,t,nn]

/-- A single matched comparison suffices when the template is known.
The sign of this number decides between the two possible orientations. -/
def correlation (z : State I) (N : ℕ) (read : ℕ → I → I → ℝ) :=
  ∑ n ∈ Finset.range N, ∑ i, ∑ j, read n i j * traceAt z n i j

theorem single_readout (z : State I) (hp : 0 < energy z) (N : ℕ) (B : ℝ)
    (h : 3 * B < 2 * (energy z - energy (run z N))) (read : ℕ → I → I → ℝ) :
    (noiseCost z N read ≤ B → 0 < correlation z N read) ∧
    (noiseCost (mirror z) N read ≤ B → correlation z N read < 0) := by
  have diff : noiseCost (mirror z) N read - noiseCost z N read = 4 * correlation z N read := by
    simp only [noiseCost,correlation,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [opposite_trace]
    ring
  have sep := (mirror_threshold z hp N B).mpr h
  constructor
  · intro le
    have lt : B < noiseCost (mirror z) N read := lt_of_not_ge fun e => sep ⟨read,le,e⟩
    linarith only [diff,le,lt]
  · intro le
    have lt : B < noiseCost z N read := lt_of_not_ge fun e => sep ⟨read,e,le⟩
    linarith only [diff,le,lt]

end Unification.PhaseAlignment

#print axioms Unification.PhaseAlignment.dot_turn
#print axioms Unification.PhaseAlignment.response_turn
#print axioms Unification.PhaseAlignment.lag_identity
#print axioms Unification.PhaseAlignment.powers
#print axioms Unification.PhaseAlignment.centred_turn
#print axioms Unification.PhaseAlignment.moments
#print axioms Unification.PhaseAlignment.energy_turn
#print axioms Unification.PhaseAlignment.axes
#print axioms Unification.PhaseAlignment.principal
#print axioms Unification.PhaseAlignment.interactions
#print axioms Unification.PhaseAlignment.step_turn
#print axioms Unification.PhaseAlignment.scaled
#print axioms Unification.PhaseAlignment.aligned_step
#print axioms Unification.PhaseAlignment.aligned_powers
#print axioms Unification.PhaseAlignment.balanced_control
#print axioms Unification.PhaseAlignment.currents
#print axioms Unification.PhaseAlignment.loss
#print axioms Unification.PhaseAlignment.run_turn
#print axioms Unification.PhaseAlignment.ratio_step
#print axioms Unification.PhaseAlignment.evolution
#print axioms Unification.PhaseAlignment.retained_bound
#print axioms Unification.PhaseAlignment.amplitude_limits
#print axioms Unification.PhaseAlignment.factors
#print axioms Unification.PhaseAlignment.locks
#print axioms Unification.PhaseAlignment.dot_self
#print axioms Unification.PhaseAlignment.dot_bound
#print axioms Unification.PhaseAlignment.line_formula
#print axioms Unification.PhaseAlignment.preserved
#print axioms Unification.PhaseAlignment.both_signs
#print axioms Unification.PhaseAlignment.response_limit
#print axioms Unification.PhaseAlignment.selection
#print axioms Unification.PhaseAlignment.dim_zero
#print axioms Unification.PhaseAlignment.lit
#print axioms Unification.PhaseAlignment.current_relation
#print axioms Unification.PhaseAlignment.collinear
#print axioms Unification.PhaseAlignment.centred_step
#print axioms Unification.PhaseAlignment.current_step
#print axioms Unification.PhaseAlignment.signal_persists
#print axioms Unification.PhaseAlignment.finite_obstruction
#print axioms Unification.PhaseAlignment.step_positive
#print axioms Unification.PhaseAlignment.run_positive
#print axioms Unification.PhaseAlignment.three_readings
#print axioms Unification.PhaseAlignment.count_events
#print axioms Unification.PhaseAlignment.paid_events
#print axioms Unification.PhaseAlignment.finite_visible
#print axioms Unification.PhaseAlignment.expand_penalty
#print axioms Unification.PhaseAlignment.best_response
#print axioms Unification.PhaseAlignment.unique_response
#print axioms Unification.PhaseAlignment.intensity_sum
#print axioms Unification.PhaseAlignment.residual
#print axioms Unification.PhaseAlignment.split
#print axioms Unification.PhaseAlignment.step_mixed
#print axioms Unification.PhaseAlignment.back_axes
#print axioms Unification.PhaseAlignment.recover_axis
#print axioms Unification.PhaseAlignment.recover_frame
#print axioms Unification.PhaseAlignment.recover
#print axioms Unification.PhaseAlignment.contrast_eq
#print axioms Unification.PhaseAlignment.index_eq
#print axioms Unification.PhaseAlignment.reading_turn
#print axioms Unification.PhaseAlignment.observable_count
#print axioms Unification.PhaseAlignment.gap_release
#print axioms Unification.PhaseAlignment.recover_run
#print axioms Unification.PhaseAlignment.hidden_patterns
#print axioms Unification.PhaseAlignment.effective_symmetry
#print axioms Unification.PhaseAlignment.exchange
#print axioms Unification.PhaseAlignment.mirror_step
#print axioms Unification.PhaseAlignment.mirror_run
#print axioms Unification.PhaseAlignment.mirror_energy
#print axioms Unification.PhaseAlignment.blind
#print axioms Unification.PhaseAlignment.opposite_trace
#print axioms Unification.PhaseAlignment.signed_power
#print axioms Unification.PhaseAlignment.silent_cost
#print axioms Unification.PhaseAlignment.mirror_threshold
#print axioms Unification.PhaseAlignment.gap_threshold
#print axioms Unification.PhaseAlignment.decay
#print axioms Unification.PhaseAlignment.window_bound
#print axioms Unification.PhaseAlignment.single_readout
