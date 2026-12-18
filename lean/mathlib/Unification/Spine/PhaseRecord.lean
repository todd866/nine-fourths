import Unification.Spine.RecordTree

/-!
# Two coherent channels and an unread comparison

Two complex amplitudes supply four real intensity coordinates. A quarter
turn and balanced mixing constrain the quadratic form. One calibrated
likelihood update fixes its remaining relative sign. Ignoring a report
in the positive diagonal model links the determinant change to the
visible gap. The same change can result from unobserved phase noise.
-/

noncomputable section
namespace Unification.PhaseRecord

open RecordTree

/-- Total intensity, intensity difference and two components of coherence.
    These are also coordinates for signed differences of records. -/
structure Record where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def intensity (a b c d : ℝ) : Record :=
  ⟨a^2+b^2+c^2+d^2, a^2+b^2-c^2-d^2, 2*(a*c+b*d), 2*(a*d-b*c)⟩

def det (v : Record) := v.t^2-v.x^2-v.y^2-v.z^2

def quarter (v : Record) : Record := ⟨v.t,v.x,-v.z,v.y⟩
def mix (v : Record) : Record := ⟨v.t,v.y,v.x,-v.z⟩

/-- Multiplying the second complex amplitude by i and lossless balanced
    addition and subtraction give the two coordinate operations. -/
theorem optics (a b c d k : ℝ) (hk : k^2 = 1/2) :
    det (intensity a b c d) = 0 ∧
    intensity a b (-d) c = quarter (intensity a b c d) ∧
    intensity (k*(a+c)) (k*(b+d)) (k*(a-c)) (k*(b-d)) = mix (intensity a b c d) := by
  refine ⟨by simp only [det,intensity]; ring,?_,?_⟩
  · simp only [intensity,quarter,Record.mk.injEq]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
  · simp only [intensity,mix,Record.mk.injEq]
    have e (s t : ℝ) : k*s*(k*t) = s*t/2 := by
      rw [show k*s*(k*t) = k^2*(s*t) by ring,hk]; ring
    simp only [e,mul_pow,hk]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

/-- A general real homogeneous quadratic. The six mixed coefficients are
    unrestricted. Invariance is asked of the real span of the records. -/
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ

def eval (F : Form) (v : Record) :=
  F.a*v.t^2 + F.b*v.x^2 + F.c*v.y^2 + F.d*v.z^2 +
  F.e*v.t*v.x + F.f*v.t*v.y + F.g*v.t*v.z + F.h*v.x*v.y + F.i*v.x*v.z + F.j*v.y*v.z

/-- Eight probes suffice for the two lossless symmetries. They give
    equal spatial coefficients but leave the relative sign open. -/
theorem isotropic (F : Form)
    (hp : ∀ v, eval F (quarter v) = eval F v)
    (hm : ∀ v, eval F (mix v) = eval F v) (v : Record) :
    eval F v = F.a*v.t^2 + F.b*(v.x^2+v.y^2+v.z^2) := by
  have p₁ := hp ⟨2,0,1,0⟩
  have p₂ := hp ⟨2,0,-1,0⟩
  have p₃ := hp ⟨2,0,0,1⟩
  have p₄ := hp ⟨2,1,1,0⟩
  have p₅ := hp ⟨2,1,0,1⟩
  have p₆ := hp ⟨2,0,1,1⟩
  have m₁ := hm ⟨2,1,0,0⟩
  have m₂ := hm ⟨2,-1,0,0⟩
  norm_num [eval,quarter,mix] at p₁ p₂ p₃ p₄ p₅ p₆ m₁ m₂
  have h₁ : F.c = F.b := by linarith
  have h₂ : F.d = F.b := by linarith
  have h₃ : F.e = 0 := by linarith
  have h₄ : F.f = 0 := by linarith
  have h₅ : F.g = 0 := by linarith
  have h₆ : F.h = 0 := by linarith
  have h₇ : F.i = 0 := by linarith
  have h₈ : F.j = 0 := by linarith
  unfold eval
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  ring

/-- The scale is fixed by the two-report oscillator comparison. -/
def lift (L : Link) (v : Record) : Record :=
  ⟨scale L 0*(v.t+L.q*v.x),scale L 0*(v.x+L.q*v.t),v.y,v.z⟩

theorem scaled (L : Link) : scale L 0 ^ 2 * (1-L.q^2) = 1 := by
  have h := (calibration _ (noisy L 0) (scale L 0)).1.mp (shared L 0).1
  rw [show (0:ℕ)+1 = 1 by rfl,first_overlap] at h
  rw [h,inv_mul_cancel₀ (by nlinarith [L.pos,L.lt])]

/-- The determinant is preserved. Fixing only the balanced input under
    the calibrated update is already enough for uniqueness up to scale. -/
theorem invariant (L : Link) (v : Record) :
    det (quarter v) = det v ∧ det (mix v) = det v ∧ det (lift L v) = det v := by
  simp only [det,quarter,mix,lift]
  refine ⟨by ring,by ring,?_⟩
  linarith only [congrArg (fun s => s*(v.t^2-v.x^2)) (scaled L)]

theorem unique_quadratic (L : Link) (F : Form)
    (hp : ∀ v, eval F (quarter v) = eval F v)
    (hm : ∀ v, eval F (mix v) = eval F v)
    (hf : eval F (lift L ⟨1,0,0,0⟩) = eval F ⟨1,0,0,0⟩) (v : Record) :
    eval F v = F.a * det v := by
  rw [isotropic F hp hm,isotropic F hp hm] at hf
  simp only [lift,mul_zero,add_zero,mul_one,zero_add,one_pow,zero_pow (by decide : 2 ≠ 0)] at hf
  have eq : (F.a+F.b)*(scale L 0*L.q)^2 = 0 := by
    linarith only [hf,congrArg (fun s => F.a*s) (scaled L)]
  have ne := pow_ne_zero 2 (mul_pos (mean_scale L 0).1 L.pos).ne'
  have b : F.b = -F.a := by linarith only [(mul_eq_zero.mp eq).resolve_right ne]
  rw [isotropic F hp hm,b]
  unfold det
  ring

/-! ### Keeping and discarding the outcome -/

def attenuation (s : ℝ) (v : Record) : Record := ⟨v.t,v.x,s*v.y,s*v.z⟩

def weightBy (s : ℝ) (v : Record) : Record := ⟨s*v.t,s*v.x,s*v.y,s*v.z⟩

def plus (u v : Record) : Record := ⟨u.t+v.t,u.x+v.x,u.y+v.y,u.z+v.z⟩

/-- One unnormalised outcome. The sign is included in the reliability a. -/
def outcome (a : ℝ) (v : Record) : Record :=
  ⟨(v.t+a*v.x)/2,(v.x+a*v.t)/2,Real.sqrt (1-a^2)*v.y/2,Real.sqrt (1-a^2)*v.z/2⟩

/-- A diagonal positive filter with amplitude gains p,m implements the
    report on each pure record. There are no hidden phase rotations. -/
theorem diagonal (a p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (sp : p^2 = (1+a)/2) (sm : m^2 = (1-a)/2) (b c d e : ℝ) :
    intensity (p*b) (p*c) (m*d) (m*e) = outcome a (intensity b c d e) := by
  have h : (2*p*m)^2 = 1-a^2 := by rw [mul_pow,mul_pow,sp,sm]; ring
  have t : Real.sqrt (1-a^2) = 2*p*m := by rw [← h,Real.sqrt_sq (by positivity)]
  simp only [intensity,outcome,Record.mk.injEq,t,mul_pow,sp,sm]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The invariant update keeps one outcome and changes its scale. -/
theorem retained (L : Link) (v : Record) :
    weightBy (2*scale L 0) (outcome L.q v) = lift L v := by
  have e : scale L 0 * Real.sqrt (1-L.q^2) = 1 := by
    simpa [tree,rootFactor] using (mean_scale L 0).2
  simp only [weightBy,outcome,lift,Record.mk.injEq]
  exact ⟨by ring,by ring,by linarith only [congrArg (fun s => s*v.y) e],
    by linarith only [congrArg (fun s => s*v.z) e]⟩

/-- Forgetting which outcome occurred means adding the two unnormalised
    contributions. Intensities survive while coherence contracts. -/
theorem forgotten (a : ℝ) (v : Record) :
    plus (outcome a v) (outcome (-a) v) = attenuation (Real.sqrt (1-a^2)) v := by
  simp only [plus,outcome,attenuation,Record.mk.injEq,neg_sq]
  exact ⟨by ring,by ring,by ring,by ring⟩

def average (P : Law) (f : ℝ → Record) : Record :=
  ⟨P.avg (fun x => (f x).t), P.avg (fun x => (f x).x),
    P.avg (fun x => (f x).y), P.avg (fun x => (f x).z)⟩

/-- A single child experiment. The corresponding tree gap uses two
    conditionally independent copies of this experiment. -/
def unread (L : Link) (n : ℕ) (v : Record) :=
  average (tree L n) (fun x => plus (outcome (L.q*x) v) (outcome (-(L.q*x)) v))

def coherence (v : Record) := v.y^2+v.z^2

def visibility (L : Link) (n : ℕ) := (tree L n).avg (rootFactor L)

theorem unread_eq (L : Link) (n : ℕ) (v : Record) :
    unread L n v = attenuation (visibility L n) v := by
  have h (b : ℝ) : (tree L n).avg (fun x => rootFactor L x*b) = visibility L n*b := by
    simpa [visibility,mul_comm b] using (tree L n).affine (rootFactor L) 0 b
  simp only [unread,forgotten,average,attenuation,Record.mk.injEq,Law.const,true_and]
  exact ⟨h v.y,h v.z⟩

theorem visibility_sq (L : Link) (n : ℕ) :
    visibility L n ^ 2 = overlap (tree L (n+1)) := (overlap_step L (tree L n)).symm

/-- Exact loss of coherence power. The raw two-copy squared gap
    multiplies initial power. The calibrated one multiplies residual
    power. Neither identity divides by an input which might be zero. -/
theorem loss (L : Link) (n : ℕ) (v : Record) :
    let w := unread L n v
    det w - det v = coherence v - coherence w ∧
    det w - det v = contrast (tree L (n+1)) * coherence v ∧
    det w - det v = (leftGain L n-rightGain L n)^2 * coherence w := by
  have e : (leftGain L n-rightGain L n)^2 = (overlap (tree L (n+1)))⁻¹-1 :=
    (calibration _ (noisy L n) (scale L n)).2 (shared L n).1
  have c : coherence (unread L n v) = overlap (tree L (n+1)) * coherence v := by
    rw [unread_eq,← visibility_sq]
    simp only [coherence,attenuation]
    ring
  have d : det (unread L n v) - det v = coherence v - coherence (unread L n v) := by
    rw [unread_eq]
    simp only [det,coherence,attenuation]
    ring
  dsimp only
  refine ⟨d,?_,?_⟩
  · rw [d,c]
    unfold contrast
    ring
  · rw [d,c,e,sub_mul,← mul_assoc,inv_mul_cancel₀ (noisy L n).ne',one_mul,one_mul]

/-- The same unread map results from a random half turn, with a
    probability that is independent of the input and hence tells the
    observer nothing about the sign. -/
theorem phase_control (L : Link) (n : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ v,
      unread L n v = plus (weightBy p v) (weightBy (1-p) (quarter (quarter v))) := by
  have hs := (mean_scale L n).1
  have h : scale L n * visibility L n = 1 := (mean_scale L n).2
  have pos : 0 < visibility L n := pos_of_mul_pos_right (h.symm ▸ zero_lt_one) hs.le
  have ne : visibility L n ^ 2 < 1 := by
    rw [visibility_sq]
    have b := (sandwich (tree L (n+1))).1
    unfold contrast at b
    linarith only [b, positive_info L (n+1)]
  refine ⟨(1+visibility L n)/2,by positivity,by nlinarith,?_⟩
  intro v
  rw [unread_eq]
  simp only [attenuation,plus,weightBy,quarter,Record.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- Rate of the positive label for a unit input with imbalance b. -/
def rate (L : Link) (n : ℕ) (b : ℝ) :=
  (tree L n).avg fun x => (outcome (L.q*x) ⟨1,b,0,0⟩).t

def advantage (L : Link) (n : ℕ) := rate L n 1 - rate L n (-1)

/-- Keep the label and alternate the two pure channel inputs. The rate
    difference is positive for every finite depth. For an input-independent
    random half turn the corresponding difference is always zero. -/
theorem tagged (L : Link) (n : ℕ) (p : ℝ) :
    advantage L n = L.q*(tree L n).avg id ∧ 0 < advantage L n ∧
    (weightBy p ⟨1,1,0,0⟩).t - (weightBy p ⟨1,-1,0,0⟩).t = 0 := by
  have h (b : ℝ) : rate L n b = 1/2 + L.q*b/2*(tree L n).avg id := by
    rw [← (tree L n).affine]
    unfold rate
    congr 1
    funext x
    simp only [outcome,id]
    ring
  have e : advantage L n = L.q*(tree L n).avg id := by
    unfold advantage
    rw [h,h]
    ring
  have a : info (tree L n) ≤ (tree L n).avg id :=
    (tree L n).mono fun x hx hu => by simp only [id]; nlinarith
  rw [e]
  exact ⟨rfl,mul_pos L.pos ((positive_info L n).trans_le a),by simp [weightBy]⟩

/-- A prediction using two observables. The two-copy squared gap lies
    between functions of the difference in single-copy outcome rates. -/
theorem visibility_bounds (L : Link) (n : ℕ) :
    advantage L n ^ 2 ≤ contrast (tree L (n+1)) ∧
    contrast (tree L (n+1)) ≤ advantage L n * (2 - advantage L n) := by
  let P := tree L n
  let a := L.q*P.avg id
  let b := P.avg (rootFactor L)
  have c (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
      (L.q*x)^2 + (rootFactor L x)^2 = 1 := by
    obtain ⟨u,v,_⟩ := transmission L hx hu
    rw [rootFactor,Real.sq_sqrt (by nlinarith)]
    ring
  have u : P.avg (fun x => 0+(a*L.q)*id x) ≤
      P.avg (fun x => 1+(-b)*rootFactor L x) := by
    apply P.mono
    intro x hx hu
    simp only [id]
    have estimate (y : ℝ) (hy : 0 ≤ y) (hv : y ≤ 1) :
        0 + (L.q*x*L.q)*id y ≤ 1 + (-rootFactor L x)*rootFactor L y := by
      simp only [id]
      nlinarith only [sq_nonneg (L.q*x-L.q*y),sq_nonneg (rootFactor L x-rootFactor L y),
        c x hx hu,c y hy hv]
    have e : P.avg (fun y => 0+(L.q*x*L.q)*id y) ≤
        P.avg (fun y => 1+(-rootFactor L x)*rootFactor L y) := P.mono estimate
    rw [P.affine,P.affine] at e
    unfold a b
    linarith only [e]
  have l : P.avg (fun x => 1+(-L.q)*id x) ≤ b := by
    apply P.mono
    intro x hx hu
    have p : 0 ≤ rootFactor L x := Real.sqrt_nonneg _
    obtain ⟨t,lt,_⟩ := transmission L hx hu
    simp only [id]
    have le := (sq_le_sq₀ (sub_nonneg.mpr lt.le) p).mp
      (by linarith only [c x hx hu,mul_nonneg t (sub_nonneg.mpr lt.le)])
    linarith only [le]
  rw [P.affine,P.affine] at u
  rw [P.affine] at l
  rw [(tagged L n 0).1,contrast,← visibility_sq]
  change a^2 ≤ 1-b^2 ∧ 1-b^2 ≤ a*(2-a)
  have high : a ≤ 1 := (mul_le_of_le_one_right L.pos.le
    (show P.avg id ≤ 1 from (P.mono fun _ _ hu => hu).trans (P.const 1).le)).trans L.lt.le
  have low : 1-a ≤ b := by unfold a; linarith only [l]
  constructor
  · unfold a b
    unfold a b at u
    linarith only [u]
  · linarith only [pow_le_pow_left₀ (sub_nonneg.mpr high) low 2]

end Unification.PhaseRecord

#print axioms Unification.PhaseRecord.optics
#print axioms Unification.PhaseRecord.isotropic
#print axioms Unification.PhaseRecord.scaled
#print axioms Unification.PhaseRecord.invariant
#print axioms Unification.PhaseRecord.unique_quadratic
#print axioms Unification.PhaseRecord.diagonal
#print axioms Unification.PhaseRecord.retained
#print axioms Unification.PhaseRecord.forgotten
#print axioms Unification.PhaseRecord.unread_eq
#print axioms Unification.PhaseRecord.visibility_sq
#print axioms Unification.PhaseRecord.loss
#print axioms Unification.PhaseRecord.phase_control
#print axioms Unification.PhaseRecord.tagged
#print axioms Unification.PhaseRecord.visibility_bounds
