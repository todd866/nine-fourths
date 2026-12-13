import Unification.Spine.OscillatorMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Memory and the visible gap on a binary comparison tree

A binary symmetric link transmits sign with correlation q. A report is
a sign and a reliability x in [0,1], with sign accuracy (1+x)/2. Two
conditionally independent child reports are combined by Bayes' rule.
Depth counts nested comparisons. No step duration is specified.

The channel recursion is explicit. A composition test singles out the
square-root cross term. Coupling that comparison to a physical oscillator
and choosing a shared roughness coefficient remain separate inputs.
-/

noncomputable section
namespace Unification.RecordTree

open Filter Topology

structure Link where
  q : ℝ
  pos : 0 < q
  lt : q < 1

/-- The two signs after transmission have reliabilities a,b.
    Agreement has probability (1+ab)/2. Disagreement can reverse the sign. -/
def pair (a b : ℝ) (f : ℝ → ℝ) :=
  (1+a*b)/2 * f ((a+b)/(1+a*b)) +
  (1-a*b)/2 * f (|a-b|/(1-a*b))

/-- Joint sign probabilities and signed numerator for a fair parent.
    Each child sign is conditionally correct with probability (1+a)/2
    or (1+b)/2. The factors of two group the two reflected outcomes. -/
theorem bayes (a b : ℝ) :
    ((1+a)/2)*((1+b)/2) + ((1-a)/2)*((1-b)/2) = (1+a*b)/2 ∧
    ((1+a)/2)*((1+b)/2) - ((1-a)/2)*((1-b)/2) = (a+b)/2 ∧
    ((1+a)/2)*((1-b)/2) + ((1-a)/2)*((1+b)/2) = (1-a*b)/2 ∧
    ((1+a)/2)*((1-b)/2) - ((1-a)/2)*((1+b)/2) = (a-b)/2 := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Averages are built by finite branching, without materialising the leaves. -/
structure Law where
  avg : (ℝ → ℝ) → ℝ
  const : ∀ c, avg (fun _ => c) = c
  mono : ∀ {f g : ℝ → ℝ}, (∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) → avg f ≤ avg g
  affine : ∀ (f : ℝ → ℝ) (a b : ℝ), avg (fun x => a + b*f x) = a + b*avg f

theorem pair_mono {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {f g : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) : pair a b f ≤ pair a b g := by
  have hp : 0 < 1+a*b := by positivity
  have hm : 0 < 1-a*b := by nlinarith
  unfold pair
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply h _ (by positivity)
    rw [div_le_iff₀ hp]
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply h _ (by positivity)
    rw [div_le_iff₀ hm, abs_le]
    constructor <;> nlinarith

def step (L : Link) (P : Law) : Law where
  avg f := P.avg fun x => P.avg fun y => pair (L.q*x) (L.q*y) f
  const c := by
    have e : ∀ a b, pair a b (fun _ => c) = c := fun a b => by unfold pair; ring
    simp only [e,P.const]
  mono h := by
    apply P.mono
    intro x hx hx'
    apply P.mono
    intro y hy hy'
    exact pair_mono (mul_nonneg L.pos.le hx)
      ((mul_le_of_le_one_right L.pos.le hx').trans_lt L.lt)
      (mul_nonneg L.pos.le hy) ((mul_le_of_le_one_right L.pos.le hy').trans_lt L.lt) h
  affine f a b := by
    have e : ∀ x y, pair x y (fun t => a + b*f t) = a + b*pair x y f :=
      fun x y => by unfold pair; ring
    simp only [e, P.affine]

def tree (L : Link) : ℕ → Law
  | 0 => ⟨fun f => f 1, fun _ => rfl, fun h => h 1 zero_le_one le_rfl, fun _ _ _ => rfl⟩
  | n+1 => step L (tree L n)

def info (P : Law) := P.avg (fun x => x^2)

theorem bounds (P : Law) : 0 ≤ info P ∧ info P ≤ 1 := by
  constructor
  · calc
      0 = P.avg (fun _ => 0) := (P.const 0).symm
      _ ≤ info P := P.mono fun x _ _ => sq_nonneg x
  · calc
      info P ≤ P.avg (fun _ => 1) := P.mono fun x hx hx' => by nlinarith
      _ = 1 := P.const 1

/-- The exact pair moment lies between two quadratic polynomials. -/
theorem kernel {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) :
    let K := pair a b (fun x => x^2)
    a^2 ≤ K ∧ a^2+b^2-2*a^2*b^2 ≤ K ∧ K ≤ a^2+b^2-a^2*b^2 := by
  let K := pair a b (fun x => x^2)
  have hp : 0 < 1+a*b := by positivity
  have hm : 0 < 1-a*b := by nlinarith
  have eq : K * ((1+a*b)*(1-a*b)) = a^2+b^2-2*a^2*b^2 := by
    unfold K pair
    simp only [div_pow,sq_abs]
    field_simp
    ring
  have lo : 0 ≤ K := by unfold K pair; positivity
  have hi : K ≤ 1 := by
    have e := pair_mono ha ha' hb hb' (f := fun x => x^2) (g := fun _ => 1)
      (fun x hx hx' => by nlinarith)
    exact e.trans_eq (by unfold pair; ring)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos hp hm)
    rw [eq]
    nlinarith only [mul_nonneg (sq_nonneg (1-a^2)) (sq_nonneg b)]
  · change _ ≤ K
    linarith only [eq,mul_nonneg lo (mul_nonneg (sq_nonneg a) (sq_nonneg b))]
  · change K ≤ _
    linarith only [eq,mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- Independence is used at the two nested averages. -/
theorem moment_step (L : Link) (P : Law) :
    let t := L.q^2 * info P
    t ≤ info (step L P) ∧ 2*t-2*t^2 ≤ info (step L P) ∧ info (step L P) ≤ 2*t-t^2 := by
  let t := L.q^2 * info P
  let K := fun x y => pair (L.q*x) (L.q*y) (fun a => a^2)
  let B := fun k x y => (L.q*x)^2+(L.q*y)^2-k*(L.q*x)^2*(L.q*y)^2
  have avg (k : ℝ) : P.avg (fun x => P.avg fun y => B k x y) = 2*t-k*t^2 := by
    have inner (x : ℝ) :
        P.avg (fun y => B k x y) = t+(L.q^2-k*L.q^2*t)*x^2 := by
      unfold t info
      rw [show (fun y => B k x y) =
        (fun y => (L.q*x)^2 + (L.q^2-k*(L.q*x)^2*L.q^2)*y^2) from
          funext fun y => by unfold B; ring, P.affine]
      ring
    simp_rw [inner]
    rw [P.affine]
    unfold t info
    ring
  have h (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      (L.q*x)^2 ≤ K x y ∧ B 2 x y ≤ K x y ∧ K x y ≤ B 1 x y := by
    simpa only [K,B,one_mul] using kernel (mul_nonneg L.pos.le hx)
      ((mul_le_of_le_one_right L.pos.le hx').trans_lt L.lt)
      (mul_nonneg L.pos.le hy) ((mul_le_of_le_one_right L.pos.le hy').trans_lt L.lt)
  change t ≤ P.avg (fun x => P.avg (K x)) ∧ 2*t-2*t^2 ≤ P.avg (fun x => P.avg (K x)) ∧
    P.avg (fun x => P.avg (K x)) ≤ 2*t-t^2
  refine ⟨?_,?_,?_⟩
  · have e : P.avg (fun x => (L.q*x)^2) = t := by
      simpa only [zero_add,mul_pow,t,info] using P.affine (fun x => x^2) 0 (L.q^2)
    rw [← e]
    apply P.mono
    intro x hx hx'
    rw [← P.const ((L.q*x)^2)]
    exact P.mono fun y hy hy' => (h x y hx hx' hy hy').1
  · rw [← avg 2]
    exact P.mono fun x hx hx' => P.mono fun y hy hy' => (h x y hx hx' hy hy').2.1
  · have e := avg 1
    rw [one_mul] at e
    rw [← e]
    exact P.mono fun x hx hx' => P.mono fun y hy hy' => (h x y hx hx' hy hy').2.2

/-- No reconstruction at or below the critical point, including equality. -/
theorem decay (L : Link) (h : 2*L.q^2 ≤ 1) :
    Tendsto (fun n => info (tree L n)) atTop (𝓝 0) := by
  let I := fun n => info (tree L n)
  have pos (n : ℕ) : 0 ≤ I n := (bounds _).1
  have drop (n : ℕ) : I (n+1) ≤ I n - (L.q^2 * I n)^2 := by
    have e : I (n+1) ≤ 2*(L.q^2*I n)-(L.q^2*I n)^2 :=
      (moment_step L (tree L n)).2.2
    linarith only [e,mul_le_mul_of_nonneg_right h (pos n)]
  have anti : Antitone I :=
    antitone_nat_of_succ_le fun n => (drop n).trans (sub_le_self _ (sq_nonneg _))
  have lim := tendsto_atTop_ciInf anti
    (show BddBelow (Set.range I) from ⟨0,by rintro _ ⟨n,rfl⟩; exact pos n⟩)
  have e := le_of_tendsto_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr lim)
    (lim.sub ((lim.const_mul (L.q^2)).pow 2)) (Eventually.of_forall drop)
  have sq : (L.q^2 * (⨅ n, I n))^2 = 0 := by
    linarith only [e, sq_nonneg (L.q^2 * (⨅ n, I n))]
  have eq := (mul_eq_zero.mp (sq_eq_zero_iff.mp sq)).resolve_left (pow_ne_zero _ L.pos.ne')
  rw [eq] at lim
  exact lim

/-- A positive floor at every depth above the reconstruction threshold. -/
theorem survives (L : Link) (h : 1 < 2*L.q^2) (n : ℕ) :
    L.q^2 - 1/2 ≤ info (tree L n) := by
  have hr : L.q^2 ≤ 1 := by nlinarith [L.pos,L.lt]
  induction n with
  | zero =>
    change L.q^2 - 1/2 ≤ (1:ℝ)^2
    linarith
  | succ n ih =>
    let x := info (tree L n)
    let t := L.q^2*x
    have lo : 0 ≤ x := (bounds _).1
    have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) lo
    have le : t ≤ x := mul_le_of_le_one_left lo hr
    have e : t ≤ info (tree L (n+1)) := (moment_step L (tree L n)).1
    by_cases large : L.q^2 - 1/2 ≤ t
    · exact large.trans e
    have e' : 2*t-2*t^2 ≤ info (tree L (n+1)) := (moment_step L (tree L n)).2.1
    have m := mul_le_mul (le_of_not_ge large) le ht (by linarith : 0 ≤ L.q^2-1/2)
    change L.q^2 - 1/2 ≤ x at ih
    have tx : t = L.q^2*x := rfl
    linarith only [m,e',tx,ih]

/-- Agreement of both child reports, as at an all-aligned boundary. -/
def aligned (q x : ℝ) := 2*q*x/(1+(q*x)^2)

theorem aligned_fixed (q x : ℝ) :
    aligned q x = x ↔ x = 0 ∨ q^2*x^2 = 2*q-1 := by
  unfold aligned
  rw [div_eq_iff (by positivity : 0 < 1+(q*x)^2).ne']
  have eq : 2*q*x-x*(1+(q*x)^2) = x*((2*q-1)-q^2*x^2) := by ring
  rw [← sub_eq_zero, eq, mul_eq_zero,sub_eq_zero,eq_comm (a := 2*q-1)]

/-- An explicit intermediate regime. With q=3/5, the two aligned signs
    are fixed at nonzero magnitude but unbiased transmission loses its bit. -/
theorem separation :
    let L : Link := ⟨3/5, by norm_num, by norm_num⟩
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ aligned L.q x = x ∧ aligned L.q (-x) = -x ∧
      Tendsto (fun n => info (tree L n)) atTop (𝓝 0) := by
  let x := Real.sqrt (5/9)
  have eq : x^2 = 5/9 := Real.sq_sqrt (by norm_num)
  refine ⟨x,by unfold x; positivity,by nlinarith,?_,?_,decay _ (by norm_num)⟩
  · rw [aligned_fixed]
    right
    norm_num [eq]
  · rw [aligned_fixed]
    right
    norm_num [neg_sq,eq]

/-- The all-positive boundary at depth n. The all-negative case is its reflection. -/
def order (L : Link) : ℕ → ℝ
  | 0 => 1
  | n+1 => aligned L.q (order L n)

theorem order_limit (L : Link) :
    ∃ m : ℝ, Tendsto (order L) atTop (𝓝 m) ∧ 0 ≤ m ∧ m ≤ 1 ∧
      aligned L.q m = m ∧ (0 < m ↔ 1 < 2*L.q) := by
  have hp := L.pos
  have hu := L.lt
  have rng (n : ℕ) : 0 ≤ order L n ∧ order L n ≤ 1 := by
    induction n with
    | zero => simp [order]
    | succ n ih =>
      have h0 := ih.1
      rw [order]
      unfold aligned
      refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
      linarith only [sq_nonneg (1-L.q*order L n)]
  have mono {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
      aligned L.q x ≤ aligned L.q y := by
    unfold aligned
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have b : L.q^2*(x*y) ≤ 1 :=
      (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)).trans (by nlinarith)
    linarith only [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr xy)) (sub_nonneg.mpr b)]
  have anti : Antitone (order L) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact (rng 1).2
    | succ n ih => exact mono (rng _).1 ih (rng _).2
  let m := ⨅ n, order L n
  have lim : Tendsto (order L) atTop (𝓝 m) :=
    tendsto_atTop_ciInf anti ⟨0,by rintro _ ⟨n,rfl⟩; exact (rng n).1⟩
  have m0 := ge_of_tendsto lim (Eventually.of_forall fun n => (rng n).1)
  have m1 := le_of_tendsto lim (Eventually.of_forall fun n => (rng n).2)
  have fixed : aligned L.q m = m := by
    have next := (tendsto_add_atTop_iff_nat 1).mpr lim
    exact tendsto_nhds_unique
      ((lim.const_mul (2*L.q)).div (tendsto_const_nhds.add ((lim.const_mul L.q).pow 2))
        (by positivity : (1+(L.q*m)^2) ≠ 0)) next
  refine ⟨m,lim,m0,m1,fixed,?_⟩
  constructor
  · intro hm
    have he := ((aligned_fixed _ _).mp fixed).resolve_left hm.ne'
    linarith only [he,mul_pos (pow_pos hp 2) (pow_pos hm 2)]
  · intro big
    let c := 2*L.q-1
    have hc : 0 < c := by unfold c; linarith
    have hc1 : c ≤ 1 := by unfold c; linarith
    have hc' : c ≤ aligned L.q c := by
      unfold aligned
      rw [le_div_iff₀ (by positivity)]
      have le : (L.q*c)^2 ≤ c := by
        have t := mul_le_of_le_one_left hc.le hu.le
        nlinarith [mul_pos hp hc]
      have ce : 2*L.q = 1+c := by unfold c; ring
      rw [ce]
      nlinarith
    have floor (n : ℕ) : c ≤ order L n := by
      induction n with
      | zero => exact hc1
      | succ n ih => exact hc'.trans (mono hc.le ih (rng n).2)
    exact hc.trans_le (ge_of_tendsto lim (Eventually.of_forall floor))

/-! ### From comparison likelihoods to the earlier oscillator network -/

open Unification.OscillatorMass Unification.ResistanceWhole

/-- Mean square-root likelihood overlap of the two conditional reports. -/
def overlap (P : Law) := P.avg (fun x => Real.sqrt (1-x^2))

/-- Squared contrast. Its interpretation as a squared gap is proved below. -/
def contrast (P : Law) := 1 - overlap P

theorem overlap_bounds (P : Law) : 0 ≤ overlap P ∧ overlap P ≤ 1 := by
  constructor
  · calc
      0 = P.avg (fun _ => 0) := (P.const 0).symm
      _ ≤ overlap P := P.mono fun x _ _ => Real.sqrt_nonneg _
  · calc
      overlap P ≤ P.avg (fun _ => 1) :=
        P.mono fun x _ _ => Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg x))
      _ = 1 := P.const 1

theorem sandwich (P : Law) : info P / 2 ≤ contrast P ∧ contrast P ≤ info P := by
  have est (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
      1+(-1)*x^2 ≤ Real.sqrt (1-x^2) ∧ Real.sqrt (1-x^2) ≤ 1+(-1/2)*x^2 := by
    have e := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith)
    have u := Real.sqrt_le_one.mpr (sub_le_self (1:ℝ) (sq_nonneg x))
    have a := Real.sqrt_nonneg (1-x^2)
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (1-Real.sqrt (1-x^2))]
  have l : 1+(-1)*info P ≤ overlap P := by
    unfold info
    rw [← P.affine]
    exact P.mono fun x hx hu => (est x hx hu).1
  have r : overlap P ≤ 1+(-1/2)*info P := by
    unfold info
    rw [← P.affine]
    exact P.mono fun x hx hu => (est x hx hu).2
  unfold contrast
  constructor <;> linarith

/-- Use a square-root likelihood for each endpoint and include the
    comparison with signs exchanged. These are squared link responses. -/
def linkPower (x a b : ℝ) :=
  let r := Real.sqrt ((1+x)/2)
  let s := Real.sqrt ((1-x)/2)
  (r*a-s*b)^2 + (s*a-r*b)^2

theorem link_identity (a b x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    linkPower x a b = (a^2+b^2) + (-2*a*b)*Real.sqrt (1-x^2) := by
  have hr : 0 ≤ (1+x)/2 := by linarith
  have hs : 0 ≤ (1-x)/2 := by linarith
  have prod : Real.sqrt (1-x^2) = 2*Real.sqrt ((1+x)/2)*Real.sqrt ((1-x)/2) := by
    have h : (2*Real.sqrt ((1+x)/2)*Real.sqrt ((1-x)/2))^2 = 1-x^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hr,Real.sq_sqrt hs]
      ring
    rw [← h,Real.sqrt_sq (by positivity)]
  unfold linkPower
  dsimp only
  rw [prod]
  linarith only [congrArg (fun t => t*(a^2+b^2)) (Real.sq_sqrt hr),
    congrArg (fun t => t*(a^2+b^2)) (Real.sq_sqrt hs)]

def gain (P : Law) := (Real.sqrt (1+overlap P) + Real.sqrt (contrast P))/2
def other (P : Law) := (Real.sqrt (1+overlap P) - Real.sqrt (contrast P))/2

theorem gains (P : Law) :
    (gain P - other P)^2 = contrast P ∧
    2*gain P*other P = overlap P ∧ gain P^2 + other P^2 = 1 := by
  obtain ⟨h0,h1⟩ := overlap_bounds P
  have a := Real.sq_sqrt (show 0 ≤ 1+overlap P by linarith)
  have b := Real.sq_sqrt (show 0 ≤ contrast P from sub_nonneg.mpr h1)
  have c : contrast P = 1-overlap P := rfl
  unfold gain other
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c]

/-- Averaging comparison power, rather than averaging signed amplitudes,
    gives an exact representation by a single pair of gains. -/
theorem effective (P : Law) (a b : ℝ) :
    P.avg (fun x => linkPower x a b) =
      (gain P*a-other P*b)^2+(other P*a-gain P*b)^2 := by
  let g := fun x => (a^2+b^2) + (-2*a*b)*Real.sqrt (1-x^2)
  have eq : P.avg (fun x => linkPower x a b) = P.avg g :=
    le_antisymm (P.mono fun x hx hu => (link_identity a b x hx hu).le)
      (P.mono fun x hx hu => (link_identity a b x hx hu).ge)
  rw [eq]
  unfold g
  rw [P.affine]
  change (a^2+b^2) + (-2*a*b)*overlap P = _
  linarith only [congrArg (fun z => (a^2+b^2)*z) (gains P).2.2,
    congrArg (fun z => (2*a*b)*z) (gains P).2.1]

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ElectricNetwork V}

theorem gap (P : Law) (hw : 0 < weight N (fun _ => 1)) :
    IsLeast {r : ℝ | ∃ E f z, NetworkMode N (gain P) (other P) E f z ∧ r = E^2}
      (contrast P) := by
  have h : 0 ≤ gain P*other P := by linarith only [(gains P).2.1,(overlap_bounds P).1]
  exact (gains P).1 ▸ network_minimum hw h

theorem gap_closes (L : Link) (h : 2*L.q^2 ≤ 1) :
    Tendsto (fun n => contrast (tree L n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (decay L h)
    (fun _ => sub_nonneg.mpr (overlap_bounds _).2) (fun _ => (sandwich _).2)

theorem gap_floor (L : Link) (h : 1 < 2*L.q^2) (n : ℕ) :
    (L.q^2-1/2)/2 ≤ contrast (tree L n) :=
  (div_le_div_of_nonneg_right (survives L h n) (by norm_num : (0:ℝ) ≤ 2)).trans
    (sandwich _).1

/-! ### Depth and independent evidence are different indices -/

/-- At critical transmission the posterior second moment decays as 1/n. -/
theorem critical (L : Link) (hc : 2*L.q^2 = 1) (n : ℕ) :
    1/((n:ℝ)+1) ≤ info (tree L n) ∧ info (tree L n) ≤ 4/((n:ℝ)+4) := by
  induction n with
  | zero =>
    change 1/((0:ℕ)+1:ℝ) ≤ (1:ℝ)^2 ∧ (1:ℝ)^2 ≤ 4/((0:ℕ)+4:ℝ)
    norm_num
  | succ n ih =>
    let x := info (tree L n)
    let y := info (tree L (n+1))
    have lo : 0 ≤ x := (bounds _).1
    have hi : x ≤ 1 := (bounds _).2
    have y0 : 0 ≤ y := (bounds _).1
    have l : x-x^2/2 ≤ y := by
      have b : 2*(L.q^2*x)-2*(L.q^2*x)^2 ≤ y := (moment_step L (tree L n)).2.1
      rw [show L.q^2 = 1/2 by linarith] at b
      linarith only [b]
    have u : y ≤ x-x^2/4 := by
      have b : y ≤ 2*(L.q^2*x)-(L.q^2*x)^2 := (moment_step L (tree L n)).2.2
      rw [show L.q^2 = 1/2 by linarith] at b
      linarith only [b]
    have a : 1 ≤ x*(n+1 : ℝ) := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp ih.1
    have b : x*(n+4 : ℝ) ≤ 4 := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+4)).mp ih.2
    change 1/((↑(n+1):ℝ)+1) ≤ y ∧ y ≤ 4/((↑(n+1):ℝ)+4)
    rw [Nat.cast_succ,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    constructor
    · have h : x ≤ y*(1+x) := by
        linarith only [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1+x),
          mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hi)]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+x)
      linarith only [a,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)+1+1)]
    · linarith only [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)+1+4),
        mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ 1-x/4),sq_nonneg x]

/-- Resolving the two sign possibilities preserves the product of
    their classical overlaps. -/
theorem pair_overlap {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) :
    pair a b (fun x => Real.sqrt (1-x^2)) = Real.sqrt ((1-a^2)*(1-b^2)) := by
  have hp : 0 < 1+a*b := by positivity
  have hm : 0 < 1-a*b := by nlinarith
  have u : 0 ≤ 1-a^2 := by nlinarith
  have v : 0 ≤ 1-b^2 := by nlinarith
  have e (c d : ℝ) (hd : 0 < d) (h : d^2-c^2 = (1-a^2)*(1-b^2)) :
      d/2 * Real.sqrt (1-(c/d)^2) = Real.sqrt ((1-a^2)*(1-b^2))/2 := by
    rw [show 1-(c/d)^2 = (1-a^2)*(1-b^2)/d^2 by field_simp; linarith only [h],
      Real.sqrt_div (mul_nonneg u v),Real.sqrt_sq hd.le]
    field_simp
  unfold pair
  rw [e (a+b) _ hp (by ring),e |a-b| _ hm (by rw [sq_abs]; ring)]
  ring

/-- Single-child overlap conditional on its reported reliability. -/
def rootFactor (L : Link) (x : ℝ) := Real.sqrt (1-(L.q*x)^2)

theorem transmission (L : Link) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ L.q*x ∧ L.q*x < 1 ∧ 1-L.q^2 ≤ 1-(L.q*x)^2 := by
  have e := mul_le_of_le_one_right L.pos.le hu
  exact ⟨mul_nonneg L.pos.le hx,e.trans_lt L.lt,sub_le_sub_left
    (pow_le_pow_left₀ (mul_nonneg L.pos.le hx) e 2) _⟩

/-- The two child experiments have identical laws and are conditionally
    independent. The overlap at the parent is the square of their mean. -/
theorem overlap_step (L : Link) (P : Law) :
    overlap (step L P) = (P.avg (rootFactor L))^2 := by
  have avg (c : ℝ) : P.avg (fun y => c*rootFactor L y) = c*P.avg (rootFactor L) := by
    simpa using P.affine (rootFactor L) 0 c
  have h (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
      P.avg (fun y => pair (L.q*x) (L.q*y) (fun t => Real.sqrt (1-t^2))) =
        P.avg (rootFactor L)*rootFactor L x := by
    obtain ⟨a,b,c⟩ := transmission L hx hu
    have e (y : ℝ) (hy : 0 ≤ y) (hv : y ≤ 1) :
        pair (L.q*x) (L.q*y) (fun t => Real.sqrt (1-t^2)) = rootFactor L x*rootFactor L y := by
      obtain ⟨d,f,_⟩ := transmission L hy hv
      rw [pair_overlap a b d f,Real.sqrt_mul (by nlinarith : 0 ≤ 1-(L.q*x)^2)]
      rfl
    rw [mul_comm (P.avg (rootFactor L)),← avg]
    exact le_antisymm (P.mono fun y hy hv => (e y hy hv).le)
      (P.mono fun y hy hv => (e y hy hv).ge)
  rw [pow_two,← avg]
  exact le_antisymm (P.mono fun x hx hu => (h x hx hu).le)
    (P.mono fun x hx hu => (h x hx hu).ge)

/-- The two links out of the root set a sharp noise floor. Even an
    arbitrarily deep boundary cannot outperform the first layer. -/
theorem noise_floor (L : Link) (n : ℕ) :
    1-L.q^2 ≤ overlap (tree L (n+1)) := by
  have h : Real.sqrt (1-L.q^2) ≤ (tree L n).avg (rootFactor L) :=
    ((tree L n).const _).ge.trans ((tree L n).mono fun _ hx hu =>
      Real.sqrt_le_sqrt (transmission L hx hu).2.2)
  rw [tree,overlap_step]
  exact (Real.sq_sqrt (by nlinarith [L.pos,L.lt] : 0 ≤ 1-L.q^2)).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

theorem noisy (L : Link) (n : ℕ) : 0 < overlap (tree L (n+1)) :=
  lt_of_lt_of_le (by nlinarith [L.pos,L.lt] : 0 < 1-L.q^2) (noise_floor L n)

/-- Depth zero is a perfect copy. Start at depth one to obtain finite scores. -/
def score (L : Link) (n : ℕ) := -Real.log (overlap (tree L (n+1)))

theorem score_bounds (L : Link) (n : ℕ) :
    info (tree L (n+1))/2 ≤ score L n ∧
      score L n ≤ info (tree L (n+1)) / (1-L.q^2) := by
  have h := noisy L n
  obtain ⟨l,u⟩ := sandwich (tree L (n+1))
  unfold contrast at l u
  unfold score
  constructor
  · linarith only [l,Real.log_le_sub_one_of_pos h]
  · have t := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at t
    have b := Real.log_nonpos h.le (overlap_bounds _).2
    apply (le_div_iff₀ (by nlinarith [L.lt,L.pos] : 0 < 1-L.q^2)).mpr
    have a := mul_le_mul_of_nonneg_right t h.le
    rw [sub_mul, inv_mul_cancel₀ h.ne'] at a
    exact (mul_le_mul_of_nonneg_left (noise_floor L n) (neg_nonneg.mpr b)).trans
      (by linarith only [a,u])

theorem finite_score (L : Link) (h : 2*L.q^2 < 1) : Summable (score L) := by
  have exp (n : ℕ) : info (tree L n) ≤ (2*L.q^2)^n := by
    induction n with
    | zero => rw [pow_zero]; exact (bounds _).2
    | succ n ih =>
      have e : info (tree L (n+1)) ≤ 2*(L.q^2*info (tree L n)) -
          (L.q^2*info (tree L n))^2 := (moment_step L (tree L n)).2.2
      rw [pow_succ]
      linarith only [e,mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2*L.q^2),
        sq_nonneg (L.q^2*info (tree L n))]
  have major := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) h)
  apply (major.div_const (1-L.q^2)).of_nonneg_of_le
  · intro n
    exact (div_nonneg (bounds _).1 (by norm_num : (0:ℝ) ≤ 2)).trans (score_bounds L n).1
  · intro n
    exact (score_bounds L n).2.trans (div_le_div_of_nonneg_right (exp (n+1)) (by nlinarith [L.lt,L.pos]))

/-- An independent observation at each depth provides at least a harmonic
    series of evidence at criticality, even as each individual gap vanishes. -/
theorem growing_score (L : Link) (h : 1 ≤ 2*L.q^2) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, score L i) atTop atTop := by
  let c := if 1 = 2*L.q^2 then (1/4:ℝ) else (L.q^2-1/2)/2
  have hc : 0 < c := by
    unfold c
    split
    · norm_num
    next ne => linarith [lt_of_le_of_ne h ne]
  have lower (n : ℕ) : c*(1/((n:ℝ)+1)) ≤ score L n := by
    apply le_trans _ (score_bounds L n).1
    unfold c
    split
    next he =>
      apply le_trans _ (div_le_div_of_nonneg_right (critical L he.symm (n+1)).1
        (by norm_num : (0:ℝ) ≤ 2))
      rw [Nat.cast_succ]
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    next he =>
      have hs := survives L (lt_of_le_of_ne h he) (n+1)
      refine (mul_le_of_le_one_right (by linarith) ?_).trans
        (div_le_div_of_nonneg_right hs (by norm_num))
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  apply tendsto_atTop_mono _ (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hc)
  intro n
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => lower i

/-- Product of likelihood overlaps for conditionally independent experiments.
    Never apply this to nested layers of the same tree. -/
def pooled (L : Link) (n : ℕ) := ∏ i ∈ Finset.range n, overlap (tree L (i+1))

theorem pooled_eq (L : Link) (n : ℕ) :
    pooled L n = Real.exp (-(∑ i ∈ Finset.range n, score L i)) := by
  simp only [pooled,score,Finset.sum_neg_distrib,neg_neg,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (Real.exp_log (noisy L i)).symm

theorem pooled_threshold (L : Link) :
    Tendsto (pooled L) atTop (𝓝 0) ↔ 1 ≤ 2*L.q^2 := by
  have e : pooled L = fun n => Real.exp (-(∑ i ∈ Finset.range n, score L i)) :=
    funext (pooled_eq L)
  rw [e]
  constructor
  · intro lim
    by_contra! lt
    have pos := (finite_score L lt).hasSum.tendsto_sum_nat.neg.rexp
    exact (Real.exp_pos _).ne (tendsto_nhds_unique lim pos)
  · intro h
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (growing_score L h))

/-! ### Controls on the record interpretation -/

/-- Finite classical likelihood overlap under two alternatives. -/
def affinity {A : Type*} [Fintype A] (p m : A → ℝ) :=
  ∑ i, Real.sqrt (p i*m i)

/-- Conditional independence makes the overlaps multiply. -/
theorem independent {A B : Type*} [Fintype A] [Fintype B]
    (p m : A → ℝ) (r s : B → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i) :
    affinity (fun i : A × B => p i.1*r i.2) (fun i => m i.1*s i.2) =
      affinity p m * affinity r s := by
  unfold affinity
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show p i*r j*(m i*s j) = p i*m i*(r j*s j) by ring,
    Real.sqrt_mul (mul_nonneg (hp i) (hm i))]

/-- Retaining a report and appending any common random processing of it
    leaves its overlap unchanged. This includes copying a report. -/
theorem nested {A B : Type*} [Fintype A] [Fintype B]
    (p m : A → ℝ) (K : A → B → ℝ) (pos : ∀ i j, 0 ≤ K i j)
    (norm : ∀ i, ∑ j, K i j = 1) :
    affinity (fun i : A × B => p i.1*K i.1 i.2) (fun i => m i.1*K i.1 i.2) =
      affinity p m := by
  unfold affinity
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, K i j * Real.sqrt (p i*m i) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show p i*K i j*(m i*K i j) = (K i j)^2*(p i*m i) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pos i j)]
    _ = _ := by rw [← Finset.sum_mul,norm,one_mul]

/-- With the square-root encoding the squared fidelity is (1-S)^2
    for squared gap S. Adding raw squared gaps violates multiplication. -/
theorem raw_gap_control {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s+t ≤ 1) :
    (1-(s+t))^2 < (1-s)^2*(1-t)^2 := by
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (by nlinarith) (sub_nonneg.mpr h) (by decide)

/-- Normalised comparisons impose a trade-off between squared gap
    and the coefficient of network roughness. -/
theorem slope (P : Law) : contrast P + 2*gain P*other P = 1 := by
  rw [(gains P).2.1]
  exact sub_add_cancel _ _

theorem common_slope (P Q : Law)
    (h : gain P*other P = gain Q*other Q) : contrast P = contrast Q := by
  linarith only [h,slope P,slope Q]

/-- At a fixed network roughness the spectral response is affine in
    the measured overlap. At roughness two the label is blind to it. -/
theorem response (P : Law) {E : ℝ} {f : V → ℝ} {z : V → V → ℝ}
    (h : NetworkMode N (gain P) (other P) E f z) :
    E^2 = 1 + overlap P * (roughness N f / 2 - 1) := by
  have e := h.spectrum
  rw [(gains P).1] at e
  unfold contrast at e
  linarith only [e,congrArg (fun x => x*roughness N f) (gains P).2.1]

/-- At the threshold a vanishing individual gap coexists with vanishing
    pooled overlap, given independent experiments at each depth. -/
theorem critical_split (L : Link) (hc : 2*L.q^2 = 1) :
    Tendsto (fun n => contrast (tree L n)) atTop (𝓝 0) ∧
    Tendsto (pooled L) atTop (𝓝 0) :=
  ⟨gap_closes L hc.le, (pooled_threshold L).mpr hc.ge⟩

/-! ### What a common roughness coefficient costs -/

/-- Scaling both amplitudes by r multiplies spectral power by r squared.
    Demanding a common coefficient of one half determines r squared. -/
theorem calibration (P : Law) (hz : 0 < overlap P) (r : ℝ) :
    ((r*gain P)*(r*other P) = 1/2 ↔ r^2 = (overlap P)⁻¹) ∧
    ((r*gain P)*(r*other P) = 1/2 →
      (r*gain P-r*other P)^2 = (overlap P)⁻¹-1) := by
  have eq : 2*((r*gain P)*(r*other P)) = r^2*overlap P := by
    rw [← (gains P).2.1]
    ring
  have iff : (r*gain P)*(r*other P) = 1/2 ↔ r^2 = (overlap P)⁻¹ := by
    rw [← one_div,eq_div_iff hz.ne']
    constructor <;> intro h <;> linarith only [eq,h]
  refine ⟨iff,fun h => ?_⟩
  rw [← mul_sub,mul_pow,(gains P).1,iff.mp h]
  unfold contrast
  rw [mul_sub,mul_one,inv_mul_cancel₀ hz.ne']

/-- When the common coefficient is imposed, the score is log(1+gap²).
    No operation here equates the dimensionless score to proper time. -/
theorem calibrated_score (L : Link) (n : ℕ) (r : ℝ)
    (h : (r*gain (tree L (n+1)))*(r*other (tree L (n+1))) = 1/2) :
    score L n = Real.log (1+(r*gain (tree L (n+1))-r*other (tree L (n+1)))^2) := by
  rw [(calibration _ (noisy L n) r).2 h,add_sub_cancel,Real.log_inv]
  rfl

/-- The two decisions have different thresholds on exactly the same input.
    Neither decision uses the direction of the parent sign. -/
theorem critical_witness (L : Link) (hc : 2*L.q^2 = 1) :
    (∃ m : ℝ, 0 < m ∧ Tendsto (order L) atTop (𝓝 m)) ∧
    Tendsto (fun n => contrast (tree L n)) atTop (𝓝 0) ∧
    Tendsto (pooled L) atTop (𝓝 0) := by
  obtain ⟨m,lim,_,_,_,iff⟩ := order_limit L
  exact ⟨⟨m,iff.mpr (by nlinarith [L.pos,L.lt]),lim⟩,critical_split L hc⟩

/-- General calibration control. A readout can be disconnected from
    the comparison even when the statistical channel has a positive floor. -/
theorem disconnected (L : Link) (h : 1 < 2*L.q^2) (n : ℕ)
    (hw : 0 < weight N (fun _ => 1)) (u : ℝ) :
    0 < info (tree L n) ∧
    IsLeast {r : ℝ | ∃ E f z, NetworkMode N u u E f z ∧ r = E^2} 0 := by
  refine ⟨by linarith [survives L h n],?_⟩
  simpa using network_minimum hw (mul_self_nonneg u)

/-- If a nonnegative reading depends only on positive overlap and adds
    for every independent composition, its only freedom is its unit.
    Order and duration are not assumed by this scalar functional equation. -/
theorem additive_reading (T : ℝ → ℝ)
    (pos : ∀ z, 0 < z → z ≤ 1 → 0 ≤ T z)
    (add : ∀ z w, 0 < z → z ≤ 1 → 0 < w → w ≤ 1 → T (z*w) = T z + T w) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ z, 0 < z → z ≤ 1 → T z = k*(-Real.log z) := by
  let g := fun x => T (Real.exp (-x))
  have nz : ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx =>
    pos _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have plus : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y := by
    intro x y hx hy
    unfold g
    rw [neg_add,Real.exp_add]
    exact add _ _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
      (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
  refine ⟨g 1,nz 1 zero_le_one,?_⟩
  intro z hz hu
  have eq := additive_linear g nz plus (neg_nonneg.mpr (Real.log_nonpos hz.le hu))
  unfold g at eq ⊢
  rw [neg_neg,Real.exp_log hz,mul_comm] at eq
  exact eq

/-- Strict distinction at any finite depth, including the fading regime. -/
theorem positive_info (L : Link) (n : ℕ) : 0 < info (tree L n) := by
  induction n with
  | zero => change (0 : ℝ) < (1 : ℝ)^2; norm_num
  | succ n ih =>
    exact lt_of_lt_of_le (mul_pos (pow_pos L.pos 2) ih) (moment_step L (tree L n)).1

theorem individual_fades (L : Link) (h : 2*L.q^2 ≤ 1) :
    Tendsto (score L) atTop (𝓝 0) := by
  have lim := (tendsto_add_atTop_iff_nat 1).mpr (decay L h)
  have upper := lim.div_const (1-L.q^2)
  rw [zero_div] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n => (div_nonneg (positive_info L (n+1)).le
      (by norm_num : (0:ℝ) ≤ 2)).trans (score_bounds L n).1) (fun n => (score_bounds L n).2)

/-- This scale is a new choice. It is required to achieve a common
    coefficient 1/2 on the very same graph and roughness observable. -/
def scale (L : Link) (n : ℕ) := Real.sqrt ((overlap (tree L (n+1)))⁻¹)
def leftGain (L : Link) (n : ℕ) := scale L n * gain (tree L (n+1))
def rightGain (L : Link) (n : ℕ) := scale L n * other (tree L (n+1))

theorem shared (L : Link) (n : ℕ) :
    leftGain L n * rightGain L n = 1/2 ∧ leftGain L n ≠ rightGain L n ∧
    score L n = Real.log (1 + (leftGain L n-rightGain L n)^2) := by
  have eq : leftGain L n * rightGain L n = 1/2 := by
    refine (calibration _ (noisy L n) (scale L n)).1.mpr ?_
    unfold scale
    exact Real.sq_sqrt (inv_pos.mpr (noisy L n)).le
  have e : score L n = Real.log (1+(leftGain L n-rightGain L n)^2) :=
    calibrated_score L n _ eq
  refine ⟨eq,?_,e⟩
  intro bad
  have p := lt_of_lt_of_le (half_pos (positive_info L (n+1))) (score_bounds L n).1
  rw [bad,sub_self] at e
  simp at e
  exact p.ne' e

/-- Exchanging the sign labels leaves the response exactly invariant. -/
theorem sign_blind (x a b : ℝ) : linkPower (-x) a b = linkPower x a b := by
  simp only [linkPower, sub_neg_eq_add, ← sub_eq_add_neg]
  exact add_comm _ _

/-- Before fixing a common slope, the raw law cannot obey the earlier
    independent exponential rule at every possible contrast. -/
theorem incompatible : ¬ OscillatorMass.Law (fun s => (1-s)^2) := by
  intro h
  have e := h.split (1/4) (1/4) (by norm_num) (by norm_num)
  norm_num at e

/-! ### A local test for the two thresholds -/

/-- For two conditionally independent reports of reliability q the
    raw squared gap is q squared. This is a depth-one calculation. -/
theorem first_overlap (L : Link) : overlap (tree L 1) = 1-L.q^2 := by
  have h : 0 < 1-L.q^2 := by nlinarith [L.pos,L.lt]
  have d : 0 < 1+L.q*L.q := by nlinarith [sq_nonneg L.q]
  have eq : 1-((L.q+L.q)/(1+L.q*L.q))^2 = ((1-L.q^2)/(1+L.q*L.q))^2 := by
    field_simp
    ring
  change pair (L.q*1) (L.q*1) (fun x => Real.sqrt (1-x^2)) = _
  simp only [pair,mul_one,sub_self,abs_zero,zero_div,zero_pow (by decide : 2 ≠ 0),
    sub_zero,Real.sqrt_one,eq,Real.sqrt_sq (div_pos h d).le]
  field_simp
  ring

def localGapSq (L : Link) := (leftGain L 0-rightGain L 0)^2

theorem first_gap (L : Link) : localGapSq L = L.q^2/(1-L.q^2) := by
  have h : 0 < 1-L.q^2 := by nlinarith [L.pos,L.lt]
  have eq := (calibration _ (noisy L 0) (scale L 0)).2 (shared L 0).1
  change localGapSq L = (overlap (tree L 1))⁻¹ - 1 at eq
  rw [eq,first_overlap]
  field_simp
  ring

/-- A single calibrated readout distinguishes the two thresholds in
    this family. Both numbers depend on the choice of coefficient 1/2. -/
theorem diagnose (L : Link) :
    (1/3 < localGapSq L ↔ 1 < 2*L.q) ∧
    (1 < localGapSq L ↔ 1 < 2*L.q^2) ∧
    (localGapSq L = 1 ↔ 2*L.q^2 = 1) := by
  have h : 0 < 1-L.q^2 := by nlinarith [L.pos,L.lt]
  rw [first_gap,lt_div_iff₀ h,lt_div_iff₀ h,div_eq_iff h.ne']
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro e <;> nlinarith [L.pos]

/-- The optional equilibrium parametrisation uses weights exp(K), exp(-K)
    for agreement and disagreement. K is a supplied dimensionless coupling. -/
theorem thermal_link (L : Link) (K : ℝ) (h : L.q = Real.tanh K) :
    (1+L.q)/2 = Real.exp K/(Real.exp K+Real.exp (-K)) ∧
    localGapSq L = Real.sinh K ^ 2 := by
  constructor
  · rw [h,Real.tanh_eq]
    have d : 0 < Real.exp K+Real.exp (-K) := by positivity
    field_simp
    ring
  · rw [first_gap,div_eq_iff (by nlinarith [L.pos,L.lt] : 1-L.q^2 ≠ 0),
      h,Real.tanh_eq_sinh_div_cosh,div_pow]
    have c := Real.cosh_pos K
    field_simp
    rw [Real.cosh_sq]
    ring


/-! ### A composition test for the comparison rule -/

/-- Sum a local cross coefficient over mutually exclusive outcomes.
    For a three-outcome experiment and an independent copy with the
    hypotheses exchanged, require that the two totals multiply. -/
def Mirror (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ p m : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ m i) →
    ∑ i, p i = 1 → ∑ i, m i = 1 →
      (∑ i, ∑ j, w (p i*m j) (m i*p j)) =
        (∑ i, w (p i) (m i)) * (∑ j, w (m j) (p j))

/-- Only the first outcome can occur under both preparations. Pairing
    the experiment with its mirror makes this one shared outcome blind.
    The premises apply to totals. No pointwise product rule is assumed. -/
theorem forced_cross (w : ℝ → ℝ → ℝ)
    (pos : ∀ p m, 0 ≤ p → 0 ≤ m → 0 ≤ w p m)
    (swap : ∀ p m, w p m = w m p)
    (blind : ∀ t, 0 ≤ t → w t t = t) (exclusive : ∀ t, 0 ≤ t → w t 0 = 0)
    (test : Mirror w) {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : w u v = Real.sqrt (u*v) := by
  let p : Fin 3 → ℝ := ![u,1-u,0]
  let m : Fin 3 → ℝ := ![v,0,1-v]
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i <;> simp [p,hu,hu']
  have hm : ∀ i, 0 ≤ m i := by
    intro i
    fin_cases i <;> simp [m,hv,hv']
  have a := sub_nonneg.mpr hu'
  have b := sub_nonneg.mpr hv'
  have other (t : ℝ) (ht : 0 ≤ t) : w 0 t = 0 := (swap 0 t).trans (exclusive t ht)
  have h := test p m hp hm (by simp [p,Fin.sum_univ_three])
    (by simp [m,Fin.sum_univ_three])
  simp (disch := positivity) [p,m,Fin.sum_univ_three,mul_comm v u,blind,exclusive,other,swap v u] at h
  rw [h,← pow_two,Real.sqrt_sq (pos u v hu hv)]

theorem mirror_sqrt : Mirror (fun p m => Real.sqrt (p*m)) := by
  intro p m hp hm _ _
  have h := independent p m m p hp hm
  unfold affinity at h
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Keeping just the common probability mass has the same blind and
    exclusive limits, but fails the independent mirror experiment. -/
theorem min_control : ¬ Mirror (min : ℝ → ℝ → ℝ) := by
  intro h
  have e := forced_cross min (fun _ _ a b => le_min a b) min_comm (fun t _ => min_self t)
    (fun _ ht => min_eq_right ht) h (u := 1) (v := 1/4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have r := congrArg (fun t : ℝ => t^2) e
  rw [Real.sq_sqrt (by norm_num)] at r
  norm_num at r

/-- The cross term is forced within the class of normalised quadratic
    comparisons. For a symmetric sign report, the two outcomes exchange
    the likelihoods. Averaging gives the previously derived network gains. -/
theorem forced_response (w : ℝ → ℝ → ℝ)
    (pos : ∀ p m, 0 ≤ p → 0 ≤ m → 0 ≤ w p m)
    (swap : ∀ p m, w p m = w m p)
    (blind : ∀ t, 0 ≤ t → w t t = t) (exclusive : ∀ t, 0 ≤ t → w t 0 = 0)
    (test : Mirror w) (P : Law) (a b : ℝ) :
    P.avg (fun x => a^2+b^2-2*a*b*(w ((1+x)/2) ((1-x)/2) + w ((1-x)/2) ((1+x)/2))) =
      (gain P*a-other P*b)^2+(other P*a-gain P*b)^2 := by
  rw [← effective]
  have h (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
      a^2+b^2-2*a*b*(w ((1+x)/2) ((1-x)/2) + w ((1-x)/2) ((1+x)/2)) = linkPower x a b := by
    have hp : 0 ≤ (1+x)/2 := by linarith
    have hm : 0 ≤ (1-x)/2 := by linarith
    rw [swap ((1-x)/2),forced_cross w pos swap blind exclusive test hp (by linarith) hm (by linarith),
      Real.sqrt_mul hp]
    unfold linkPower
    dsimp only
    linarith only [congrArg (fun t => t*(a^2+b^2)) (Real.sq_sqrt hp),
      congrArg (fun t => t*(a^2+b^2)) (Real.sq_sqrt hm)]
  exact le_antisymm (P.mono fun x hx hu => (h x hx hu).le)
    (P.mono fun x hx hu => (h x hx hu).ge)

/-! ### Operational bounds -/

/-- Equal-prior probability of error when choosing the more likely sign. -/
def risk {A : Type*} [Fintype A] (p m : A → ℝ) :=
  (∑ i, min (p i) (m i))/2

/-- Vanishing overlap and vanishing error are equivalent for finite reports,
    even when the number of possible reports grows. -/
theorem risk_bounds {A : Type*} [Fintype A] (p m : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i) (np : ∑ i, p i = 1) (nm : ∑ i, m i = 1) :
    affinity p m ^ 2 / 4 ≤ risk p m ∧ risk p m ≤ affinity p m / 2 := by
  let u := fun i => min (p i) (m i)
  let v := fun i => max (p i) (m i)
  have hu (i) : 0 ≤ u i := le_min (hp i) (hm i)
  have hv (i) : 0 ≤ v i := (hp i).trans (le_max_left _ _)
  have e (i) : p i*m i = u i*v i := by
    unfold u v
    rcases le_total (p i) (m i) with a | a
    · rw [min_eq_left a,max_eq_right a]
    · rw [min_eq_right a,max_eq_left a,mul_comm]
  have z : affinity p m = ∑ i, Real.sqrt (u i)*Real.sqrt (v i) := by
    exact Finset.sum_congr rfl fun i _ => by rw [e,Real.sqrt_mul (hu i)]
  have bound : ∑ i, v i ≤ 2 := by
    calc
      _ ≤ ∑ i, (p i + m i) := Finset.sum_le_sum fun i _ =>
        max_le (le_add_of_nonneg_right (hm i)) (le_add_of_nonneg_left (hp i))
      _ = 2 := by rw [Finset.sum_add_distrib,np,nm]; norm_num
  change affinity p m ^ 2 / 4 ≤ (∑ i, u i)/2 ∧ (∑ i, u i)/2 ≤ affinity p m/2
  constructor
  · have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (u i)) (fun i => Real.sqrt (v i))
    simp only [Real.sq_sqrt (hu _), Real.sq_sqrt (hv _)] at cs
    rw [z]
    linarith only [cs,mul_le_mul_of_nonneg_left bound (show 0 ≤ ∑ i, u i from Finset.sum_nonneg fun i _ => hu i)]
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e]
    have h : u i ≤ v i := (min_le_left (p i) (m i)).trans (le_max_left _ _)
    have le : u i ^ 2 ≤ u i * v i := by rw [pow_two]; exact mul_le_mul_of_nonneg_left h (hu i)
    exact (Real.sqrt_sq (hu i)).ge.trans (Real.sqrt_le_sqrt le)

/-- The first layer maximises the individual score, including in the
    ordered regime. -/
theorem score_cap (L : Link) (n : ℕ) :
    score L n ≤ score L 0 ∧ score L 0 = -Real.log (1-L.q^2) := by
  have e : score L 0 = -Real.log (1-L.q^2) := by
    unfold score
    rw [first_overlap]
  exact ⟨e.symm ▸ (show score L n ≤ -Real.log (1-L.q^2) from
    neg_le_neg (Real.log_le_log (by nlinarith [L.pos,L.lt]) (noise_floor L n))),e⟩

/-! ### Which quadratic can a likelihood update preserve? -/

/-- The most general homogeneous real quadratic in two likelihood weights. -/
def quad (A B C x y : ℝ) := A*x^2 + 2*B*x*y + C*y^2

/-- A positive report multiplies the weights by 1+q and 1-q up to a
    common scale. This fixes the odds update and leaves the scale free.
    Test only nonnegative input weights. -/
def Preserves (L : Link) (r A B C : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    quad A B C (r*(1+L.q)*x) (r*(1-L.q)*y) = quad A B C x y

/-- A nondegenerate invariant quadratic must be proportional to xy.
    Its existence forces exactly the scale that sets the two-report
    oscillator roughness coefficient to 1/2. -/
theorem filter_geometry (L : Link) {r A B C : ℝ} (hr : 0 < r)
    (nd : A*C-B^2 ≠ 0) :
    Preserves L r A B C ↔ A = 0 ∧ C = 0 ∧
      (r*gain (tree L 1))*(r*other (tree L 1)) = 1/2 := by
  rw [(calibration _ (noisy L 0) r).1,first_overlap,
    ← one_div,eq_div_iff (by nlinarith [L.pos,L.lt] : 1-L.q^2 ≠ 0)]
  let u := r*(1+L.q)
  let v := r*(1-L.q)
  have uv : v < u := by
    unfold v u
    exact mul_lt_mul_of_pos_left (by linarith [L.pos]) hr
  have pv : 0 < v := mul_pos hr (sub_pos.mpr L.lt)
  have pu := pv.trans uv
  have gap : v^2 < u^2 := by nlinarith
  have e : r^2*(1-L.q^2) = u*v := by unfold u v; ring
  rw [e]
  constructor
  · intro h
    have a : A*u^2 = A := by simpa [quad,u] using h 1 0 (by norm_num) le_rfl
    have c : C*v^2 = C := by simpa [quad,v] using h 0 1 le_rfl (by norm_num)
    have b : A*u^2+2*B*u*v+C*v^2 = A+2*B+C := by
      simpa [quad,u,v] using h 1 1 (by norm_num) (by norm_num)
    have bn : B ≠ 0 := by
      intro bz
      have an : A ≠ 0 := fun az => nd (by simp [az,bz])
      have cn : C ≠ 0 := fun cz => nd (by simp [cz,bz])
      have aa : u^2 = 1 := mul_left_cancel₀ an (a.trans (mul_one A).symm)
      have cc : v^2 = 1 := mul_left_cancel₀ cn (c.trans (mul_one C).symm)
      linarith only [aa,cc,gap]
    have one : u*v = 1 := mul_left_cancel₀ bn (by linarith only [a,c,b] : B*(u*v) = B*1)
    have gt : 1 < u^2 := by nlinarith [mul_lt_mul_of_pos_left uv pu]
    have lt : v^2 < 1 := by nlinarith [mul_lt_mul_of_pos_right uv pv]
    exact ⟨(mul_eq_zero.mp (by linarith only [a] : A*(u^2-1) = 0)).resolve_right
      (sub_ne_zero.mpr gt.ne'),(mul_eq_zero.mp (by linarith only [c] : C*(v^2-1) = 0)).resolve_right
      (sub_ne_zero.mpr lt.ne),one⟩
  · rintro ⟨rfl,rfl,h⟩ x y _ _
    change quad 0 B 0 (u*x) (v*y) = quad 0 B 0 x y
    unfold quad
    linarith only [congrArg (fun z => 2*B*x*y*z) h]

/-- Total weight and signed excess transform as a 1+1 boost. The squared
    off-diagonal entry is the calibrated squared gap from the first pair.
    No interpretation of those two coordinates as events is needed. -/
theorem filter_boost (L : Link) (x y : ℝ) :
    let r := scale L 0
    let p := r*(1+L.q)*x
    let m := r*(1-L.q)*y
    p+m = r*(x+y) + r*L.q*(x-y) ∧
    p-m = r*L.q*(x+y) + r*(x-y) ∧
    (p+m)^2-(p-m)^2 = (x+y)^2-(x-y)^2 ∧
    (r*L.q)^2 = localGapSq L := by
  have h : scale L 0 ^ 2 = (1-L.q^2)⁻¹ := by
    have e := (calibration _ (noisy L 0) (scale L 0)).1.mp (shared L 0).1
    rw [show (0:ℕ)+1 = 1 by rfl,first_overlap] at e
    exact e
  have t : scale L 0 ^ 2 * (1-L.q^2) = 1 := by
    rw [h,inv_mul_cancel₀ (by nlinarith [L.pos,L.lt])]
  dsimp only
  refine ⟨by ring,by ring,?_,?_⟩
  · linarith only [congrArg (fun z => 4*x*y*z) t]
  · rw [mul_pow,h,first_gap,div_eq_mul_inv,mul_comm]

/-- Dividing both sign likelihoods by the same reference weight
    leaves their ratio unchanged. The weight has mean one under the original
    reliability law. After division by w the determinant condition for
    each update is r²(1-(qx)²) = w². We enforce this on the whole interval. -/
def Reference (L : Link) (n : ℕ) (r : ℝ) (w : ℝ → ℝ) : Prop :=
  (tree L n).avg w = 1 ∧ ∀ x, 0 ≤ x → x ≤ 1 →
    0 < w x ∧ r^2*(1-(L.q*x)^2) = w x ^ 2

theorem mean_scale (L : Link) (n : ℕ) :
    0 < scale L n ∧ scale L n * (tree L n).avg (rootFactor L) = 1 := by
  have p := noisy L n
  have s : 0 < scale L n := Real.sqrt_pos.mpr (inv_pos.mpr p)
  have e : scale L n ^ 2 * overlap (tree L (n+1)) = 1 := by
    unfold scale
    rw [Real.sq_sqrt (inv_pos.mpr p).le, inv_mul_cancel₀ p.ne']
  rw [tree,overlap_step,← mul_pow] at e
  have h : 0 ≤ (tree L n).avg (rootFactor L) :=
    ((tree L n).const 0).ge.trans ((tree L n).mono fun _ _ _ => Real.sqrt_nonneg _)
  exact ⟨s, by nlinarith [mul_nonneg s.le h]⟩

/-- With variable reliability, a single scale preserves the quadratic
    for each outcome only with a specific reference density. Conversely
    that density works at every depth, including for a neutral report. -/
theorem unique_reference (L : Link) (n : ℕ) {r : ℝ} (hr : 0 < r) (w : ℝ → ℝ) :
    Reference L n r w ↔ r = scale L n ∧
      ∀ x, 0 ≤ x → x ≤ 1 → w x = r * rootFactor L x := by
  have avg : (tree L n).avg (fun x => r*rootFactor L x) =
      r * (tree L n).avg (rootFactor L) := by
    simpa using (tree L n).affine (rootFactor L) 0 r
  have pos (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) : 0 < 1-(L.q*x)^2 :=
    lt_of_lt_of_le (by nlinarith [L.pos,L.lt] : 0 < 1-L.q^2) (transmission L hx hu).2.2
  have eq (h : ∀ x, 0 ≤ x → x ≤ 1 → w x = r * rootFactor L x) :
      (tree L n).avg w = r * (tree L n).avg (rootFactor L) := by
    rw [← avg]
    exact le_antisymm ((tree L n).mono fun x a b => (h x a b).le)
      ((tree L n).mono fun x a b => (h x a b).ge)
  have e := (mean_scale L n).2
  constructor
  · rintro ⟨norm,h⟩
    have f (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) : w x = r * rootFactor L x := by
      obtain ⟨p,b⟩ := h x hx hu
      rw [← Real.sqrt_sq p.le,← b,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
      rfl
    have ne : (tree L n).avg (rootFactor L) ≠ 0 := fun z => by simp [z] at e
    exact ⟨mul_right_cancel₀ ne ((eq f).symm.trans (norm.trans e.symm)),f⟩
  · rintro ⟨a,h⟩
    refine ⟨(eq h).trans (by rw [a,e]),?_⟩
    intro x hx hu
    rw [h x hx hu]
    exact ⟨mul_pos hr (Real.sqrt_pos.mpr (pos x hx hu)), by
      unfold rootFactor
      rw [mul_pow r,Real.sq_sqrt (pos x hx hu).le]⟩

/-- A neutral and an informative report cannot both preserve area with
    the original reference weights. They occur already after one pair. -/
theorem unweighted_control (L : Link) (r : ℝ) {x : ℝ} (hx : 0 < x) :
    ¬ (r^2*(1-(L.q*0)^2) = 1 ∧ r^2*(1-(L.q*x)^2) = 1) := by
  rintro ⟨a,b⟩
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one] at a
  rw [a,one_mul] at b
  linarith [pow_pos (mul_pos L.pos hx) 2]

end Unification.RecordTree

#print axioms Unification.RecordTree.bayes
#print axioms Unification.RecordTree.pair_mono
#print axioms Unification.RecordTree.bounds
#print axioms Unification.RecordTree.kernel
#print axioms Unification.RecordTree.moment_step
#print axioms Unification.RecordTree.decay
#print axioms Unification.RecordTree.survives
#print axioms Unification.RecordTree.aligned_fixed
#print axioms Unification.RecordTree.separation
#print axioms Unification.RecordTree.order_limit
#print axioms Unification.RecordTree.overlap_bounds
#print axioms Unification.RecordTree.sandwich
#print axioms Unification.RecordTree.link_identity
#print axioms Unification.RecordTree.gains
#print axioms Unification.RecordTree.effective
#print axioms Unification.RecordTree.gap
#print axioms Unification.RecordTree.gap_closes
#print axioms Unification.RecordTree.gap_floor
#print axioms Unification.RecordTree.critical
#print axioms Unification.RecordTree.pair_overlap
#print axioms Unification.RecordTree.transmission
#print axioms Unification.RecordTree.overlap_step
#print axioms Unification.RecordTree.noise_floor
#print axioms Unification.RecordTree.noisy
#print axioms Unification.RecordTree.score_bounds
#print axioms Unification.RecordTree.finite_score
#print axioms Unification.RecordTree.growing_score
#print axioms Unification.RecordTree.pooled_eq
#print axioms Unification.RecordTree.pooled_threshold
#print axioms Unification.RecordTree.independent
#print axioms Unification.RecordTree.nested
#print axioms Unification.RecordTree.raw_gap_control
#print axioms Unification.RecordTree.slope
#print axioms Unification.RecordTree.common_slope
#print axioms Unification.RecordTree.response
#print axioms Unification.RecordTree.critical_split
#print axioms Unification.RecordTree.calibration
#print axioms Unification.RecordTree.calibrated_score
#print axioms Unification.RecordTree.critical_witness
#print axioms Unification.RecordTree.disconnected
#print axioms Unification.RecordTree.additive_reading
#print axioms Unification.RecordTree.positive_info
#print axioms Unification.RecordTree.individual_fades
#print axioms Unification.RecordTree.shared
#print axioms Unification.RecordTree.sign_blind
#print axioms Unification.RecordTree.incompatible
#print axioms Unification.RecordTree.first_overlap
#print axioms Unification.RecordTree.first_gap
#print axioms Unification.RecordTree.diagnose
#print axioms Unification.RecordTree.thermal_link
#print axioms Unification.RecordTree.forced_cross
#print axioms Unification.RecordTree.mirror_sqrt
#print axioms Unification.RecordTree.min_control
#print axioms Unification.RecordTree.forced_response
#print axioms Unification.RecordTree.risk_bounds
#print axioms Unification.RecordTree.score_cap
#print axioms Unification.RecordTree.filter_geometry
#print axioms Unification.RecordTree.filter_boost
#print axioms Unification.RecordTree.mean_scale
#print axioms Unification.RecordTree.unique_reference
#print axioms Unification.RecordTree.unweighted_control
