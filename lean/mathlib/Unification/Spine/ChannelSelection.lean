import Unification.Spine.PhaseRecord

/-!
# Selection of two observable intensity channels

An arbitrary set of modes carries a symmetric nonnegative pair response.
Ask for its square root to be a lower envelope of additive readings, and
for one nontrivial positive gain change to preserve comparisons. These
hypotheses select two reciprocal gain classes, with one weighted sum per
class. The elementary modes need not be finite in number. The passage
from intensities to coherent complex amplitudes is a separate input.
-/

noncomputable section
namespace Unification.ChannelSelection

open RecordTree

variable {I : Type*}

/-- Pair response to two unit inputs. A lone mode gives zero. -/
structure Kernel (I : Type*) where
  K : I → I → ℝ
  symm : ∀ i j, K i j = K j i
  nn : ∀ i j, 0 ≤ K i j
  single : ∀ i, K i i = 0

/-- A probe assigns a nonnegative additive cost to intensities. We only
    need the infimum law on two inputs and on two such experiments joined.
    The same family of probes is available in every experiment. -/
structure Probes (D : Kernel I) (P : Type*) where
  cost : P → I → ℝ
  positive : ∀ p i, 0 ≤ cost p i
  two : ∀ i j s t, 0 ≤ s → 0 ≤ t →
    IsGLB (Set.range fun p => s*cost p i + t*cost p j) (Real.sqrt (s*t*D.K i j))
  four : ∀ i j k l s t, 0 ≤ s → 0 ≤ t →
    IsGLB (Set.range fun p => (s*cost p i + t*cost p j) + (cost p k + cost p l))
      (Real.sqrt (s*t*D.K i j + D.K k l +
        s*(D.K i k + D.K i l) + t*(D.K j k + D.K j l)))

/-- The two-probe lower bounds add before taking the common infimum. -/
theorem pooling {D : Kernel I} {P : Type*} (h : Probes D P)
    (i j k l : I) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    4*s*t*(D.K i j*D.K k l) ≤ (s*(D.K i k+D.K i l)+t*(D.K j k+D.K j l))^2 := by
  let a := s*t*D.K i j
  let b := D.K k l
  let c := s*(D.K i k+D.K i l)+t*(D.K j k+D.K j l)
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hs ht) (D.nn i j)
  have hb : 0 ≤ b := D.nn k l
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hs (add_nonneg (D.nn i k) (D.nn i l)))
    (mul_nonneg ht (add_nonneg (D.nn j k) (D.nn j l)))
  have e : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (a+b+c) := by
    unfold c
    rw [← add_assoc]
    apply (h.four i j k l s t hs ht).2
    rintro _ ⟨p,rfl⟩
    have w := (h.two k l 1 1 zero_le_one zero_le_one).1 (Set.mem_range_self p)
    simp only [one_mul] at w
    exact add_le_add ((h.two i j s t hs ht).1 (Set.mem_range_self p)) w
  have u := pow_le_pow_left₀ (by positivity) e 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ a+b+c)] at u
  have v : 2*Real.sqrt a*Real.sqrt b ≤ c := by
    linarith only [u,Real.sq_sqrt ha, Real.sq_sqrt hb]
  have r := pow_le_pow_left₀ (by positivity) v 2
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] at r
  unfold a b c at r
  linarith only [r]

/-- Optimise the two intensities, including when a cross term is zero. -/
theorem balance {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 4*s*t*z ≤ (s*u+t*v)^2) :
    z ≤ u*v := by
  by_contra! e
  have hz := lt_of_le_of_lt (mul_nonneg hu hv) e
  rcases hu.eq_or_lt with a | a
  · subst u
    have f := h ((v^2+1)/(4*z)) 1 (by positivity) zero_le_one
    have g : 4*((v^2+1)/(4*z))*1*z = v^2+1 := by field_simp
    rw [g,mul_zero,zero_add,one_mul] at f
    linarith
  rcases hv.eq_or_lt with b | b
  · subst v
    have f := h 1 ((u^2+1)/(4*z)) zero_le_one (by positivity)
    have g : 4*1*((u^2+1)/(4*z))*z = u^2+1 := by field_simp
    rw [g,mul_zero,add_zero,one_mul] at f
    linarith
  linarith only [h v u hv hu,mul_lt_mul_of_pos_left e (mul_pos a b)]

def FourPoint (D : Kernel I) : Prop := ∀ i j k l,
  D.K i j * D.K k l ≤ (D.K i k+D.K i l)*(D.K j k+D.K j l)

theorem four_point {D : Kernel I} {P : Type*} (h : Probes D P) : FourPoint D :=
  fun i j k l => balance (add_nonneg (D.nn i k) (D.nn i l))
    (add_nonneg (D.nn j k) (D.nn j l)) (fun _ _ hs ht => pooling h i j k l hs ht)

/-- One gain change, given on modes without any prior grouping. The
    reference a is amplified and participates in a nonzero comparison. -/
structure Change (D : Kernel I) where
  g : I → ℝ
  pos : ∀ i, 0 < g i
  keep : ∀ i j, g i * g j * D.K i j = D.K i j
  a : I
  b : I
  amplified : 1 < g a
  signal : 0 < D.K a b

variable {D : Kernel I}

theorem reciprocal (G : Change D) {i j : I} (p : 0 < D.K i j) : G.g i * G.g j = 1 :=
  mul_right_cancel₀ p.ne' ((G.keep i j).trans (one_mul _).symm)

theorem distinct (G : Change D) : G.g G.a ≠ G.g G.b := by
  intro h
  have e := reciprocal G G.signal
  rw [← h] at e
  nlinarith [G.amplified]

/-- Nonzero contacts with a common third mode force identical gains. -/
theorem same (G : Change D) {i j k : I} (p : 0 < D.K i k) (q : 0 < D.K j k) :
    G.g i = G.g j :=
  mul_right_cancel₀ (G.pos k).ne' ((reciprocal G p).trans (reciprocal G q).symm)

def Active (D : Kernel I) (i : I) := ∃ j, 0 < D.K i j

def left (G : Change D) (i : I) := D.K i G.b
def right (G : Change D) (i : I) := D.K i G.a / D.K G.a G.b

theorem coverage (G : Change D) (h : FourPoint D) {i : I} (hi : Active D i) :
    0 < D.K i G.b ∨ 0 < D.K i G.a := by
  obtain ⟨j,p⟩ := hi
  by_contra! e
  have c := h i j G.a G.b
  rw [le_antisymm e.1 (D.nn _ _),le_antisymm e.2 (D.nn _ _),add_zero,zero_mul] at c
  exact (mul_pos p G.signal).not_ge c

theorem selected (G : Change D) (h : FourPoint D) {i : I} (hi : Active D i) :
    (0 < left G i ∧ right G i = 0 ∧ G.g i = G.g G.a) ∨
    (0 < right G i ∧ left G i = 0 ∧ G.g i = G.g G.b) := by
  have e : 0 < D.K G.b G.a := (D.symm _ _).symm ▸ G.signal
  have bad (p : 0 < D.K i G.b) (q : 0 < D.K i G.a) : False :=
    distinct G ((same G G.signal p).trans (same G q e))
  rcases coverage G h hi with p | q
  · exact Or.inl ⟨p,by unfold right; rw [le_antisymm (not_lt.mp (bad p)) (D.nn _ _),zero_div],
      same G p G.signal⟩
  · exact Or.inr ⟨div_pos q G.signal,le_antisymm (not_lt.mp (fun p => bad p q)) (D.nn _ _),
      same G q e⟩

theorem silent {i : I} (hi : ¬ Active D i) (j : I) : D.K i j = 0 :=
  le_antisymm (not_lt.mp (fun p => hi ⟨j,p⟩)) (D.nn _ _)

theorem parts (G : Change D) (h : FourPoint D) (i : I) :
    0 ≤ left G i ∧ 0 ≤ right G i ∧ left G i * right G i = 0 ∧
    G.g i * left G i = G.g G.a * left G i ∧
    G.g i * right G i = G.g G.b * right G i := by
  refine ⟨D.nn _ _,div_nonneg (D.nn _ _) G.signal.le,?_⟩
  by_cases hi : Active D i
  · rcases selected G h hi with ⟨_,r,e⟩ | ⟨_,r,e⟩ <;> simp [r,e]
  · simp [left,right,silent hi]

theorem opposite (G : Change D) (h : FourPoint D) {i j : I}
    (a : right G i = 0) (b : left G j = 0) : D.K i j = left G i * right G j := by
  have z : D.K i G.a = 0 := (div_eq_zero_iff.mp a).resolve_right G.signal.ne'
  change D.K j G.b = 0 at b
  have upper := h i j G.a G.b
  rw [z,b,zero_add,add_zero] at upper
  have lower := h i G.b j G.a
  rw [z,D.symm G.b j,b,D.symm G.b G.a,zero_add,add_zero] at lower
  unfold left right
  rw [← mul_div_assoc,eq_div_iff G.signal.ne']
  exact le_antisymm upper lower

theorem parallel (G : Change D) {i j : I}
    (e : G.g i = G.g j) (p : G.g i ≠ 1) : D.K i j = 0 := by
  refine le_antisymm (not_lt.mp fun h => ?_) (D.nn _ _)
  have f := reciprocal G h
  rw [← e] at f
  exact p (by nlinarith [G.pos i])

/-- Every pair value factors through two disjoint weights. No basis,
    mode count or finite-rank hypothesis occurs in the inputs. -/
theorem factor (G : Change D) (h : FourPoint D) (i j : I) :
    D.K i j = left G i * right G j + right G i * left G j := by
  by_cases hi : Active D i
  · by_cases hj : Active D j
    · rcases selected G h hi with ⟨_,a,e⟩ | ⟨_,a,e⟩ <;>
        rcases selected G h hj with ⟨_,b,f⟩ | ⟨_,b,f⟩
      · rw [parallel G (e.trans f.symm) (by rw [e]; exact G.amplified.ne'),a,b]
        ring
      · rw [opposite G h a b,a]
        ring
      · rw [D.symm i j,opposite G h b a,a]
        ring
      · have ne : G.g i ≠ 1 := by
          intro u
          have t := reciprocal G G.signal
          rw [← e,u,mul_one] at t
          exact G.amplified.ne' t
        rw [parallel G (e.trans f.symm) ne,a,b]
        ring
    · rw [D.symm i j]
      simp [left,right,silent hj]
  · simp [left,right,silent hi]

/-- Neither a single product kernel nor a single linear row can suffice.
    The two reference modes already form a nonsingular minor. -/
theorem not_one (G : Change D) :
    ¬ ∃ u v : I → ℝ, ∀ i j, D.K i j = u i * v j := by
  rintro ⟨u,v,k⟩
  have p := G.signal
  have q : 0 < D.K G.b G.a := by rw [D.symm]; exact G.signal
  have z := D.single G.a
  rw [k] at p q z
  have e := mul_pos p q
  rw [show u G.a * v G.b * (u G.b * v G.a) =
    u G.a * v G.a * (u G.b * v G.b) by ring,z,zero_mul] at e
  exact lt_irrefl _ e

def total (s : Finset I) (w x : I → ℝ) := ∑ i ∈ s, w i * x i

def power (D : Kernel I) (s : Finset I) (x : I → ℝ) :=
  (∑ i ∈ s, ∑ j ∈ s, D.K i j * x i * x j) / 2

theorem compressed (G : Change D) (h : FourPoint D) (s : Finset I) (x : I → ℝ) :
    power D s x = total s (left G) x * total s (right G) x := by
  unfold power
  have e : (∑ i ∈ s, ∑ j ∈ s, D.K i j * x i * x j) =
      total s (left G) x * total s (right G) x +
        total s (right G) x * total s (left G) x := by
    unfold total
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [factor G h]
    ring
  rw [e]
  ring

/-- Exact equality passes to any convergent exhaustion, with no
    interchange of two infinite sums. -/
theorem limit_power (G : Change D) (h : FourPoint D) {x : I → ℝ}
    {a b : ℝ} (ha : Filter.Tendsto (fun s => total s (left G) x) Filter.atTop (nhds a))
    (hb : Filter.Tendsto (fun s => total s (right G) x) Filter.atTop (nhds b)) :
    Filter.Tendsto (fun s => power D s x) Filter.atTop (nhds (a*b)) := by
  simp_rw [compressed G h]
  exact ha.mul hb

/-! ### Converse and controls -/

abbrev Ratio := {r : ℝ // 0 < r}

def reading (r : Ratio) (u v : ℝ) := (r.val*u+v/r.val)/2

/-- The optimal cost can be approached even when one input is dark.
    In the latter case there need not be an optimal finite ratio. -/
theorem least_reading {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsGLB (Set.range fun r : Ratio => reading r u v) (Real.sqrt (u*v)) := by
  constructor
  · rintro _ ⟨r,rfl⟩
    have hr := r.property
    have h : 0 ≤ reading r u v := by unfold reading; positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) h).mp
    rw [Real.sq_sqrt (mul_nonneg hu hv)]
    have prod : r.val*u*(v/r.val) = u*v := by field_simp
    unfold reading
    linarith only [sq_nonneg (r.val*u-v/r.val),prod]
  · intro w hw
    by_contra! bad
    have pw := (Real.sqrt_nonneg _).trans_lt bad
    have strict : u*v < w^2 :=
      (Real.sq_sqrt (mul_nonneg hu hv)).symm.trans_lt
        ((sq_lt_sq₀ (Real.sqrt_nonneg _) pw.le).mpr bad)
    rcases hu.eq_or_lt with z | pos
    · subst u
      have hr : 0 < (v+1)/w := by positivity
      have c : w ≤ ((v+1)/w*0+v/((v+1)/w))/2 :=
        hw (Set.mem_range_self (⟨_,hr⟩ : Ratio))
      have e : v/((v+1)/w) < w := by
        rw [div_lt_iff₀ hr]
        field_simp
        linarith
      linarith
    · have hr : 0 < w/u := div_pos pw pos
      have c : w ≤ (w/u*u+v/(w/u))/2 := hw (Set.mem_range_self (⟨_,hr⟩ : Ratio))
      rw [div_mul_cancel₀ _ pos.ne'] at c
      have e : v/(w/u) < w := by
        rw [div_lt_iff₀ hr,← mul_div_assoc,lt_div_iff₀ pos]
        linarith
      linarith

/-- Two nonnegative factors are sufficient for the common-probe law.
    In particular the hypothesis used for selection is realisable. -/
def realise (D : Kernel I) (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (fac : ∀ i j, D.K i j = u i*v j + v i*u j) : Probes D Ratio := by
  have zero (i : I) : u i*v i = 0 := by linarith only [fac i i,D.single i]
  have prod (i j : I) (s t : ℝ) :
      (s*u i+t*u j)*(s*v i+t*v j) = s*t*D.K i j := by
    rw [fac]
    linarith only [congrArg (fun z => s^2*z) (zero i),congrArg (fun z => t^2*z) (zero j)]
  have cost (i j : I) (s t : ℝ) (r : Ratio) :
      s*reading r (u i) (v i)+t*reading r (u j) (v j) =
        reading r (s*u i+t*u j) (s*v i+t*v j) := by unfold reading; ring
  refine ⟨fun r i => reading r (u i) (v i),?_,?_,?_⟩
  · exact fun r i => div_nonneg (add_nonneg (mul_nonneg r.property.le (hu i))
      (div_nonneg (hv i) r.property.le)) (by norm_num)
  · intro i j s t hs ht
    simp_rw [cost,← prod]
    exact least_reading (add_nonneg (mul_nonneg hs (hu i)) (mul_nonneg ht (hu j)))
      (add_nonneg (mul_nonneg hs (hv i)) (mul_nonneg ht (hv j)))
  · intro i j k l s t hs ht
    have add (r : Ratio) :
        (s*reading r (u i) (v i)+t*reading r (u j) (v j))+
          (reading r (u k) (v k)+reading r (u l) (v l)) =
          reading r (s*u i+t*u j+u k+u l) (s*v i+t*v j+v k+v l) := by
      unfold reading
      ring
    have p : (s*u i+t*u j+u k+u l)*(s*v i+t*v j+v k+v l) =
        s*t*D.K i j+D.K k l+s*(D.K i k+D.K i l)+t*(D.K j k+D.K j l) := by
      rw [← prod i j,fac k l,fac i k,fac i l,fac j k,fac j l]
      linarith only [zero k,zero l]
    simp_rw [add,← p]
    exact least_reading
      (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hs (hu i))
        (mul_nonneg ht (hu j))) (hu k)) (hu l))
      (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hs (hv i))
        (mul_nonneg ht (hv j))) (hv k)) (hv l))

/-- Under one nontrivial symmetry the four-point inequalities are an
    exact test for a common additive family on these experiments. -/
theorem criterion (G : Change D) : FourPoint D ↔ Nonempty (Probes D Ratio) := by
  constructor
  · intro h
    exact ⟨realise D (left G) (right G) (fun i => (parts G h i).1)
      (fun i => (parts G h i).2.1) (factor G h)⟩
  · rintro ⟨p⟩
    exact four_point p

/-! ### The induced binary update -/

/-- The gain itself determines the reliability of the corresponding
    symmetric binary comparison. This is a parametrisation of its odds. -/
def link (G : Change D) : Link where
  q := (G.g G.a-G.g G.b)/(G.g G.a+G.g G.b)
  pos := by
    have a := G.amplified
    have b := G.pos G.b
    have lt : G.g G.b < G.g G.a := by nlinarith [reciprocal G G.signal]
    exact div_pos (sub_pos.mpr lt) (add_pos (G.pos _) b)
  lt := (div_lt_iff₀ (add_pos (G.pos _) (G.pos _))).mpr (by linarith [G.pos G.b])

theorem gain_scale (G : Change D) :
    scale (link G) 0 = (G.g G.a+G.g G.b)/2 := by
  have a := G.pos G.a
  have b := G.pos G.b
  have h : ((G.g G.a+G.g G.b)/2)^2*(1-(link G).q^2) = 1 := by
    dsimp only [link]
    have e := reciprocal G G.signal
    have ne := add_pos a b
    rw [div_pow (G.g G.a-G.g G.b),mul_sub,mul_one,
      show ((G.g G.a+G.g G.b)/2)^2*((G.g G.a-G.g G.b)^2/(G.g G.a+G.g G.b)^2) =
        (G.g G.a-G.g G.b)^2/4 by field_simp; ring]
    linarith only [e]
  have hu := (link G).lt
  have hl := (link G).pos
  have p : 0 < 1-(link G).q^2 := by nlinarith
  have e := mul_right_cancel₀ p.ne' ((PhaseRecord.scaled (link G)).trans h.symm)
  exact (sq_eq_sq₀ (mean_scale (link G) 0).1.le (by positivity)).mp e

theorem gain_recovery (G : Change D) :
    scale (link G) 0 * (1+(link G).q) = G.g G.a ∧
    scale (link G) 0 * (1-(link G).q) = G.g G.b ∧
    localGapSq (link G) = ((G.g G.a-G.g G.b)/2)^2 := by
  have e : scale (link G) 0 * (link G).q = (G.g G.a-G.g G.b)/2 := by
    rw [gain_scale]
    dsimp only [link]
    have p := add_pos (G.pos G.a) (G.pos G.b)
    field_simp
  have m : (scale (link G) 0 * (link G).q)^2 = localGapSq (link G) :=
    (filter_boost (link G) 0 0).2.2.2
  exact ⟨by linarith only [gain_scale G,e],by linarith only [gain_scale G,e],
    by rw [← m,e]⟩

def diagonal (G : Change D) (s : Finset I) (x : I → ℝ) : PhaseRecord.Record :=
  let a := total s (left G) x
  let b := total s (right G) x
  ⟨a+b,a-b,0,0⟩

theorem determinant (G : Change D) (h : FourPoint D) (s : Finset I) (x : I → ℝ) :
    PhaseRecord.det (diagonal G s x) = 4*power D s x := by
  rw [compressed G h]
  simp only [diagonal,PhaseRecord.det]
  ring

/-- Applying the physical gain change before compression agrees with
    the calibrated binary lift after compression. -/
theorem intertwines (G : Change D) (h : FourPoint D) (s : Finset I) (x : I → ℝ) :
    diagonal G s (fun i => G.g i*x i) = PhaseRecord.lift (link G) (diagonal G s x) := by
  have per (w : I → ℝ) (c : ℝ) (e : ∀ i, G.g i*w i=c*w i) :
      total s w (fun i => G.g i*x i) = c*total s w x := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by linarith only [congrArg (fun z => z*x i) (e i)]
  obtain ⟨a,b,_⟩ := gain_recovery G
  have p := per (left G) (G.g G.a) (fun i => (parts G h i).2.2.2.1)
  have q := per (right G) (G.g G.b) (fun i => (parts G h i).2.2.2.2)
  simp only [diagonal,PhaseRecord.lift,p,q,PhaseRecord.Record.mk.injEq,and_true]
  rw [← a,← b]
  constructor <;> ring

/-! ### Resource cost and a failure of compression -/

/-- Every individual probe has a cost trade-off, even before a
    nontrivial gain symmetry is imposed. -/
theorem probe_bound {P : Type*} (h : Probes D P) (i j : I) (p : P) :
    D.K i j / 4 ≤ h.cost p i*h.cost p j := by
  apply balance (h.positive p i) (h.positive p j)
  intro s t hs ht
  have u : Real.sqrt (s*t*D.K i j) ≤ s*h.cost p i + t*h.cost p j :=
    (h.two i j s t hs ht).1 (Set.mem_range_self p)
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hs ht) (D.nn _ _))] at e
  linarith only [e]

/-- To approach zero cost on one member of an active pair, the cost
    assigned to its partner must exceed any fixed ceiling. -/
theorem probe_range {P : Type*} (h : Probes D P) {i j : I} (e : 0 < D.K i j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p, h.cost p i < ε ∧ D.K i j / (4*ε) < h.cost p j := by
  have ex : ∃ p, h.cost p i < ε := by
    by_contra! b
    have bad : ε ≤ Real.sqrt (1*0*D.K i j) := by
      apply (h.two i j 1 0 zero_le_one le_rfl).2
      rintro _ ⟨p,rfl⟩
      simpa using b p
    simp at bad
    exact he.not_ge bad
  obtain ⟨p,a⟩ := ex
  have u := probe_bound h i j p
  have b : 0 < h.cost p j := by
    by_contra! le
    have z := le_antisymm le (h.positive p j)
    rw [z,mul_zero] at u
    linarith
  refine ⟨p,a,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith only [u,mul_lt_mul_of_pos_right a b]

theorem no_finite_probes {P : Type*} [Finite P] (h : Probes D P)
    {i j : I} (e : 0 < D.K i j) : False := by
  obtain ⟨M,hm⟩ := (Set.finite_range fun p => h.cost p j).bddAbove
  let ε := D.K i j / (4*(|M|+1))
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨p,_,a⟩ := probe_range h e pe
  have u : h.cost p j ≤ M := hm (Set.mem_range_self p)
  have eq : D.K i j / (4*ε) = |M|+1 := by unfold ε; field_simp
  linarith [le_abs_self M]

/-- A single anchor pair predicts every response. This test uses no
    division. It is useful for rejecting an exact two-sum model. -/
theorem prediction (G : Change D) (h : FourPoint D) (i j : I) :
    D.K i j * D.K G.a G.b =
      D.K i G.b * D.K j G.a + D.K i G.a * D.K j G.b := by
  have e := factor G h i j
  unfold left right at e
  have u := G.signal
  field_simp at e
  linarith only [e]

/-- In the bipartite four-mode example the exceptional cross response
    is 2 while the other three are 1. Positive gains still preserve all
    comparisons. -/
def exampleKernel : Kernel (Fin 4) where
  K i j := if (i.val < 2 ↔ j.val < 2) then 0 else
    if i.val+j.val = 4 then 2 else 1
  symm i j := by fin_cases i <;> fin_cases j <;> norm_num
  nn i j := by split <;> [norm_num; split <;> norm_num]
  single i := by simp

def exampleChange : Change exampleKernel where
  g i := if i.val < 2 then 2 else 1/2
  pos i := by split <;> norm_num
  keep i j := by
    unfold exampleKernel
    by_cases a : i.val < 2 <;> by_cases b : j.val < 2 <;> simp [a,b]
  a := 0
  b := 2
  amplified := by norm_num
  signal := by norm_num [exampleKernel]

theorem gain_only_fails :
    ¬ FourPoint exampleKernel ∧
    ¬ ∃ u v : Fin 4 → ℝ, ∀ i j, exampleKernel.K i j = u i*v j + v i*u j := by
  have fail : ¬ FourPoint exampleKernel := by
    intro h
    have c := h 0 2 1 3
    norm_num [exampleKernel] at c
  refine ⟨fail,?_⟩
  rintro ⟨u,v,k⟩
  have z (i : Fin 4) : u i*v i = 0 := by linarith only [k i i,exampleKernel.single i]
  have det (a b c d : Fin 4) :
      exampleKernel.K a c * exampleKernel.K b d - exampleKernel.K a d * exampleKernel.K b c =
        -(u a*v b-v a*u b)*(u c*v d-v c*u d) := by
    rw [k,k,k,k]
    ring
  have e : (u 0*v 1-v 0*u 1)^2 = 0 := by
    have a := k 0 1
    norm_num [exampleKernel] at a
    linarith only [congrArg (fun t => t^2) a,congrArg (fun t => t*u 1*v 1) (z 0)]
  have m := det 0 1 2 3
  rw [sq_eq_zero_iff.mp e] at m
  norm_num [exampleKernel] at m

/-- On the diagonal the interval is already determined by a single
    probe family and its gain symmetry. Calibrate a general quadratic
    on unit-intensity diagonal samples. If two complex channels with
    lossless quarter turns and balanced mixing are available, no further
    invariance under likelihood updating is needed to fix the form. -/
theorem coherent_extension {P : Type*} (G : Change D) (p : Probes D P)
    (F : PhaseRecord.Form)
    (quarter : ∀ v, PhaseRecord.eval F (PhaseRecord.quarter v) = PhaseRecord.eval F v)
    (mix : ∀ v, PhaseRecord.eval F (PhaseRecord.mix v) = PhaseRecord.eval F v)
    (agree : ∀ s : Finset I,
      PhaseRecord.eval F (diagonal G s (fun _ => 1)) = 4 * power D s (fun _ => 1))
    (v : PhaseRecord.Record) : PhaseRecord.eval F v = PhaseRecord.det v := by
  classical
  have ne : G.a ≠ G.b := fun e => distinct G (congrArg G.g e)
  have h := four_point p
  have za : right G G.a = 0 := by simp [right,D.single]
  have zb : left G G.b = 0 := D.single _
  have ob : right G G.b = 1 := by
    unfold right
    rw [D.symm G.b G.a, div_self G.signal.ne']
  have one := agree {G.b}
  rw [PhaseRecord.isotropic F quarter mix,compressed G h] at one
  simp [diagonal,total,zb,ob] at one
  have neg : F.b = -F.a := by linarith only [one]
  have form (w : PhaseRecord.Record) : PhaseRecord.eval F w = F.a*PhaseRecord.det w := by
    rw [PhaseRecord.isotropic F quarter mix,neg]
    unfold PhaseRecord.det
    ring
  have two := agree {G.a,G.b}
  rw [form,determinant G h,compressed G h] at two
  simp [total,ne,za,zb,ob] at two
  have u : 0 < left G G.a := G.signal
  have a : F.a = 1 := mul_right_cancel₀ u.ne' (by linarith only [two] :
    F.a * left G G.a = 1 * left G G.a)
  rw [form,a,one_mul]

/-! ### What a finite set of probes can approximate -/

/-- The adjacent intervals k(k-1) to k(k+1) touch. -/
theorem cover (N : ℕ) (hN : 0 < N) {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (bound : b ≤ ((N:ℝ)^2+N)*a) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ |(k:ℝ)^2*a-b| ≤ k*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_succ] at bound
    by_cases e : b ≤ ((n:ℝ)^2+n)*a ∧ 0 < n
    · obtain ⟨k,l,u,p⟩ := ih e.2 e.1
      exact ⟨k,l,by omega,p⟩
    · have l : ((n:ℝ)^2+n)*a ≤ b := by
        by_cases hz : n = 0
        · simpa [hz] using hb
        exact le_of_not_ge (fun t => e ⟨t,by omega⟩)
      refine ⟨n+1,by omega,le_rfl,?_⟩
      rw [Nat.cast_succ,abs_le]
      constructor <;> linarith only [bound,l]

/-- A finite probe setting has ratio k²/m. Interchanging the two
    inputs supplies its reciprocal. A shared ratio one can be merged. -/
def grid (m : ℝ) (k : ℕ) (x y : ℝ) :=
  (((k:ℝ)^2/m)*x+(m/(k:ℝ)^2)*y)/2

theorem grid_error {m : ℝ} {k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (grid m k x y - Real.sqrt (x*y)) * (2*(k:ℝ)^2*m) =
      ((k:ℝ)^2*Real.sqrt x - m*Real.sqrt y)^2 := by
  have u : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold grid
  rw [Real.sqrt_mul hx,sub_sq, mul_pow ((k:ℝ)^2),mul_pow m,
    Real.sq_sqrt hx,Real.sq_sqrt hy]
  field_simp
  ring

/-- No grid setting underestimates the target. Its two coefficients
    are nonnegative and at most m/2. -/
theorem grid_cost {m : ℝ} {k : ℕ} (hk : 1 ≤ k) (le : (k:ℝ)^2 ≤ m) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ grid m k x y ∧ grid m k x y ≤ m/2*(x+y) := by
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have u : 0 < (k:ℝ) := by linarith
  have hm : 0 < m := (sq_pos_of_pos u).trans_le le
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 2*(k:ℝ)^2*m)
    rw [grid_error hm (by omega) hx hy]
    exact sq_nonneg _
  · have p : (k:ℝ)^2/m ≤ m :=
      (div_le_one_of_le₀ le hm.le).trans (by nlinarith)
    have q : m/(k:ℝ)^2 ≤ m :=
      div_le_self hm.le (by nlinarith)
    unfold grid
    linarith only [mul_le_mul_of_nonneg_right p hx,mul_le_mul_of_nonneg_right q hy]

/-- For x at least y one finite setting is within x/(2m) of the
    infimum. Swap inputs in the opposite case. Includes y=0. -/
theorem grid_upper (N : ℕ) (hN : 0 < N) {m : ℝ} (hm : 0 < m)
    (boundM : m ≤ (N:ℝ)^2+N) {x y : ℝ} (hy : 0 ≤ y) (le : y ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ grid m k x y ≤ Real.sqrt (x*y)+x/(2*m) := by
  have hx := hy.trans le
  have bound : m*Real.sqrt y ≤ ((N:ℝ)^2+N)*Real.sqrt x :=
    mul_le_mul boundM (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg y) (hm.le.trans boundM)
  obtain ⟨k,hk,hkn,e⟩ := cover N hN (Real.sqrt_nonneg x) (by positivity) bound
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have u := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow (k:ℝ),Real.sq_sqrt hx,← grid_error hm (by omega) hx hy] at u
  refine ⟨k,hk,hkn,?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^2)
  linarith only [u]

/-- Sharpness for any additive majorant, including ones outside the grid.
    If the price of y is capped at N²/2, even the input (1,0) incurs
    error at least 1/(2N²). -/
theorem price_floor (N : ℕ) (hN : 0 < N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cap : b ≤ (N:ℝ)^2/2)
    (maj : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x*y) ≤ a*x+b*y) :
    1/(2*(N:ℝ)^2) ≤ a := by
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  have bound : (1:ℝ)/4 ≤ a*b := by
    apply balance ha hb
    intro s t hs ht
    have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) (maj s t hs ht) 2
    rw [Real.sq_sqrt (mul_nonneg hs ht)] at e
    linarith only [e]
  rw [div_le_iff₀ (by positivity)]
  linarith only [bound,mul_le_mul_of_nonneg_left cap ha]

/-- A setting beating the grid error at the meeting point between k
    and k+1 must lie in a particular open interval. Endpoints matter. -/
theorem window {m k a b : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (maj : 1/4 ≤ a*b)
    (better : a+b*(k*(k+1)/m)^2 < k*(k+1)/m+1/(2*m)) :
    k^2 < 2*a*m ∧ 2*a*m < (k+1)^2 := by
  have pa : 0 < a := lt_of_le_of_ne ha fun e => by rw [← e,zero_mul] at maj; norm_num at maj
  have f := mul_lt_mul_of_pos_left better (show 0 < 4*a*m^2 by positivity)
  have leftEq : 4*a*m^2*(a+b*(k*(k+1)/m)^2) =
      4*a^2*m^2+4*a*b*(k*(k+1))^2 := by field_simp
  have rightEq : 4*a*m^2*(k*(k+1)/m+1/(2*m)) =
      4*a*m*(k*(k+1))+2*a*m := by field_simp; ring
  rw [leftEq,rightEq] at f
  have prod : (2*a*m-k^2)*(2*a*m-(k+1)^2) < 0 := by
    linarith only [f,mul_le_mul_of_nonneg_right maj (sq_nonneg (k*(k+1)))]
  rcases (mul_neg_iff.mp prod) with r | r <;> constructor <;> linarith

/-- The first 2N test points require separate settings for strict
    improvement. At m=N(N+1), the centre needs one more. Coefficients can be arbitrary nonnegative reals. No price cap is used. -/
theorem minimax {P : Type*} [Fintype P] (N : ℕ) (hN : 0 < N)
    {m : ℝ} (lo : (N:ℝ)^2 ≤ m) (a b : P → ℝ) (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p)
    (maj : ∀ p x y, 0 ≤ x → 0 ≤ y → Real.sqrt (x*y) ≤ a p*x+b p*y)
    (better : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ∃ p, a p*x+b p*y < Real.sqrt (x*y)+1/(2*m)) :
    2*N ≤ Fintype.card P ∧ (m = (N:ℝ)*(N+1) → 2*N < Fintype.card P) := by
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm : 0 < m := (sq_pos_of_pos n).trans_le lo
  have prod (p : P) : 1/4 ≤ a p*b p := by
    apply balance (ha p) (hb p)
    intro s t hs ht
    have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) (maj p s t hs ht) 2
    rw [Real.sq_sqrt (mul_nonneg hs ht)] at e
    linarith only [e]
  let c : Bool → P → ℝ := fun d => if d then b else a
  have top (k : Fin N) : ((k.val:ℝ)+1)^2 ≤ m := by
    have h : (k.val:ℝ)+1 ≤ N := by exact_mod_cast k.isLt
    exact (pow_le_pow_left₀ (by positivity) h 2).trans lo
  have test (i : Bool × Fin N) : ∃ p,
      (i.2.val:ℝ)^2 < 2*c i.1 p*m ∧ 2*c i.1 p*m < ((i.2.val:ℝ)+1)^2 := by
    obtain ⟨d,k⟩ := i
    let t := (k.val:ℝ)*(k.val+1)/m
    have l : 0 ≤ t := by unfold t; positivity
    have u : t ≤ 1 := (div_le_one hm).mpr (by nlinarith [top k,(Nat.cast_nonneg (α := ℝ) k.val)])
    have v : t^2 ≤ 1 := by nlinarith
    cases d
    · obtain ⟨p,f⟩ := better 1 (t^2) zero_le_one le_rfl (sq_nonneg _) v
      rw [mul_one,one_mul,Real.sqrt_sq l] at f
      exact ⟨p,window hm (Nat.cast_nonneg _) (ha p) (prod p) f⟩
    · obtain ⟨p,f⟩ := better (t^2) 1 (sq_nonneg _) v zero_le_one le_rfl
      rw [mul_one,mul_one,Real.sqrt_sq l,add_comm (a p*t^2)] at f
      exact ⟨p,window hm (Nat.cast_nonneg _) (hb p) (by rw [mul_comm]; exact prod p) f⟩
  choose f hf using test
  have bound (i : Bool × Fin N) : 2*c i.1 (f i) < 1 :=
    lt_of_mul_lt_mul_right (by rw [one_mul]; exact (hf i).2.trans_le (top i.2)) hm.le
  have inj : Function.Injective f := by
    intro i j e
    have bi := bound i
    have bj := bound j
    rw [← e] at bj
    have orient : i.1 = j.1 := by
      by_contra diff
      have p := prod (f i)
      have a0 := ha (f i)
      have b0 := hb (f i)
      cases h : i.1 <;> cases g : j.1 <;> simp [h,g,c] at diff bi bj <;> nlinarith
    have u := hf i
    have v := hf j
    rw [← e,← orient] at v
    refine Prod.ext orient (Fin.ext ?_)
    rcases lt_trichotomy i.2.val j.2.val with lt | eq | gt
    · have t : (i.2.val:ℝ)+1 ≤ j.2.val := by exact_mod_cast lt
      exact False.elim ((not_lt_of_ge (pow_le_pow_left₀ (by positivity) t 2)) (v.1.trans u.2))
    · exact eq
    · have t : (j.2.val:ℝ)+1 ≤ i.2.val := by exact_mod_cast gt
      exact False.elim ((not_lt_of_ge (pow_le_pow_left₀ (by positivity) t 2)) (u.1.trans v.2))
  refine ⟨by simpa using Fintype.card_le_of_injective f inj,?_⟩
  intro endpt
  obtain ⟨p,cp⟩ := better 1 1 zero_le_one le_rfl zero_le_one le_rfl
  simp only [mul_one,Real.sqrt_one] at cp
  have need (u v : ℝ) (hu : 0 ≤ u) (price : 1/4 ≤ u*v)
      (lt : u+v < 1+1/(2*m)) : (N:ℝ)^2 < 2*u*m := by
    apply (window hm n.le hu price ?_).1
    rw [← endpt,div_self hm.ne',one_pow,mul_one]
    exact lt
  have ca := need _ _ (ha p) (prod p) cp
  have cb := need _ _ (hb p) (by rw [mul_comm]; exact prod p) (by rw [add_comm]; exact cp)
  have missing : ¬ Function.Surjective f := by
    intro sur
    obtain ⟨i,rfl⟩ := sur p
    have l : ((i.2.val:ℝ)+1)^2 ≤ (N:ℝ)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast i.2.isLt
    have t := (hf i).2.trans_le l
    cases e : i.1 <;> simp only [c,e,ite_true,ite_false,Bool.false_eq_true] at t <;> linarith
  simpa using Fintype.card_lt_of_injective_not_surjective f inj missing

/-- Use N forward ratios and N-1 reversed ones. The equal ratio only
    needs a single setting. -/
abbrev Setting (N : ℕ) := Fin N ⊕ Fin (N-1)

def setting {N : ℕ} (p : Setting N) (x y : ℝ) :=
  match p with
  | Sum.inl k => grid ((N:ℝ)^2) (k.val+1) x y
  | Sum.inr k => grid ((N:ℝ)^2) (k.val+1) y x

theorem settings (N : ℕ) (hN : 0 < N) : Fintype.card (Setting N) = 2*N-1 := by
  simp [Setting]
  omega

theorem safe {N : ℕ} (p : Setting N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ setting p x y ∧ setting p x y ≤ (N:ℝ)^2/2*(x+y) := by
  cases p with
  | inl k =>
    exact grid_cost (by omega : 1 ≤ k.val+1)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast k.isLt : ((k.val+1:ℕ):ℝ) ≤ N) 2) hx hy
  | inr k =>
    have hk : k.val+1 ≤ N := by omega
    rw [mul_comm x y,add_comm x y]
    exact grid_cost (by omega : 1 ≤ k.val+1)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk : ((k.val+1:ℕ):ℝ) ≤ N) 2) hy hx

theorem attainable (N : ℕ) (hN : 0 < N) {x y : ℝ}
    (hx : 0 ≤ x) (ux : x ≤ 1) (hy : 0 ≤ y) (uy : y ≤ 1) :
    ∃ p : Setting N, setting p x y ≤ Real.sqrt (x*y) + 1/(2*(N:ℝ)^2) := by
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  rcases le_total y x with e | e
  · obtain ⟨k,hk,b,u⟩ := grid_upper N hN (sq_pos_of_pos n) (by linarith) hy e
    refine ⟨Sum.inl ⟨k-1,by omega⟩,?_⟩
    simp only [setting,Nat.sub_add_cancel hk]
    exact u.trans (add_le_add_right (div_le_div_of_nonneg_right ux (by positivity)) _)
  · obtain ⟨k,hk,b,u⟩ := grid_upper N hN (sq_pos_of_pos n) (by linarith) hx e
    have w : grid ((N:ℝ)^2) k y x ≤ Real.sqrt (x*y)+1/(2*(N:ℝ)^2) := by
      rw [mul_comm x y]
      exact u.trans (add_le_add_right (div_le_div_of_nonneg_right uy (by positivity)) _)
    by_cases a : k = N
    · subst k
      refine ⟨Sum.inl ⟨N-1,by omega⟩,?_⟩
      simp only [setting,Nat.sub_add_cancel hN]
      rw [show grid ((N:ℝ)^2) N x y = grid ((N:ℝ)^2) N y x by unfold grid; ring]
      exact w
    · refine ⟨Sum.inr ⟨k-1,by omega⟩,?_⟩
      simpa only [setting,Nat.sub_add_cancel hk] using w

/-- For 2N settings use both orientations at scale N(N+1). -/
def evenSetting {N : ℕ} (p : Bool × Fin N) (x y : ℝ) :=
  let m := (N:ℝ)*(N+1)
  if p.1 then grid m (p.2.val+1) y x else grid m (p.2.val+1) x y

theorem even_safe {N : ℕ} (p : Bool × Fin N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ evenSetting p x y ∧ evenSetting p x y ≤ (N:ℝ)*(N+1)/2*(x+y) := by
  have le : ((p.2.val+1:ℕ):ℝ)^2 ≤ (N:ℝ)*(N+1) := by
    have u : ((p.2.val+1:ℕ):ℝ) ≤ N := by exact_mod_cast p.2.isLt
    exact (pow_le_pow_left₀ (by positivity) u 2).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  unfold evenSetting
  dsimp only
  split
  · rw [mul_comm x y,add_comm x y]
    exact grid_cost (by omega) le hy hx
  · exact grid_cost (by omega) le hx hy

theorem even_attainable (N : ℕ) (hN : 0 < N) {x y : ℝ}
    (hx : 0 ≤ x) (ux : x ≤ 1) (hy : 0 ≤ y) (uy : y ≤ 1) :
    ∃ p : Bool × Fin N,
      evenSetting p x y ≤ Real.sqrt (x*y) + 1/(2*((N:ℝ)*(N+1))) := by
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm : 0 < (N:ℝ)*(N+1) := by positivity
  rcases le_total y x with e | e
  · obtain ⟨k,hk,b,u⟩ := grid_upper N hN hm (by nlinarith) hy e
    refine ⟨(false,⟨k-1,by omega⟩),?_⟩
    simp only [evenSetting,Bool.false_eq_true,ite_false,Nat.sub_add_cancel hk]
    exact u.trans (add_le_add_right (div_le_div_of_nonneg_right ux (by positivity)) _)
  · obtain ⟨k,hk,b,u⟩ := grid_upper N hN hm (by nlinarith) hx e
    refine ⟨(true,⟨k-1,by omega⟩),?_⟩
    simp only [evenSetting,ite_true,Nat.sub_add_cancel hk]
    rw [mul_comm x y]
    exact u.trans (add_le_add_right (div_le_div_of_nonneg_right uy (by positivity)) _)

end Unification.ChannelSelection

#print axioms Unification.ChannelSelection.pooling
#print axioms Unification.ChannelSelection.balance
#print axioms Unification.ChannelSelection.four_point
#print axioms Unification.ChannelSelection.reciprocal
#print axioms Unification.ChannelSelection.distinct
#print axioms Unification.ChannelSelection.same
#print axioms Unification.ChannelSelection.coverage
#print axioms Unification.ChannelSelection.selected
#print axioms Unification.ChannelSelection.silent
#print axioms Unification.ChannelSelection.parts
#print axioms Unification.ChannelSelection.opposite
#print axioms Unification.ChannelSelection.parallel
#print axioms Unification.ChannelSelection.factor
#print axioms Unification.ChannelSelection.not_one
#print axioms Unification.ChannelSelection.compressed
#print axioms Unification.ChannelSelection.limit_power
#print axioms Unification.ChannelSelection.least_reading
#print axioms Unification.ChannelSelection.criterion
#print axioms Unification.ChannelSelection.gain_scale
#print axioms Unification.ChannelSelection.gain_recovery
#print axioms Unification.ChannelSelection.determinant
#print axioms Unification.ChannelSelection.intertwines
#print axioms Unification.ChannelSelection.probe_bound
#print axioms Unification.ChannelSelection.probe_range
#print axioms Unification.ChannelSelection.no_finite_probes
#print axioms Unification.ChannelSelection.prediction
#print axioms Unification.ChannelSelection.gain_only_fails
#print axioms Unification.ChannelSelection.coherent_extension
#print axioms Unification.ChannelSelection.cover
#print axioms Unification.ChannelSelection.grid_error
#print axioms Unification.ChannelSelection.grid_cost
#print axioms Unification.ChannelSelection.grid_upper
#print axioms Unification.ChannelSelection.price_floor
#print axioms Unification.ChannelSelection.window
#print axioms Unification.ChannelSelection.minimax
#print axioms Unification.ChannelSelection.settings
#print axioms Unification.ChannelSelection.safe
#print axioms Unification.ChannelSelection.attainable
#print axioms Unification.ChannelSelection.even_safe
#print axioms Unification.ChannelSelection.even_attainable
