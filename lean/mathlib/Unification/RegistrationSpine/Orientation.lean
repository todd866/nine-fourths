import Unification.RegistrationSpine.Relations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Reconstructing relative orientation from unsigned overlaps

A minimum detector reading certifies opposite phases. Two nonparallel
such pairs suffice to reconstruct a missing overlap and to compare
orientations. Reflecting every phase still preserves the whole table.
No timestamp, spatial embedding or signed reading enters the decoder.
-/

namespace Unification.RegistrationSpine.Orientation
open RelationOnly Real
noncomputable section

/-- The sole calibration test is itself an unsigned reading. -/
structure Axis where
  pole : ℝ
  back : ℝ
  check : pair pole back = 1/2

def raw (u : Axis) (x : ℝ) : ℝ × ℝ := (pair u.pole x, pair u.back x)
def contrast (t : ℝ × ℝ) : ℝ := 2 * (t.1 - t.2)
abbrev Sample := (ℝ × ℝ) × (ℝ × ℝ)
def sample (u v : Axis) (x : ℝ) : Sample := (raw u x, raw v x)
def crossRead (u v : Axis) : ℝ := contrast (raw u v.pole)
def det (c : ℝ) : ℝ := 1 - c^2
def residual (c : ℝ) (t : Sample) : ℝ := contrast t.2 - c * contrast t.1

def cosine (c : ℝ) (t w : Sample) : ℝ :=
  contrast t.1 * contrast w.1 + residual c t * residual c w / det c

def turn (t w : Sample) : ℝ :=
  contrast t.1 * contrast w.2 - contrast t.2 * contrast w.1

variable (u v : Axis)

theorem opposite :
    cos (u.back-u.pole) = -1 ∧ sin (u.back-u.pole) = 0 := by
  have h := u.check
  unfold pair weight at h
  have hc : cos (u.back-u.pole) = -1 := by
    rcases min_choice (0:ℝ) (cos (u.back-u.pole)) with e|e <;> linarith
  have unit := sin_sq_add_cos_sq (u.back-u.pole)
  rw [hc] at unit
  exact ⟨hc,by nlinarith⟩

theorem reverse_projection (x : ℝ) : cos (x-u.back) = -cos (x-u.pole) := by
  rw [show x-u.back = (x-u.pole)-(u.back-u.pole) by ring, cos_sub,
      (opposite u).1, (opposite u).2]
  ring

theorem projection (x : ℝ) : contrast (raw u x) = cos (x-u.pole) := by
  simp only [contrast,raw,pair,weight,reverse_projection]
  rcases le_total 0 (cos (x-u.pole)) with h|h
  · rw [min_eq_left h,min_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,min_eq_left (neg_nonneg.mpr h)]
    ring

theorem measured_rank : det (crossRead u v) = sin (v.pole-u.pole)^2 := by
  unfold crossRead det
  rw [projection]
  linarith [sin_sq_add_cos_sq (v.pole-u.pole)]

theorem transverse (x : ℝ) :
    residual (crossRead u v) (sample u v x) = sin (x-u.pole) * sin (v.pole-u.pole) := by
  simp only [residual,crossRead,sample,projection]
  rw [show x-v.pole = (x-u.pole)-(v.pole-u.pole) by ring, cos_sub]
  ring

/-- A missing comparison is reconstructed, including when the output is clipped. -/
theorem reconstruct (rank : det (crossRead u v) ≠ 0) (x y : ℝ) :
    cosine (crossRead u v) (sample u v x) (sample u v y) = cos (y-x) := by
  rw [measured_rank] at rank
  have h : sin (v.pole-u.pole) ≠ 0 := fun e => rank (by rw [e]; norm_num)
  unfold cosine
  rw [transverse,transverse,measured_rank]
  simp only [sample,projection]
  rw [show y-x = (y-u.pole)-(x-u.pole) by ring,cos_sub (y-u.pole) (x-u.pole)]
  field_simp

/-- Both signs reverse together. Their product is observable. -/
theorem relative_turn (x y : ℝ) :
    turn (sample u v x) (sample u v y) = sin (y-x) * sin (v.pole-u.pole) := by
  simp only [turn,sample,projection]
  rw [show y-v.pole = (y-u.pole)-(v.pole-u.pole) by ring,
      show x-v.pole = (x-u.pole)-(v.pole-u.pole) by ring,
      show y-x = (y-u.pole)-(x-u.pole) by ring,
      cos_sub (y-u.pole) (v.pole-u.pole), cos_sub (x-u.pole) (v.pole-u.pole),
      sin_sub (y-u.pole) (x-u.pole)]
  ring

/-- A decoder with every unsigned pair, including the target, still
cannot choose a global handedness for unrestricted configurations. -/
theorem reflection_obstruction {V : Type*} (x : V → ℝ) (i j : V)
    (decode : (V → V → ℝ) → ℝ) :
    ∃ z ∈ ({x, fun k => -x k} : Set (V → ℝ)),
      |sin (x j - x i)| ≤ |decode (fun k l => pair (z k) (z l)) - sin (z j - z i)| := by
  by_contra! bad
  have a := bad x (by simp)
  have b := bad (fun k => -x k) (by simp)
  simp only [reflect,show -x j - -x i = -(x j - x i) by ring,sin_neg] at b
  rcases le_total 0 (sin (x j - x i)) with h|h
  · rw [abs_of_nonneg h] at a b
    linarith [(abs_lt.mp a).1,(abs_lt.mp b).2]
  · rw [abs_of_nonpos h] at a b
    linarith [(abs_lt.mp a).2,(abs_lt.mp b).1]

/-- One external sign choice suffices to orient every difference relative to
the same two axes. The size of the denominator is measured. -/
theorem orient_with_bit (rank : det (crossRead u v) ≠ 0) (x y : ℝ) :
    turn (sample u v x) (sample u v y) /
      ((if 0 < sin (v.pole-u.pole) then (1:ℝ) else -1) * sqrt (det (crossRead u v))) =
      sin (y-x) := by
  rw [measured_rank] at rank ⊢
  have ne : sin (v.pole-u.pole) ≠ 0 := fun e => rank (by rw [e]; norm_num)
  rw [relative_turn,sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne ne with h|h
  · rw [ite_eq_right h.not_gt,abs_of_neg h,neg_one_mul,neg_neg,mul_div_cancel_right₀ _ ne]
  · rw [ite_eq_left h,abs_of_pos h,one_mul,mul_div_cancel_right₀ _ ne]

/-- Error is measured on the raw unsigned channels, before subtraction. -/
def Within (η : ℝ) (t w : Sample) : Prop :=
  |t.1.1 - w.1.1| ≤ η ∧ |t.1.2 - w.1.2| ≤ η ∧
  |t.2.1 - w.2.1| ≤ η ∧ |t.2.2 - w.2.2| ≤ η

def Accurate (u v : Axis) (η δ : ℝ) (decode : Sample → Sample → ℝ) : Prop :=
  ∀ x y t w, Within η t (sample u v x) → Within η w (sample u v y) →
    |decode t w - pair x y| ≤ δ

theorem within_zero (t w : Sample) : Within 0 t w ↔ t = w := by
  simp [Within,Prod.ext_iff,sub_eq_zero,and_assoc]

theorem midpoint_error (z : ℝ) :
    |(1 - |z|/4) - weight z| = |z|/4 := by
  unfold weight
  rcases le_total 0 z with h|h
  · rw [min_eq_left h,abs_of_nonneg h,abs_of_nonpos (by linarith : 1-z/4-(1+0/2) ≤ 0)]
    ring
  · rw [min_eq_right h,abs_of_nonpos h,abs_of_nonneg (by linarith : 0 ≤ 1- -z/4-(1+z/2))]
    ring

/-- A single corrupted sample is compatible with both quarter-turns.
The first axis sees exactly the same value even before corruption. -/
theorem shared_sample {η : ℝ} (blur : |sin (v.pole-u.pole)| ≤ 4*η) :
    ∃ w, Within η w (sample u v (u.pole+π/2)) ∧
         Within η w (sample u v (u.pole-π/2)) := by
  have pos : 0 ≤ η := by linarith [abs_nonneg (sin (v.pole-u.pole))]
  let m := 1 - |sin (v.pole-u.pole)|/4
  refine ⟨((1,1),(m,m)),?_⟩
  have cp : cos (u.pole+π/2-v.pole) = sin (v.pole-u.pole) := by
    rw [show u.pole+π/2-v.pole = π/2-(v.pole-u.pole) by ring,cos_pi_div_two_sub]
  have cm : cos (u.pole-π/2-v.pole) = -sin (v.pole-u.pole) := by
    rw [show u.pole-π/2-v.pole = -((v.pole-u.pole)+π/2) by ring,cos_neg,cos_add_pi_div_two]
  have hp : |m - weight (sin (v.pole-u.pole))| ≤ η := by
    unfold m
    rw [midpoint_error]
    linarith
  have hm : |m - weight (-sin (v.pole-u.pole))| ≤ η := by
    have e := midpoint_error (-sin (v.pole-u.pole))
    rw [abs_neg] at e
    unfold m
    linarith
  have zero : weight 0 = 1 := by norm_num [weight]
  simp only [Within,sample,raw,pair,reverse_projection,cp,cm,
    show u.pole+π/2-u.pole = π/2 by ring, show u.pole-π/2-u.pole = -(π/2) by ring,
    cos_neg,cos_pi_div_two,neg_zero,neg_neg,zero,sub_self,abs_zero]
  exact ⟨⟨pos,pos,hp,hm⟩,pos,pos,hm,hp⟩

/-- Sufficient condition for the full worst-case loss, even with perfectly
known reference calibration. The midpoint decoder attains the bound. -/
theorem noisy_quarter {η δ : ℝ} (blur : |sin (v.pole-u.pole)| ≤ 4*η) :
    (∃ decode, Accurate u v η δ decode) ↔ 1/4 ≤ δ := by
  constructor
  · rintro ⟨decode,h⟩
    obtain ⟨w,hp,hm⟩ := shared_sample u v blur
    have a := h _ _ w w hp hp
    have b := h _ _ w w hp hm
    have e : pair (u.pole+π/2) (u.pole-π/2) = 1/2 := by
      unfold pair weight
      rw [show u.pole-π/2-(u.pole+π/2) = -π by ring]
      norm_num
    rw [e] at b
    have d : pair (u.pole+π/2) (u.pole+π/2) = 1 := by norm_num [pair,weight]
    rw [d] at a
    linarith [(abs_le.mp a).1,(abs_le.mp b).2]
  · intro big
    refine ⟨fun _ _ => 3/4,fun x y _ _ _ _ => ?_⟩
    have hb := bounds x y
    exact abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩

/-- Sharp noiseless criterion for a fixed calibrated pair of axes, with
unrestricted test phases. The decoder itself uses only measured inputs. -/
theorem accuracy_iff {δ : ℝ} (hd : 0 ≤ δ) :
    (∃ decode, Accurate u v 0 δ decode) ↔ det (crossRead u v) ≠ 0 ∨ 1/4 ≤ δ := by
  by_cases h : det (crossRead u v) = 0
  · have eq : sin (v.pole-u.pole) = 0 := by
      rw [measured_rank] at h
      nlinarith
    rw [noisy_quarter u v (by rw [eq]; norm_num)]
    simp [h]
  · refine ⟨fun _ => Or.inl h, fun _ => ?_⟩
    refine ⟨fun t w => weight (cosine (crossRead u v) t w),?_⟩
    intro x y t w ht hw
    change |weight (cosine (crossRead u v) t w) - pair x y| ≤ δ
    rw [(within_zero _ _).mp ht,(within_zero _ _).mp hw,reconstruct u v h]
    simpa [pair] using hd

/-! ### Stability with bounded readout errors and exact calibration -/

def clip (r z : ℝ) : ℝ := min r (max (-r) z)

/-- Clipping to the known range never increases error. -/
theorem clip_error {z x r e : ℝ} (hx : |x| ≤ r) (he : |z-x| ≤ e) :
    |clip r z| ≤ r ∧ |clip r z - x| ≤ e := by
  have hr := (abs_nonneg x).trans hx
  have hn := (abs_nonneg _).trans he
  rw [abs_le] at hx he
  unfold clip
  refine ⟨abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩,
    abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith) ((show -e+x ≤ z by linarith).trans (le_max_right _ _))
  · rw [sub_le_iff_le_add]
    exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem clipped_product {r e x y z w : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z-x| ≤ e) (hw : |w-y| ≤ e) :
    |clip r z * clip r w - x*y| ≤ 2*r*e := by
  obtain ⟨bz,ez⟩ := clip_error hx hz
  obtain ⟨_,ew⟩ := clip_error hy hw
  rw [show clip r z * clip r w - x*y =
    clip r z * (clip r w-y) + (clip r z-x)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a := mul_le_mul bz ew (abs_nonneg _) ((abs_nonneg x).trans hx)
  have b := mul_le_mul ez hy (abs_nonneg _) ((abs_nonneg _).trans hz)
  linarith

theorem contrast_error {t w : ℝ × ℝ} {η : ℝ}
    (a : |t.1-w.1| ≤ η) (b : |t.2-w.2| ≤ η) :
    |contrast t - contrast w| ≤ 4*η := by
  rw [abs_le] at a b ⊢
  unfold contrast
  constructor <;> linarith

theorem residual_error {c η : ℝ} {t w : Sample} (h : Within η t w) :
    |residual c t - residual c w| ≤ 4*η*(1+|c|) := by
  have a := contrast_error h.1 h.2.1
  have b := contrast_error h.2.2.1 h.2.2.2
  have m := mul_le_mul_of_nonneg_left a (abs_nonneg c)
  rw [← abs_mul] at m
  rw [abs_le] at b m ⊢
  unfold residual
  constructor <;> linarith

theorem weight_error (z x : ℝ) : |weight z - weight x| ≤ |z-x|/2 := by
  have h := abs_le.mp (le_refl |z-x|)
  unfold weight
  rw [abs_le]
  rcases min_choice 0 z with a|a <;> rcases min_choice 0 x with b|b <;>
    constructor <;> linarith [min_le_left (0:ℝ) z, min_le_right (0:ℝ) z,
      min_le_left (0:ℝ) x, min_le_right (0:ℝ) x, abs_nonneg (z-x)]

/-- A decoder that only uses the measured cross reading and the eight
endpoint readings. Clip in the two known coordinate ranges. -/
def estimate (c : ℝ) (t w : Sample) : ℝ :=
  let r := sqrt (det c)
  weight (clip 1 (contrast t.1) * clip 1 (contrast w.1) +
    clip r (residual c t) * clip r (residual c w) / det c)

theorem residual_bound (x : ℝ) :
    |residual (crossRead u v) (sample u v x)| ≤ sqrt (det (crossRead u v)) := by
  rw [transverse,abs_mul,measured_rank,sqrt_sq_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

/-- The error guarantee improves with the measured transverse separation.
The calibration of the axes is exact, while every endpoint channel may
be perturbed independently. -/
theorem stable (rank : 0 < det (crossRead u v)) (η : ℝ) :
    Accurate u v η (4*η + 4*η*(1+|crossRead u v|)/sqrt (det (crossRead u v)))
      (estimate (crossRead u v)) := by
  intro x y t w ht hw
  let c := crossRead u v
  let r := sqrt (det c)
  have rp : 0 < r := sqrt_pos.mpr rank
  have sq : det c = r^2 := (sq_sqrt rank.le).symm
  have bound : ∀ z, |contrast (sample u v z).1| ≤ 1 := by
    intro z
    simp only [sample,projection]
    exact abs_cos_le_one _
  have a := clipped_product (bound x) (bound y)
    (contrast_error ht.1 ht.2.1) (contrast_error hw.1 hw.2.1)
  have b := clipped_product (residual_bound u v x) (residual_bound u v y)
    (residual_error (c := c) ht) (residual_error (c := c) hw)
  have ratio : (2*r*(4*η*(1+|c|))) / det c = 2*(4*η*(1+|c|)/r) := by
    rw [sq]
    field_simp
  unfold estimate pair
  rw [← reconstruct u v rank.ne' x y]
  refine (weight_error _ _).trans ?_
  unfold cosine
  rw [add_sub_add_comm,← sub_div]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_div,abs_of_pos rank]
  have bd := (div_le_div_of_nonneg_right b rank.le).trans_eq ratio
  change _ ≤ 4*η + 4*η*(1+|c|)/r
  linarith only [a,bd]

/-! ### Nearly opposite reference pairs -/

/-- A comparison axis for error analysis. No reference at p + π needs
to be physically available in the approximate result below. -/
def ideal (p : ℝ) : Axis :=
  ⟨p, p + π, by norm_num [pair,weight]⟩

def channels (a a' b b' x : ℝ) : Sample :=
  ((pair a x, pair a' x), (pair b x, pair b' x))

/-- In the unclipped range the raw detector gives a cosine directly. -/
theorem active {p q : ℝ} (h : pair p q < 1) :
    cos (q-p) = 2*(pair p q - 1) := by
  unfold pair weight at h ⊢
  rcases min_choice (0:ℝ) (cos (q-p)) with e|e <;> linarith

/-- Near-minimal overlap controls the error of replacing a reference by
the exact antipode, uniformly in the tested phase. -/
theorem near_back {p q τ : ℝ} (small : τ < 1/2) (cal : pair p q ≤ 1/2 + τ)
    (x : ℝ) : |pair q x - pair (p+π) x| ≤ sqrt τ := by
  have c := active (show pair p q < 1 by linarith)
  have twice := cos_two_mul ((q-p)/2)
  rw [show 2*((q-p)/2) = q-p by ring] at twice
  have half : |cos ((q-p)/2)| ≤ sqrt τ := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by linarith)
  unfold pair
  refine (weight_error _ _).trans ?_
  rw [show x-(p+π) = (x-p)-π by ring,cos_sub_pi,sub_neg_eq_add,add_comm (cos (x-q)),
    cos_add_cos,show x-p-(x-q) = q-p by ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have bound := mul_le_mul (abs_cos_le_one ((x-p+(x-q))/2)) half (abs_nonneg _) zero_le_one
  linarith

theorem sample_error {a a' b b' τ η x : ℝ} {t : Sample}
    (small : τ < 1/2) (ha : pair a a' ≤ 1/2 + τ) (hb : pair b b' ≤ 1/2 + τ)
    (ht : Within η t (channels a a' b b' x)) :
    Within (η + sqrt τ) t (sample (ideal a) (ideal b) x) := by
  simp only [Within, channels, sample, raw, ideal] at ht ⊢
  have h : η ≤ η + sqrt τ := le_add_of_nonneg_right (sqrt_nonneg _)
  exact ⟨ht.1.trans h,
    (abs_sub_le t.1.2 (pair a' x) (pair (a+π) x)).trans (add_le_add ht.2.1 (near_back small ha x)),
    ht.2.2.1.trans h,
    (abs_sub_le t.2.2 (pair b' x) (pair (b+π) x)).trans (add_le_add ht.2.2.2 (near_back small hb x))⟩

/-- Three exact calibration readings suffice to bound reconstruction
error for imperfectly opposed references. The two endpoint samples
each allow four independent errors bounded by η. -/
theorem near_reconstruct {a a' b b' τ η x y : ℝ} {t w : Sample}
    (small : τ < 1/2) (ha : pair a a' ≤ 1/2 + τ) (hb : pair b b' ≤ 1/2 + τ)
    (cross : pair a b ∈ Set.Ioo (1/2:ℝ) 1)
    (ht : Within η t (channels a a' b b' x)) (hw : Within η w (channels a a' b b' y)) :
    let c := 2*(pair a b - 1)
    let e := η + sqrt τ
    |estimate c t w - pair x y| ≤ 4*e + 4*e*(1+|c|)/sqrt (det c) := by
  have hc : crossRead (ideal a) (ideal b) = 2*(pair a b - 1) := by
    unfold crossRead
    rw [projection]
    exact active cross.2
  have rank : 0 < det (crossRead (ideal a) (ideal b)) := by
    rw [hc]
    unfold det
    nlinarith [cross.1,cross.2]
  have ok := stable (ideal a) (ideal b) rank (η + sqrt τ) x y t w
    (sample_error small ha hb ht) (sample_error small ha hb hw)
  rw [hc] at ok
  exact ok

end
end Unification.RegistrationSpine.Orientation
#print axioms Unification.RegistrationSpine.Orientation.opposite
#print axioms Unification.RegistrationSpine.Orientation.reverse_projection
#print axioms Unification.RegistrationSpine.Orientation.projection
#print axioms Unification.RegistrationSpine.Orientation.measured_rank
#print axioms Unification.RegistrationSpine.Orientation.transverse
#print axioms Unification.RegistrationSpine.Orientation.reconstruct
#print axioms Unification.RegistrationSpine.Orientation.relative_turn
#print axioms Unification.RegistrationSpine.Orientation.reflection_obstruction
#print axioms Unification.RegistrationSpine.Orientation.orient_with_bit
#print axioms Unification.RegistrationSpine.Orientation.within_zero
#print axioms Unification.RegistrationSpine.Orientation.midpoint_error
#print axioms Unification.RegistrationSpine.Orientation.shared_sample
#print axioms Unification.RegistrationSpine.Orientation.noisy_quarter
#print axioms Unification.RegistrationSpine.Orientation.accuracy_iff
#print axioms Unification.RegistrationSpine.Orientation.clip_error
#print axioms Unification.RegistrationSpine.Orientation.clipped_product
#print axioms Unification.RegistrationSpine.Orientation.contrast_error
#print axioms Unification.RegistrationSpine.Orientation.residual_error
#print axioms Unification.RegistrationSpine.Orientation.weight_error
#print axioms Unification.RegistrationSpine.Orientation.residual_bound
#print axioms Unification.RegistrationSpine.Orientation.stable
#print axioms Unification.RegistrationSpine.Orientation.active
#print axioms Unification.RegistrationSpine.Orientation.near_back
#print axioms Unification.RegistrationSpine.Orientation.sample_error
#print axioms Unification.RegistrationSpine.Orientation.near_reconstruct
