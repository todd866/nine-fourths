import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exchange, renewal and visible records

Separate results, each with its own hypotheses: exchange of tagged partners,
retries, filament lengths, feedback records, motor coverage and measurement error.

In the tagged exchange results the encounter can visit an arbitrary finite
set of hidden conformations, and the hypotheses are first-step and
visit-balance equations. Existence of finite expected times and visits is
required for the stochastic reading.

Probabilities and fractions refer to values in [0,1], and rates and masses
to nonnegative values. The arrays K in `Visits` and `FirstStep` and Q in
`silent_exit` and `adaptive_silent_record` hold only moves between hidden
states: each row sums to one minus the chance of returning or leaving.
Every other transition kernel is nonnegative with unit row sums. These are
conditions for the interpretation. The algebra often holds for signed inputs.
-/
namespace DisorderedExchange
open Finset

variable {I : Type*} [Fintype I]

/-- Entry mass plus internal arrivals equals the expected visits per encounter. -/
def Visits (entry v : I → ℝ) (K : I → I → ℝ) : Prop :=
  ∀ j, v j = entry j + ∑ i, v i * K i j

/-- A visit costs time t. Returning to the original pair incurs B again.
The remaining probability after return and internal moves ends residence. -/
def FirstStep (t r E : I → ℝ) (K : I → I → ℝ) (B : ℝ) : Prop :=
  ∀ i, E i = t i + r i * B + ∑ j, K i j * E j

theorem eliminate_hidden {entry v t r E : I → ℝ} {K : I → I → ℝ} {B : ℝ}
    (vis : Visits entry v K) (step : FirstStep t r E K B) :
    ∑ i, entry i * E i = (∑ i, v i * t i) + (∑ i, v i * r i) * B := by
  have h : ∑ i, v i * E i =
      ((∑ i, v i * t i) + (∑ i, v i * r i) * B) +
      ∑ j, (v j - entry j) * E j := by
    calc
      _ = ∑ i, v i * (t i + r i * B + ∑ j, K i j * E j) :=
        sum_congr rfl fun i _ => congrArg (v i * ·) (step i)
      _ = _ := by
        simp only [mul_add, sum_add_distrib, mul_sum, ← mul_assoc, sum_mul]
        congr 1
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [show v j - entry j = ∑ i, v i * K i j by linarith [vis j], sum_mul]
  simp only [sub_mul, sum_sub_distrib] at h
  linarith

/-- Direct release has rate d and entry into an encounter has rate a. -/
theorem residence_balance {entry v t r E : I → ℝ} {K : I → I → ℝ} {B d a : ℝ}
    (vis : Visits entry v K) (step : FirstStep t r E K B)
    (pair : (d+a)*B = 1 + a * ∑ i, entry i * E i) :
    (d+a*(1-∑ i, v i * r i))*B = 1+a*(∑ i, v i * t i) := by
  rw [eliminate_hidden vis step] at pair
  linear_combination pair

/-- p is loss probability per encounter, w is mean encounter time. -/
theorem faster_iff {a d p w B : ℝ} (ha : 0 < a) (hd : 0 < d) (hp : 0 ≤ p)
    (bal : (d+a*p)*B = 1+a*w) :
    B < 1/d ↔ d*w < p := by
  rw [lt_div_iff₀ hd, ← mul_lt_mul_iff_right₀ (show 0 < d+a*p by positivity),
    ← mul_assoc, bal]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h ha]

/-- The finite-network threshold with the internal coordinates eliminated. -/
theorem network_threshold {entry v t r E : I → ℝ} {K : I → I → ℝ} {B d a : ℝ}
    (vis : Visits entry v K) (step : FirstStep t r E K B)
    (pair : (d+a)*B = 1 + a * ∑ i, entry i * E i)
    (ha : 0 < a) (hd : 0 < d) (mass : ∑ i, v i * r i ≤ 1) :
    B < 1/d ↔ d*(∑ i, v i * t i) < 1-∑ i, v i * r i :=
  faster_iff ha hd (sub_nonneg.mpr mass) (residence_balance vis step pair)

/-- Compare two concentrations at fixed encounter dynamics. -/
theorem concentration_effect {a b d p w A B : ℝ} (hd : 0 < d)
    (ha : 0 ≤ a) (hab : a < b) (hp : 0 ≤ p)
    (one : (d+a*p)*A = 1+a*w) (two : (d+b*p)*B = 1+b*w) :
    B < A ↔ d*w < p := by
  have identity : (d+a*p)*(d+b*p)*(A-B) = (b-a)*(p-d*w) := by
    linear_combination (d+b*p)*one - (d+a*p)*two
  have hb := ha.trans hab.le
  have h : 0 < (d+a*p)*(d+b*p) := by positivity
  rw [← sub_pos, ← mul_pos_iff_of_pos_left h, identity,
      mul_pos_iff_of_pos_left (sub_pos.mpr hab), sub_pos]

/-- Numbers only: 2/5 < 1/2 < 5/8. By `faster_iff` with d = 1 and p = 1/2,
a single exit rate 5/2 shortens mean residence, while an even mixture of
exit rates 1 and 4, with the same mean rate, does not. -/
theorem matched_exit_rates :
    ((1:ℝ)+4)/2 = 5/2 ∧
    1/(5/2:ℝ) < 1/2 ∧ (1/2:ℝ) < (1/1 + 1/4)/2 := by
  norm_num

/-- Symmetric interconversion at rate m between two encounter conformations.
The first-step equations give their mean lifetimes x and y, before exit
through either channel. Entry is uniform and either partner exits with
probability one half. Faster mixing reverses the concentration response. -/
theorem mixing_threshold {m x y a b A B : ℝ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hab : a < b)
    (slow : (1+m)*x = 1+m*y) (fast : (4+m)*y = 1+m*x)
    (one : (1+a*(1/2))*A = 1+a*((x+y)/2))
    (two : (1+b*(1/2))*B = 1+b*((x+y)/2)) :
    B < A ↔ 1 < m := by
  have duration : (4+5*m)*(x+y) = 5+4*m := by
    linear_combination (4+2*m)*slow + (1+2*m)*fast
  rw [concentration_effect (by norm_num) ha hab (by norm_num) one two,
      ← mul_lt_mul_iff_right₀ (show 0 < 4+5*m by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The mean-residence equation has one solution, fixed by d, a, p and w. -/
theorem same_record {d a p w A B : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (one : (d+a*p)*A = 1+a*w) (two : (d+a*p)*B = 1+a*w) :
    A = B :=
  mul_left_cancel₀ (ne_of_gt (show 0 < d+a*p by positivity)) (one.trans two.symm)

/-- The displayed numerical bounds imply a strict half-margin.
The rounded rates from Sottini et al. motivate these sensitivity inputs.
Applying the margin to equal partner loss requires a separate symmetry assumption. -/
theorem reported_margin {d k : ℝ} (hd : d ≤ 1.8) (hk : 1700 ≤ k) :
    d * (1/k) < 1/2 := by
  rw [← div_eq_mul_one_div, div_lt_iff₀ (by linarith : 0 < k)]
  linarith

/-- The high-FRET interval can begin in the pair (flux f) or directly in
the ternary state (flux g). With a = competitor entry rate and k = ternary
exit rate, this is the cleared form of Eq. 15 of Sottini et al., Nat Commun
11:5736 (2020), doi:10.1038/s41467-020-18859-x, as corrected in 2023
(doi:10.1038/s41467-023-41573-3). -/
theorem observed_dwell {a d k f g B T H : ℝ}
    (pair : (d+a)*B = 1+a*T)
    (trimer : k*T = 1+(k/2)*B)
    (entry : (f+g)*H = f*B+g*T) :
    k*(2*d+a)*(f+g)*H = 2*f*(k+a)+g*(2*d+k+2*a) := by
  linear_combination k*(2*d+a)*entry + (2*f+g)*k*pair +
    (2*f*a+2*g*(d+a))*trimer

/-- Both outcomes of an encounter leave H occupied. Successive partners
start identical renewal cycles. U ends at the first vacancy and N counts
the expected identity changes before that vacancy. -/
theorem occupied_turnover {a d w p U N B : ℝ}
    (busy : (d+a)*U = 1+a*(w+U))
    (count : (d+a)*N = a*(p+N))
    (tag : (d+a*p)*B = 1+a*w)
    (hd : 0 < d) :
    d*U = 1+a*w ∧ d*N = a*p ∧ U = (1+N)*B := by
  have u : d*U = 1+a*w := by linear_combination busy
  have n : d*N = a*p := by linear_combination count
  refine ⟨u,n,mul_left_cancel₀ (ne_of_gt hd) ?_⟩
  linear_combination u - tag - B*n

/-- With positive entry, positive time in the encounter, and enough
substitution, the original tag leaves sooner but coverage lasts longer. -/
theorem opposite_clocks {a d w p U B : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hw : 0 < w) (advantage : d*w < p)
    (busy : (d+a)*U = 1+a*(w+U))
    (tag : (d+a*p)*B = 1+a*w) :
    B < 1/d ∧ 1/d < U := by
  refine ⟨(faster_iff ha hd (le_trans (mul_pos hd hw).le advantage.le) tag).mpr advantage, ?_⟩
  rw [div_lt_iff₀ hd]
  nlinarith [mul_pos ha hw]

/-- A failed handoff (probability q) leaves the site vacant. A successful
replacement (probability p) ends the tag but renews occupied service.
This reading requires p + q ≤ 1 and a nonnegative waiting time w. -/
theorem fallible_handoff {a d w p q U N B : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (busy : (d+a)*U = 1+a*(w+(1-q)*U))
    (count : (d+a)*N = a*(p+(1-q)*N))
    (tag : (d+a*(p+q))*B = 1+a*w) :
    U = (1+N)*B ∧ (B < 1/d ∧ 1/d < U ↔ q < d*w ∧ d*w < p+q) := by
  have u : (d+a*q)*U = 1+a*w := by linear_combination busy
  have n : (d+a*q)*N = a*p := by linear_combination count
  have pos : 0 < d+a*q := by positivity
  constructor
  · apply mul_left_cancel₀ (ne_of_gt pos)
    linear_combination u - tag - B*n
  · rw [faster_iff ha hd (add_nonneg hp hq) tag, and_comm, div_lt_iff₀ hd,
        ← mul_lt_mul_iff_right₀ pos, ← mul_assoc, u]
    have iff : (d+a*q)*1 < (1+a*w)*d ↔ q < d*w := by
      conv_rhs => rw [← mul_lt_mul_iff_right₀ ha]
      constructor <;> intro h <;> nlinarith
    rw [iff]

/-- A role requires at least r simultaneous contacts from one partner.
Each step removes one contact of the old partner or adds one to the new. -/
def ContinuousTransfer (n r : ℕ) : Prop :=
  ∃ (last : ℕ) (old new : ℕ → ℕ),
    old 0 = n ∧ new 0 = 0 ∧ old last = 0 ∧ new last = n ∧
    (∀ i ≤ last, old i + new i ≤ n ∧ (r ≤ old i ∨ r ≤ new i)) ∧
    (∀ i < last,
      (old i = old (i+1) + 1 ∧ new (i+1) = new i) ∨
      (old (i+1) = old i ∧ new (i+1) = new i + 1))

/-- If a role passes from one partner to the other with only one partner
changing per step, the site has room for two qualified partners: 2r ≤ n.
The argument allows arbitrary reversals and jumps by one partner. -/
theorem overlap_required {n r last : ℕ} {old new : ℕ → ℕ}
    (start : new 0 = 0) (finish : old last = 0)
    (live : ∀ i ≤ last, old i + new i ≤ n ∧ (r ≤ old i ∨ r ≤ new i))
    (step : ∀ i < last, old (i+1) = old i ∨ new (i+1) = new i) :
    2*r ≤ n := by
  by_contra h
  have stays : ∀ i ≤ last, new i < r := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro ht
      have prev := ih (by omega)
      have before := live i (by omega)
      have after := live (i+1) ht
      have one := step i (by omega)
      omega
  have final := stays last le_rfl
  have cover := live last le_rfl
  omega

/-- When the old partner only lets go and the new one only takes hold, one
contact at a time, a continuous path exists exactly when 2r ≤ n.
`overlap_required` gives the same limit when partners may also reverse or
jump. No likelihood is asserted. -/
theorem transfer_capacity (n r : ℕ) : ContinuousTransfer n r ↔ 2*r ≤ n := by
  constructor
  · rintro ⟨last,old,new,_,start,finish,_,live,step⟩
    apply overlap_required start finish live
    intro i hi
    rcases step i hi with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  · intro cap
    refine ⟨2*n,fun i => n-(i+1)/2,fun i => i/2,?_,?_,?_,?_,?_,?_⟩
    all_goals intros; dsimp
    all_goals omega

/-- Applying the two-partner generator to any function of total contacts
eliminates the allocation of the formation budget. Here up and down
are its two finite differences, x and y the contact loss intensities. -/
theorem pooled_generator (x y free a b budget up down : ℝ)
    (fixed : a+b = budget) :
    free*a*up + free*b*up + x*down + y*down =
      free*budget*up + (x+y)*down := by
  rw [← fixed]
  ring

/-- Identical counts can support different role readings. A transition
from two holders with r-1 contacts each to one with all of them
changes qualification at fixed total, for every r at least two. -/
theorem same_total_distinct_role (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c d : ℕ, a+b = c+d ∧ r ≤ a+b ∧
      (r ≤ a ∨ r ≤ b) ∧ c < r ∧ d < r := by
  exact ⟨2*(r-1),0,r-1,r-1,by omega,by omega,by omega,by omega,by omega⟩

/-- N is vacant, T is still occupied but open. Both look low to the
linker reporter. Each has the same probability h of closure in one
uniformised tick when h, b and k are nonnegative and h+b, h+k are at most one. -/
theorem low_survival (h b k : ℝ) (N T : ℕ → ℝ)
    (n0 : N 0 = 1) (t0 : T 0 = 1)
    (ns : ∀ j, N (j+1) = (1-h-b)*N j + b*T j)
    (ts : ∀ j, T (j+1) = k*N j + (1-h-k)*T j) (j : ℕ) :
    N j = (1-h)^j ∧ T j = (1-h)^j := by
  induction j with
  | zero => simp [n0,t0]
  | succ j ih =>
    rw [ns,ts,ih.1,ih.2,pow_succ]
    constructor <;> ring

/-- Starting closed, each low excursion starts either with vacancy
(rate d) or with an open, occupied complex (rate a). Its chance of
reclosure before vacancy is s. C counts closed episodes up to first
vacancy, including the initial episode. -/
theorem recovery_count {a d h k s C : ℝ}
    (reclose : (h+k)*s = h)
    (episodes : (d+a)*C = d+a + a*s*C) :
    (d*(h+k)+a*k)*C = (d+a)*(h+k) := by
  linear_combination (h+k)*episodes + a*C*reclose

/-- With d, a and h fixed, a larger hidden loss rate gives a strictly
smaller expected number of closed episodes before the first vacancy. The
closed exit rate d+a and, by `low_survival`, the law of the low intervals do
not involve that rate, so the linker signal alone cannot show the difference. -/
theorem recovery_order {d a h k l C D : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hh : 0 < h) (hk : 0 ≤ k) (hkl : k < l)
    (slow : (d*(h+k)+a*k)*C = (d+a)*(h+k))
    (fast : (d*(h+l)+a*l)*D = (d+a)*(h+l)) : D < C := by
  have hl := hk.trans hkl.le
  have identity : (d*(h+k)+a*k)*(d*(h+l)+a*l)*(C-D) =
      (d+a)*a*h*(l-k) := by
    linear_combination (d*(h+l)+a*l)*slow - (d*(h+k)+a*k)*fast
  have pos : 0 < (d+a)*a*h*(l-k) := by
    have := sub_pos.mpr hkl
    positivity
  rw [← identity] at pos
  exact sub_pos.mp (pos_of_mul_pos_right pos (by positivity))

/-- First vacancy times from the closed and open occupied states. -/
theorem first_vacancy {d a h k U V : ℝ}
    (closed : (d+a)*U = 1+a*V) (opened : (h+k)*V = 1+h*U) :
    (d*(h+k)+a*k)*U = h+k+a := by
  linear_combination (h+k)*closed + a*opened

/-- Three mean times recover the expected episode count C without measuring
the hidden loss rate k: the closed dwell 1/(d+a), the low dwell 1/h, and the
mean time U to first vacancy. Equivalently C = (U + 1/h)/(1/(d+a) + 1/h). -/
theorem paired_readout {d a h k U V s C : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (hh : 0 < h) (hk : 0 ≤ k)
    (closed : (d+a)*U = 1+a*V) (opened : (h+k)*V = 1+h*U)
    (reclose : (h+k)*s = h) (episodes : (d+a)*C = d+a + a*s*C) :
    (h+d+a)*C = (d+a)*(1+h*U) := by
  apply mul_left_cancel₀ (show d*(h+k)+a*k ≠ 0 by positivity)
  linear_combination (h+d+a)*(recovery_count reclose episodes) -
    (d+a)*h*(first_vacancy closed opened)

/-- Residence integrals R (ready), P (primed), J (stalled) for one
occupied interval starting ready. Vacancy hazard d, progress rate m,
stall rate j, s = d + spontaneous repair rate. Exchange at rate x
clears stalls and discards a fraction q of primed intermediates. -/
theorem interval_output {d m j s q x R P J : ℝ}
    (exit : d*(R+P+J) = 1)
    (stall : (s+x)*J = j*(R+P))
    (prime : (m+j+d+q*x)*P = m*R) :
    d*(s+x+j)*(2*m+j+d+q*x)*(m*P) = m^2*(s+x) := by
  linear_combination m^2*(s+x)*exit - d*m^2*stall + d*m*(s+x+j)*prime

/-- Sharp comparison of two exchange rates. X and Y are expected
completion counts as characterised by interval_output. -/
theorem exchange_improves_iff {d m j s q x y X Y : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hj : 0 ≤ j) (hs : 0 < s)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hxy : x < y)
    (slow : d*(s+x+j)*(2*m+j+d+q*x)*X = m^2*(s+x))
    (fast : d*(s+y+j)*(2*m+j+d+q*y)*Y = m^2*(s+y)) :
    X < Y ↔ q*((s+x)*(s+y)+j*s) < j*(2*m+j+d) := by
  have hy := hx.trans hxy.le
  let A := (s+x+j)*(2*m+j+d+q*x)
  let B := (s+y+j)*(2*m+j+d+q*y)
  have identity : d*A*B*(Y-X) =
      m^2*(y-x)*(j*(2*m+j+d)-q*((s+x)*(s+y)+j*s)) := by
    unfold A B
    linear_combination (s+x+j)*(2*m+j+d+q*x)*fast -
      (s+y+j)*(2*m+j+d+q*y)*slow
  have left : 0 < d*A*B := by unfold A B; positivity
  have right : 0 < m^2*(y-x) := by have := sub_pos.mpr hxy; positivity
  rw [← sub_pos, ← mul_pos_iff_of_pos_left left, identity,
    mul_pos_iff_of_pos_left right, sub_pos]

/-- A paused handover leaves the output count unchanged provided no vacancy,
progress or stall occurs during the pause: `exit` charges the vacancy hazard
only to R, P and J. The incoming partner wins half of the exits. J' and P' are
times spent in ternary encounters entered stalled and primed respectively. -/
theorem paused_output {d m j s q x R P J e P' J' : ℝ}
    (exit : d*(R+P+J) = 1)
    (stall : (s+2*x)*J = j*(R+P) + e*J'/2)
    (prime : (m+j+d+2*x)*P = m*R + (2-q)*e*P'/2)
    (waitingJ : e*J' = 2*x*J) (waitingP : e*P' = 2*x*P) :
    d*(s+x+j)*(2*m+j+d+q*x)*(m*P) = m^2*(s+x) := by
  apply interval_output exit
  · linear_combination stall + waitingJ/2
  · linear_combination prime + (2-q)*waitingP/2

/-- Residence balances with distinct handover rates for working and
stalled states. U is the stall exit rate, V and W include paused time,
B is the sum of the two progress rates and the stall and vacancy rates. -/
theorem renewal_clock {U V W B q x j m R P J T : ℝ}
    (clock : V*(R+P)+W*J = T)
    (stall : U*J = j*(R+P))
    (prime : (B+q*x)*P = m*(R+P)) :
    (B+q*x)*(U*V+j*W)*(m*P) = m^2*U*T := by
  linear_combination m^2*U*clock - m^2*W*stall + m*(U*V+j*W)*prime

/-- Compared with no renewal, per unit of occupied time, the gain from
resolving stalls must pay for both the pauses on working sites and lost
partial work. -/
theorem renewal_rate_iff {B s j r z x q t m X Y : ℝ}
    (hb : 0 < B) (hs : 0 < s) (hj : 0 ≤ j) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hq : 0 ≤ q) (ht : 0 ≤ t) (hm : 0 < m)
    (base : B*(s+j)*X = m^2*s)
    (renew : (B+q*x)*((s+r*z)*(1+t*x)+j*(1+t*z))*Y = m^2*(s+r*z)) :
    X < Y ↔ s*x*(t*B*(s+r*z)+q*((s+r*z)*(1+t*x)+j*(1+t*z))) <
      B*j*z*(r-s*t) := by
  let D := (s+r*z)*(1+t*x)+j*(1+t*z)
  have left : 0 < B*(s+j)*((B+q*x)*D) := by unfold D; positivity
  have identity : B*(s+j)*((B+q*x)*D)*(Y-X) =
      m^2*(B*j*z*(r-s*t)-s*x*(t*B*(s+r*z)+q*D)) := by
    unfold D
    linear_combination B*(s+j)*renew -
      (B+q*x)*((s+r*z)*(1+t*x)+j*(1+t*z))*base
  rw [← sub_pos, ← mul_pos_iff_of_pos_left left, identity,
    mul_pos_iff_of_pos_left (pow_pos hm 2), sub_pos]

/-- With perfect targeting, replacing stalled units at any rate z > 0 beats
no replacement precisely when the chance r of clearing the stall exceeds
s*t, the stall's own exit rate times the mean pause. -/
theorem selective_renewal_iff {B s j r z t m X Y : ℝ}
    (hb : 0 < B) (hs : 0 < s) (hj : 0 < j) (hr : 0 ≤ r)
    (hz : 0 < z) (ht : 0 ≤ t) (hm : 0 < m)
    (base : B*(s+j)*X = m^2*s)
    (renew : B*(s+r*z+j*(1+t*z))*Y = m^2*(s+r*z)) :
    X < Y ↔ s*t < r := by
  have h := renewal_rate_iff (x := 0) (q := 0) hb hs hj.le hr hz.le
    le_rfl le_rfl ht hm base (Y := Y) (by simpa using renew)
  simpa only [mul_zero, zero_mul, mul_pos_iff_of_pos_left
    (show 0 < B*j*z by positivity), sub_pos] using h

/-- At matched mean handovers per active time k, the pause factor
is common. U denotes the exit rate from the stalled state. -/
theorem matched_clock {U x z j k t : ℝ}
    (budget : x*U+z*j = k*(U+j)) :
    U*(1+t*x)+j*(1+t*z) = (U+j)*(1+t*k) := by
  linear_combination t*budget

/-- The displayed allocation balances the budget. Its use as a rate
requires k*(s+j) ≥ 0 in addition to the positive denominator. -/
theorem selective_budget {s r j k : ℝ} (cap : r*k < j) :
    let z := k*(s+j)/(j-r*k)
    0*(s+r*z)+z*j = k*(s+r*z+j) := by
  dsimp
  have h := div_mul_cancel₀ (k*(s+j)) (sub_pos.mpr cap).ne'
  linear_combination h

/-- At common pause factor H, raising stall clearance while reducing
unnecessary exchanges strictly improves the rate when stalls occur. -/
theorem targeting_gain {B H U V q x y j m X Y : ℝ}
    (hb : 0 < B) (hh : 0 < H) (hu : 0 < U) (hv : U < V)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hxy : y ≤ x) (hj : 0 < j) (hm : 0 < m)
    (low : (B+q*x)*((U+j)*H)*X = m^2*U)
    (high : (B+q*y)*((V+j)*H)*Y = m^2*V) :
    X < Y := by
  have hx := hy.trans hxy
  have hV := hu.trans hv
  have left : 0 < (B+q*x)*((U+j)*H)*((B+q*y)*((V+j)*H)) := by positivity
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left left).mp
  have identity : (B+q*x)*((U+j)*H)*((B+q*y)*((V+j)*H))*(Y-X) =
      m^2*H*((B+q*y)*j*(V-U)+q*(x-y)*V*(U+j)) := by
    linear_combination (B+q*x)*((U+j)*H)*high - (B+q*y)*((V+j)*H)*low
  rw [identity]
  have hd := sub_pos.mpr hv
  have he := sub_nonneg.mpr hxy
  positivity

/-- A failed encounter may return. Index outcomes by the attempt
of first success. The next attempt must come from the failed mass.
No independence, common waiting time or constant return rate needed. -/
theorem retry_budget {I : Type} [Fintype I] (attempt win back : I → ℝ)
    {p r start : ℝ} (hp : 0 ≤ p) (hr : r ≤ 1)
    (bound : ∀ i, win i ≤ p*attempt i)
    (returning : ∀ i, back i ≤ r*(attempt i-win i))
    (balance : ∑ i, attempt i ≤ start + ∑ i, back i) :
    (1-r+p*r)*(∑ i, win i) ≤ p*start := by
  have hw : ∑ i, win i ≤ p*(∑ i, attempt i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bound i
  have hb : ∑ i, back i ≤ r*((∑ i, attempt i)-(∑ i, win i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => returning i
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left (balance.trans (add_le_add_right hb start)) hp]

/-- Removing the return channel caps the fast fraction at the
per-encounter success probability even with complete initial loading. -/
theorem single_attempt_bound {p start win : ℝ} (hp : 0 ≤ p)
    (loaded : start ≤ 1) (once : win ≤ p*start) : win ≤ p := by
  exact once.trans (mul_le_of_le_one_right hp loaded)

/-- Arithmetic if 28/69 were the population recovery probability and 3/10 a
true ceiling on each attempt. The source of both numbers is not recorded. -/
theorem retry_sensitivity {I : Type} [Fintype I] (attempt win back : I → ℝ)
    {r : ℝ} (hr : r ≤ 1)
    (bound : ∀ i, win i ≤ 3/10*attempt i)
    (returning : ∀ i, back i ≤ r*(attempt i-win i))
    (balance : ∑ i, attempt i ≤ 1 + ∑ i, back i)
    (target : ∑ i, win i = 28/69) : 73/196 ≤ r := by
  have h := retry_budget attempt win back (by norm_num : (0:ℝ) ≤ 3/10)
    hr bound returning balance
  rw [target] at h
  linarith

/-- Partition still-unrecovered mass by any finite hidden state at
each tick. Transfer and retries may rearrange this mass arbitrarily.
The probability reading requires nonnegative masses, hits and p. -/
theorem retry_deadline {I : Type} [Fintype I] (mass hit : ℕ → I → ℝ)
    {p : ℝ} (hp : p ≤ 1) (initial : ∑ i, mass 0 i = 1)
    (cap : ∀ t i, hit t i ≤ p * mass t i)
    (flow : ∀ t, ∑ i, mass (t+1) i = (∑ i, mass t i) - ∑ i, hit t i)
    (n : ℕ) : 1 - ∑ i, mass n i ≤ 1 - (1-p)^n := by
  suffices h : (1-p)^n ≤ ∑ i, mass n i from sub_le_sub_left h _
  induction n with
  | zero => rw [pow_zero, initial]
  | succ n ih =>
    have bound : ∑ i, hit n i ≤ p * ∑ i, mass n i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => cap n i
    rw [flow, pow_succ]
    linarith only [bound, mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp)]

/-- First contact limits the time available for recovery. U bounds
the never-contacted mass from below at tick boundaries. Allow contact
at the start of each tick, so new arrivals get the entire tick.
B is the survival curve of the fastest eligible population. -/
theorem contact_deadline {I : Type} [Fintype I]
    (mass hit : ℕ → I → ℝ) (U B : ℕ → ℝ) {p : ℝ}
    (unonneg : ∀ t, 0 ≤ U t) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (initial : ∑ i, mass 0 i = 1) (b0 : B 0 = 1)
    (budget : ∀ t, (∑ i, hit t i) ≤ p*((∑ i, mass t i)-U (t+1)))
    (flow : ∀ t, ∑ i, mass (t+1) i = (∑ i, mass t i) - ∑ i, hit t i)
    (fast : ∀ t, B (t+1) = (1-p)*B t + p*U (t+1))
    (n : ℕ) : 1 - ∑ i, mass n i ≤ 1 - B n ∧ (1-p)^n ≤ B n
    := by
  have h : B n ≤ ∑ i, mass n i ∧ (1-p)^n ≤ B n := by
    induction n with
    | zero => simp [initial, b0]
    | succ n ih =>
      rw [fast, flow, pow_succ]
      constructor
      · linarith only [budget n, mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr hp1)]
      · linarith only [mul_nonneg hp (unonneg (n+1)),
          mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr hp1)]
  exact ⟨sub_le_sub_left h.1 _, h.2⟩

/-- At each length n partition the next productive events by hidden
state. A cap terminates the filament. Waiting times and silent changes
of state do not enter the partition. The biological reading assumes
nonnegative masses and eventual elongation or capping at each length. -/
theorem matched_length_tail {I : Type} [Fintype I]
    (grow stop : ℕ → I → ℝ) (alive : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (initial : alive 0 = 1)
    (resolve : ∀ n, alive n = ∑ i, (grow n i + stop n i))
    (advance : ∀ n, alive (n+1) = ∑ i, grow n i)
    (matched : ∀ n i, grow n i = m * stop n i)
    (n : ℕ) : alive n = (m/(1+m))^n := by
  have pos : 0 < 1+m := by positivity
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    have ratio : ∑ i, grow n i = m * ∑ i, stop n i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => matched n i
    have total := resolve n
    rw [Finset.sum_add_distrib] at total
    rw [advance, pow_succ, ← ih, ← mul_div_assoc, eq_div_iff pos.ne']
    linear_combination ratio - m*total

/-- Two equally weighted geometric populations with mean parameters
a and b have a smaller chance of even one addition than a homogeneous
population at their arithmetic mean whenever a and b differ. -/
theorem mixed_first_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b)
    {x y z : ℝ} (left : (1+a)*x = a) (right : (1+b)*y = b)
    (pooled : (2+a+b)*z = a+b) : x+y < 2*z := by
  have identity : (1+a)*(1+b)*(2+a+b)*(2*z-(x+y)) = (a-b)^2 := by
    linear_combination 2*(1+a)*(1+b)*pooled -
      (1+b)*(2+a+b)*left - (1+a)*(2+a+b)*right
  have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  rw [← identity] at pos
  exact sub_pos.mp (pos_of_mul_pos_right pos (by positivity))

section Adaptive
variable {X S A : Type} [Fintype X] [Fintype S]

/-- Expected score of a finite record, newest observation first.
The environment chooses its next action from the record so far.
For a probabilistic interpretation K must be row stochastic. -/
noncomputable def recordScore (read : X → S) (K : A → X → X → ℝ)
    (choose : List S → A) (score : List S → ℝ) : ℕ → List S → X → ℝ
  | 0, history, x => score (read x :: history)
  | n+1, history, x =>
    ∑ y, K (choose (read x :: history)) x y *
      recordScore read K choose score n (read x :: history) y

/-- Exact criterion for replacement by a visible response model from every
starting microstate, under all finite feedback protocols, including tests of
entire trajectories. -/
theorem adaptive_record_iff (read : X → S) (K : A → X → X → ℝ)
    (M : A → S → S → ℝ) :
    (∀ (choose : List S → A) (score : List S → ℝ) n history x,
      recordScore read K choose score n history x =
      recordScore id M choose score n history (read x)) ↔
    (∀ a x (f : S → ℝ), ∑ y, K a x y * f (read y) =
      ∑ s, M a (read x) s * f s) := by
  constructor
  · intro h a x f
    simpa [recordScore] using h (fun _ => a) (fun l => f (l.headD (read x))) 1 [] x
  · intro h choose score n
    induction n with
    | zero => intro history x; rfl
    | succ n ih =>
      intro history x
      simp only [recordScore, ih, id_eq]
      exact h _ _ (recordScore id M choose score n (read x :: history))

/-- Silent rearrangements before a registration. If each internal
state routes its exit mass to the same visible law, the total exit law
is independent of the number and order of hidden visits. -/
theorem silent_exit {entry v leave : I → ℝ} {Q : I → I → ℝ}
    (vis : Visits entry v Q) (initial : ∑ i, entry i = 1)
    (row : ∀ i, leave i + ∑ j, Q i j = 1)
    (exit : I → X → ℝ) (read : X → S) (target : S → ℝ)
    (route : ∀ i (f : S → ℝ), ∑ y, exit i y * f (read y) =
      leave i * ∑ s, target s * f s) (f : S → ℝ) :
    ∑ y, (∑ i, v i * exit i y) * f (read y) = ∑ s, target s * f s := by
  have step : FirstStep leave (fun _ => 0) (fun _ => 1) Q 0 := by
    intro i
    simpa using (row i).symm
  have norm : ∑ i, v i * leave i = 1 := by
    simpa [initial] using (eliminate_hidden vis step).symm
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, route]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, norm, one_mul]

/-- Combine silent processing with feedback. Each action and starting
microstate may have its own internal transition graph and exit clock. -/
theorem adaptive_silent_record (read : X → S) (M : A → S → S → ℝ)
    (entry visits leave : A → X → I → ℝ) (Q : A → X → I → I → ℝ)
    (exit : A → X → I → X → ℝ)
    (vis : ∀ a x, Visits (entry a x) (visits a x) (Q a x))
    (initial : ∀ a x, ∑ i, entry a x i = 1)
    (row : ∀ a x i, leave a x i + ∑ j, Q a x i j = 1)
    (route : ∀ a x i (f : S → ℝ), ∑ y, exit a x i y * f (read y) =
      leave a x i * ∑ s, M a (read x) s * f s)
    (choose : List S → A) (score : List S → ℝ) (n : ℕ) (history : List S) (x : X) :
    recordScore read (fun a z y => ∑ i, visits a z i * exit a z i y)
        choose score n history x =
      recordScore id M choose score n history (read x) := by
  apply (adaptive_record_iff read _ M).mpr _ choose score n history x
  intro a z
  exact silent_exit (vis a z) (initial a z) (row a z) (exit a z) read
    (M a (read z)) (route a z)

theorem record_unit (M : A → S → S → ℝ)
    (nonneg : ∀ a s t, 0 ≤ M a s t) (rows : ∀ a s, ∑ t, M a s t = 1)
    (choose : List S → A) (score : List S → ℝ)
    (unit : ∀ l, 0 ≤ score l ∧ score l ≤ 1)
    (n : ℕ) (history : List S) (s : S) :
    0 ≤ recordScore id M choose score n history s ∧
    recordScore id M choose score n history s ≤ 1 := by
  induction n generalizing history s with
  | zero => exact unit _
  | succ n ih =>
    simp only [recordScore, id_eq]
    constructor
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (nonneg _ _ _) (ih _ _).1
    · apply le_trans _ (rows (choose (s :: history)) s).le
      exact Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (nonneg _ _ _) (ih _ _).2

/-- The cost of a response error plus expected remaining damage is
bounded by the current damage budget. This permits large local errors
if the system quickly repairs them. V may depend on the horizon. -/
theorem adaptive_repair (read : X → S) (K : A → X → X → ℝ)
    (M : A → S → S → ℝ) (V : ℕ → X → ℝ)
    (kn : ∀ a x y, 0 ≤ K a x y)
    (mn : ∀ a s t, 0 ≤ M a s t) (rows : ∀ a s, ∑ t, M a s t = 1)
    (base : ∀ x, 0 ≤ V 0 x)
    (budget : ∀ n a x (f : S → ℝ), (∀ s, 0 ≤ f s ∧ f s ≤ 1) →
      |(∑ y, K a x y * f (read y)) - ∑ s, M a (read x) s * f s| +
        (∑ y, K a x y * V n y) ≤ V (n+1) x)
    (choose : List S → A) (score : List S → ℝ)
    (unit : ∀ l, 0 ≤ score l ∧ score l ≤ 1)
    (n : ℕ) (history : List S) (x : X) :
    |recordScore read K choose score n history x -
      recordScore id M choose score n history (read x)| ≤ V n x := by
  induction n generalizing history x with
  | zero => simpa [recordScore] using base x
  | succ n ih =>
    let l := read x :: history
    let a := choose l
    let f := recordScore id M choose score n l
    let g := recordScore read K choose score n l
    have h := budget n a x f (record_unit M mn rows choose score unit n l)
    have error : |(∑ y, K a x y * g y) - ∑ y, K a x y * f (read y)| ≤
        ∑ y, K a x y * V n y := by
      rw [← Finset.sum_sub_distrib]
      apply abs_le.mpr
      constructor
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro y _
        rw [← mul_sub, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (ih l y)).1 (kn _ _ _)
      · apply Finset.sum_le_sum
        intro y _
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (ih l y)).2 (kn _ _ _)
    simp only [recordScore, id_eq]
    apply le_trans (abs_sub_le _ (∑ y, K a x y * f (read y)) _)
    rw [add_comm]
    exact le_trans (add_le_add le_rfl error) h

/-- For a binary reader, the absolute difference in closed
probabilities bounds the discrepancy of every unit-valued test. -/
theorem binary_score_error {c d f g : ℝ} (hf : 0 ≤ f ∧ f ≤ 1)
    (hg : 0 ≤ g ∧ g ≤ 1) :
    |c*f + (1-c)*g - (d*f + (1-d)*g)| ≤ |c-d| := by
  rw [show c*f + (1-c)*g - (d*f + (1-d)*g) = (c-d)*(f-g) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

end Adaptive

/-- At a fixed dose, c,t,v are stationary closed, open-occupied and
vacant probabilities. The closing rates are h and h+δ. Moving flux
between the two open states does not change this balance. -/
theorem closure_bias {c t v h δ r c₀ : ℝ} (mass : c+t+v = 1)
    (balance : c*r = t*h + v*(h+δ)) (reference : (h+r)*c₀ = h) :
    (h+r)*(c-c₀) = δ*v := by
  linear_combination balance + h*mass - reference

/-- With the direct loss rate d fixed and δ > 0, keeping excess closure
within ε forces the current J along C → N → T → C to be at least
d*c₀ - ((h+δ)*(h+r)-δ*d)*ε/δ. For δ < 0 the inequality bounds J from above. -/
theorem refill_floor {c t v h δ r c₀ d J ε : ℝ} (mass : c+t+v = 1)
    (balance : c*r = t*h + v*(h+δ)) (reference : (h+r)*c₀ = h)
    (current : J = c*d - v*(h+δ))
    (positive : 0 ≤ (h+δ)*(h+r)-δ*d) (tolerance : c-c₀ ≤ ε) :
    δ*d*c₀ - ((h+δ)*(h+r)-δ*d)*ε ≤ δ*J := by
  have exactCost : δ*J = δ*d*c₀ - ((h+δ)*(h+r)-δ*d)*(c-c₀) := by
    linear_combination δ*current + (h+δ)*(closure_bias mass balance reference)
  rw [exactCost]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left tolerance positive) _

/-- Keep the total opening rate r and both closing hazards, and choose the
entry rate d' into the vacant state so that the vacant edge balances.
Balance at C then makes the occupied edge balance too. -/
theorem balanced_split {c t v h δ r d' : ℝ}
    (balance : c*r = t*h + v*(h+δ)) (vacant : c*d' = v*(h+δ)) :
    c*(r-d') = t*h := by
  linear_combination balance - vacant

/-- An algebraic identity for the specified two-step expression G.
For a stationary continuous-time chain the application sets G to c
times the CC entry of the squared generator. The derivative
interpretation is external to the identity. -/
theorem curvature_current {c t v h δ r d J G : ℝ}
    (mass : c+t+v = 1) (balance : c*r = t*h + v*(h+δ))
    (current : J = c*d - v*(h+δ))
    (paths : G = c*(r*r+(r-d)*h+d*(h+δ))) :
    G - c*r*(r+h) - (h+δ)*((h+r)*c-h) = δ*J := by
  linear_combination paths - δ*current - (h+δ)*(balance + h*mass)

section Binary
variable [DecidableEq I]

/-- Weight of a word given its initial state. This is a probability for stochastic K.
True means that a single distinguished microstate is present. -/
noncomputable def binaryWord (K : I → I → ℝ) (c : I) : List Bool → I → ℝ
  | [], _ => 1
  | b :: w, x =>
    if decide (x = c) = b then ∑ y, K x y * binaryWord K c w y else 0

/-- Ignore the current symbol, retaining the transition to the next. -/
theorem skip_symbol (K : I → I → ℝ) (c : I) (w : List Bool) (p : I → ℝ) :
    (∑ i, p i * binaryWord K c (false :: w) i) +
    (∑ i, p i * binaryWord K c (true :: w) i) =
    ∑ j, (∑ i, p i * K i j) * binaryWord K c w j := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [← Finset.sum_add_distrib, Finset.sum_comm (f := fun j i =>
    p i * (K i j * binaryWord K c w j))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = c <;> simp [binaryWord, h, Finset.mul_sum]

/-- One visible symbol resolves the hidden state, so the future
after that observation starts from a known row. -/
theorem hit_symbol (K : I → I → ℝ) (c : I) (w : List Bool) (p : I → ℝ) :
    (∑ i, p i * binaryWord K c (true :: w) i) =
      p c * ∑ j, K c j * binaryWord K c w j := by
  rw [Finset.sum_eq_single c]
  · simp [binaryWord]
  · intro i _ h
    simp [binaryWord, h]
  · simp

/-- Families of distributions indexed by an arbitrary set of starts.
The family includes the row after a hit and is closed under one
unobserved step. Agreement on the single-state mass for these starts
suffices for agreement on all binary histories. -/
theorem binary_family {D : Type} (K L : I → I → ℝ) (c : I)
    (P R : D → I → ℝ) (next : D → D) (reset : D)
    (startK : P reset = K c) (startL : R reset = L c)
    (stepK : ∀ d j, ∑ i, P d i * K i j = P (next d) j)
    (stepL : ∀ d j, ∑ i, R d i * L i j = R (next d) j)
    (mass : ∀ d, ∑ i, P d i = ∑ i, R d i)
    (one : ∀ d, P d c = R d c) (w : List Bool) (d : D) :
    ∑ i, P d i * binaryWord K c w i = ∑ i, R d i * binaryWord L c w i := by
  induction w generalizing d with
  | nil => simpa [binaryWord] using mass d
  | cons b w ih =>
    have hit : (∑ i, P d i * binaryWord K c (true :: w) i) =
        ∑ i, R d i * binaryWord L c (true :: w) i := by
      rw [hit_symbol, hit_symbol, one, ← startK, ← startL, ih]
    cases b with
    | true => exact hit
    | false =>
      have a := skip_symbol K c w (P d)
      have b := skip_symbol L c w (R d)
      simp only [stepK] at a
      simp only [stepL] at b
      exact add_right_cancel (a.trans ((ih (next d)).trans (b.symm.trans
        (congrArg (_ + ·) hit.symm))))

end Binary

section Reversal
/-- Transition over n+1 sampling intervals. -/
noncomputable def lag (K : I → I → ℝ) : ℕ → I → I → ℝ
  | 0 => K
  | n+1 => fun i j => ∑ u, lag K n i u * K u j

theorem lag_first (K : I → I → ℝ) (n : ℕ) (i j : I) :
    lag K (n+1) i j = ∑ u, K i u * lag K n u j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [lag]
    simp only [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [lag, Finset.mul_sum, mul_assoc]

theorem lag_reverse (K L : I → I → ℝ) (π : I → ℝ)
    (dual : ∀ i j, π i * K i j = π j * L j i) (n : ℕ) (i j : I) :
    π i * lag K n i j = π j * lag L n j i := by
  induction n generalizing i j with
  | zero => exact dual i j
  | succ n ih =>
    rw [lag, lag_first L, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← mul_assoc, ih, mul_right_comm, dual, mul_assoc]

theorem lag_mass (K : I → I → ℝ) (rows : ∀ i, ∑ j, K i j = 1)
    (n : ℕ) (i : I) : ∑ j, lag K n i j = 1 := by
  induction n with
  | zero => exact rows i
  | succ n ih =>
    simp only [lag]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rows, mul_one, ih]

/-- One stationary state and every possible time since a known hit. -/
noncomputable def starts (K : I → I → ℝ) (π : I → ℝ) (c : I) :
    Option ℕ → I → ℝ
  | none => π
  | some n => lag K n c

theorem starts_next (K : I → I → ℝ) (π : I → ℝ) (c : I)
    (stat : ∀ j, ∑ i, π i * K i j = π j) (d : Option ℕ) (j : I) :
    ∑ i, starts K π c d i * K i j = starts K π c (d.map Nat.succ) j := by
  cases d with
  | none => exact stat j
  | some n => rfl

variable [DecidableEq I]

/-- Dual arrays give equal binary word weights for a singleton label.
For stochastic K and L and a probability vector π this implies that
such records cannot distinguish a stationary chain from its reversal. -/
theorem singleton_reversal (K L : I → I → ℝ) (π : I → ℝ) (c : I)
    (hc : 0 < π c) (krow : ∀ i, ∑ j, K i j = 1) (lrow : ∀ i, ∑ j, L i j = 1)
    (dual : ∀ i j, π i * K i j = π j * L j i) (w : List Bool) :
    ∑ i, π i * binaryWord K c w i = ∑ i, π i * binaryWord L c w i := by
  have sk : ∀ j, ∑ i, π i * K i j = π j := by
    intro j
    simp only [dual, ← Finset.mul_sum, lrow, mul_one]
  have sl : ∀ j, ∑ i, π i * L i j = π j := by
    intro j
    simp only [← dual, ← Finset.mul_sum, krow, mul_one]
  refine binary_family K L c (starts K π c) (starts L π c) (Option.map Nat.succ)
    (some 0) rfl rfl (starts_next K π c sk) (starts_next L π c sl) ?_ ?_ w none
  · intro d
    cases d with
    | none => rfl
    | some n => exact (lag_mass K krow n c).trans (lag_mass L lrow n c).symm
  · intro d
    cases d with
    | none => rfl
    | some n => exact mul_left_cancel₀ hc.ne' (lag_reverse K L π dual n c c)

end Reversal

/-- After a switch the two models start with the same open-state
masses u and w. Under the new stationary weights t and v the edge
currents into C are J and -J. G is the forward minus reversed initial
slope of closed probability. Equal diagonal rates cancel. -/
theorem switch_slope {t v u w J a b G : ℝ}
    (occupied : t*a = J) (vacant : v*b = -J)
    (slope : G = u*a+w*b) :
    t*v*G = J*(u*v-w*t) := by
  linear_combination t*v*slope + u*v*occupied + w*t*vacant

theorem switch_visible {t v u w J a b G : ℝ}
    (occupied : t*a = J) (vacant : v*b = -J)
    (slope : G = u*a+w*b) (flow : J ≠ 0) (mix : u*v ≠ w*t) : G ≠ 0 := by
  have h := switch_slope occupied vacant slope
  intro zero
  rw [zero, mul_zero] at h
  exact mul_ne_zero flow (sub_ne_zero.mpr mix) h.symm

/-- A fraction x of motors is replaced. A fraction a of replacements
follows the post-contraction pattern and the rest follows the target
profile. The two-stage description reduces to a single mixing weight. -/
theorem spatial_repair (x a post target : ℝ) :
    (1-x)*post+x*(a*post+(1-a)*target) =
      (1-x*(1-a))*post+x*(1-a)*target := by ring

/-- Sharp local coverage condition. At most fraction g is lost from
a patch during contraction. q is the effective redistribution fraction.
The weakest allowed patch and maximum loss witness necessity. -/
theorem coverage_iff {q g b m : ℝ} (hq : q ≤ 1) (hg : g ≤ 1) :
    (∀ w post : ℝ, m ≤ w → (1-g)*w ≤ post →
      m ≤ (1-q)*post + q*b) ↔ g*m ≤ q*(b-(1-g)*m) := by
  constructor
  · intro h
    linarith only [h m ((1-g)*m) le_rfl le_rfl]
  · intro bound w post hw hp
    have low := (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hg)).trans hp
    linarith only [bound, mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hq)]

/-- Any sequence of internal redistributions obeying the patch loss
limit and the displayed local compensation inequality preserves
every patch floor, including a nonuniform target. -/
theorem persistent_coverage {P : Type} (w post : ℕ → P → ℝ)
    (x a g : ℕ → P → ℝ) (b m : P → ℝ)
    (init : ∀ i, m i ≤ w 0 i)
    (rates : ∀ n i, x n i*(1-a n i) ≤ 1 ∧ g n i ≤ 1)
    (loss : ∀ n i, (1-g n i)*w n i ≤ post n i)
    (renew : ∀ n i, w (n+1) i = (1-x n i)*post n i +
      x n i*(a n i*post n i+(1-a n i)*b i))
    (safe : ∀ n i, g n i*m i ≤ x n i*(1-a n i)*(b i-(1-g n i)*m i))
    (n : ℕ) (i : P) : m i ≤ w n i := by
  induction n with
  | zero => exact init i
  | succ n ih =>
    rw [renew, spatial_repair]
    exact (coverage_iff (rates n i).1 (rates n i).2).mpr (safe n i)
      _ _ ih (loss n i)

/-- Dual certificate for mass transport. V k i bounds the contribution
of one unit at i to a chosen final readout k rounds later. The realised
kernel may change with time and depend on the full preceding history. -/
theorem transport_bound (w V : ℕ → I → ℝ) (K : ℕ → I → I → ℝ)
    (nonneg : ∀ n i, 0 ≤ w n i)
    (move : ∀ n j, w (n+1) j = ∑ i, w n i * K n i j)
    (dual : ∀ t k i, V (k+1) i ≤ ∑ j, K t i j * V k j)
    (t k : ℕ) : ∑ i, w t i * V k i ≤ ∑ j, w (t+k) j * V 0 j := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ ∑ i, w t i * ∑ j, K t i j * V k j :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (dual t k i) (nonneg t i)
      _ = ∑ j, w (t+1) j * V k j := by
        simp only [move, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ _ := by simpa [Nat.add_assoc, Nat.add_comm 1] using ih (t+1)

/-- If the certificate V is valid for the kernel at every time t and V k is
at least b at every site, the readout is at least M*b at every time from
round k on, whenever total mass is conserved. -/
theorem rolling_floor (w V : ℕ → I → ℝ) (K : ℕ → I → I → ℝ)
    (nonneg : ∀ n i, 0 ≤ w n i)
    (move : ∀ n j, w (n+1) j = ∑ i, w n i * K n i j)
    (dual : ∀ t k i, V (k+1) i ≤ ∑ j, K t i j * V k j)
    {M b : ℝ} (mass : ∀ t, ∑ i, w t i = M)
    (k : ℕ) (floorAt : ∀ i, b ≤ V k i) (t : ℕ) :
    M*b ≤ ∑ j, w (t+k) j * V 0 j := by
  apply le_trans _ (transport_bound w V K nonneg move dual t k)
  rw [← mass t, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (floorAt i) (nonneg t i)

/-- A quantity that loses the fraction g of itself each round is
w 0 * (1-g)^n after n rounds. Intended reading, not formalised here: w is
the mass of one alternating parity class on an even ring where each mixing
step moves all mass to neighbours and a fraction g of w is redirected. -/
theorem parity_drain (w : ℕ → ℝ) (g : ℝ)
    (step : ∀ n, w (n+1) = w n - g*w n) (n : ℕ) :
    w n = w 0 * (1-g)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, pow_succ]; ring

/-- A partial group receives a subset of the available destinations.
Its score can fall short of a reference score avg per member only by the
sum of the positive individual shortfalls. -/
theorem ticket_shortfall (value : I → ℝ) (used : Finset I) (avg : ℝ) :
    (∑ _i ∈ used, avg) ≤ (∑ i ∈ used, value i) +
      ∑ i, max 0 (avg-value i) := by
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ used, max 0 (avg-value i) :=
      Finset.sum_le_sum fun i _ => le_max_right _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => le_max_left _ _

/-- Charge one local rounding allowance per round, in the units of
that round's backward scores. No independence assumption is used. -/
theorem rounded_window (w V : ℕ → I → ℝ) (cost : ℕ → ℝ)
    (step : ∀ t k, ∑ i, w t i * V (k+1) i ≤
      (∑ i, w (t+1) i * V k i) + cost k) (t k : ℕ) :
    ∑ i, w t i * V k i ≤ (∑ i, w (t+k) i * V 0 i) +
      ∑ j ∈ Finset.range k, cost j := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    apply le_trans (step t k)
    apply add_le_add_left
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih (t+1)

/-- Lower bound on a product. Under conditional independence this
product represents the chance that every motor misses the patch. -/
theorem finite_miss (avoid : I → ℝ) (lo : ∀ i, 1/2 ≤ avoid i) :
    (1/2 : ℝ)^Fintype.card I ≤ ∏ i, avoid i := by
  suffices aux : ∀ s : Finset I, (1/2 : ℝ)^s.card ≤ ∏ i ∈ s, avoid i from
    aux Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    exact mul_le_mul (lo i) ih (by positivity) (by linarith [lo i])

/-- The risk can depend on the entire past, provided every surviving
history retains a uniform conditional chance of failure. -/
theorem finite_survival {risk : ℝ} (hr : risk ≤ 1) (alive : ℕ → ℝ)
    (initial : alive 0 = 1)
    (loss : ∀ n, risk*alive n ≤ alive n - alive (n+1)) (n : ℕ) :
    alive n ≤ (1-risk)^n := by
  induction n with
  | zero => rw [initial, pow_zero]
  | succ n ih =>
    rw [pow_succ]
    linarith only [loss n, mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hr)]

/-- Two crossing-time bins, two conditions. Unknown per-condition
normalisation and shared bin-specific detection cancel from the sign
of the cross-product difference, even when other bins are omitted. -/
theorem crossing_order {a b c d u v f g : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hg : 0 < g) :
    (u*f*a)*(v*g*d) > (u*g*b)*(v*f*c) ↔ a*d > b*c := by
  have h : 0 < u*v*f*g := by positivity
  rw [show u*f*a*(v*g*d) = u*v*f*g*(a*d) by ring,
      show u*g*b*(v*f*c) = u*v*f*g*(b*c) by ring]
  exact mul_lt_mul_iff_right₀ h

/-- If the underlying bin proportions are unchanged, a cross-product
ratio above k requires at least that much differential detection bias.
The row scalings include all conditioning on completed tracks. -/
theorem crossing_bias_needed {a b c d u v f g i j k : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (hc : 0 < c)
    (same : a*d = b*c)
    (observed : k*((u*g*b)*(v*i*c)) < (u*f*a)*(v*j*d)) :
    k*(g*i) < f*j := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ u*v*(b*c) by positivity)
  calc
    _ = k*((u*g*b)*(v*i*c)) := by ring
    _ < _ := observed
    _ = u*v*(b*c)*(f*j) := by rw [← same]; ring

/-- Arithmetic on four lengths in pixels, read off a figure whose source is
not recorded. Only the adverse endpoints of the four uncertainty intervals
are needed. -/
theorem crossing_figure_margin {a b c d : ℝ}
    (ha : 230 ≤ a) (hb : b ≤ 116) (hc : c ≤ 181) (hd : 133.5 ≤ d)
    (hc0 : 0 ≤ c) :
    1.46*(b*c) < a*d := by
  have upper := mul_le_mul hb hc hc0 (by norm_num : (0:ℝ) ≤ 116)
  have lower := mul_le_mul ha hd (by norm_num : (0:ℝ) ≤ 133.5)
    (show 0 ≤ a by linarith)
  linarith only [upper, lower]

/-- Two noisy positions bound the total time without output if a
separate speed ceiling holds during active periods. The bound allows
arbitrarily many interruptions at arbitrary times. -/
theorem fork_pause_bound {a b x y err duration idle speed : ℝ}
    (hs : 0 < speed) (left : x ≤ a+err) (right : b-err ≤ y)
    (work : y-x ≤ speed*(duration-idle)) :
    idle ≤ duration-(b-a-2*err)/speed := by
  rw [le_sub_comm, div_le_iff₀ hs]
  linarith

/-- Every strictly shorter pause is compatible with fixed positive
net progress if active speed may vary without an upper bound. -/
theorem fork_pause_possible {distance duration idle : ℝ}
    (hd : 0 < distance) (hi : 0 ≤ idle) (ht : idle < duration) :
    ∃ active speed : ℝ, 0 < active ∧ active ≤ duration ∧ 0 < speed ∧
      idle + active = duration ∧ speed*active = distance := by
  have ha := sub_pos.mpr ht
  exact ⟨duration-idle, distance/(duration-idle), ha, by linarith,
    div_pos hd ha, by linarith, div_mul_cancel₀ _ ha.ne'⟩

/-- Unblocked minus blocked function. Each reading has error at most e.
A shared vertical offset cancels even if it varies between groups. -/
theorem synthesis_gap_error {a b x y offset e : ℝ}
    (ha : |a - (x + offset)| ≤ e) (hb : |b - (y + offset)| ≤ e) :
    |(a-b) - (x-y)| ≤ 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Contrast the synthesis gaps in two backgrounds, then subtract
the same contrast under ordinary light. Inputs are the four observed
gaps and their true values. Errors need not be independent. -/
theorem stress_contrast_error {a b c d A B C D e : ℝ}
    (ha : |a-A| ≤ 2*e) (hb : |b-B| ≤ 2*e)
    (hc : |c-C| ≤ 2*e) (hd : |d-D| ≤ 2*e) :
    |((a-b)-(c-d))-((A-B)-(C-D))| ≤ 8*e := by
  rw [abs_le] at *
  constructor <;> linarith

/-- A lower bound on the replacement contribution given a
budget on competing contributions to the observed interaction. -/
theorem repair_contrast_floor {obs actual repair other e budget : ℝ}
    (reading : |obs-actual| ≤ 8*e) (split : actual = repair+other)
    (limit : other ≤ budget) :
    obs-8*e-budget ≤ repair := by
  rw [abs_le] at reading
  linarith

end DisorderedExchange

#print axioms DisorderedExchange.eliminate_hidden
#print axioms DisorderedExchange.residence_balance
#print axioms DisorderedExchange.faster_iff
#print axioms DisorderedExchange.network_threshold
#print axioms DisorderedExchange.concentration_effect
#print axioms DisorderedExchange.matched_exit_rates
#print axioms DisorderedExchange.mixing_threshold
#print axioms DisorderedExchange.same_record
#print axioms DisorderedExchange.reported_margin
#print axioms DisorderedExchange.observed_dwell
#print axioms DisorderedExchange.occupied_turnover
#print axioms DisorderedExchange.opposite_clocks
#print axioms DisorderedExchange.fallible_handoff
#print axioms DisorderedExchange.overlap_required
#print axioms DisorderedExchange.transfer_capacity
#print axioms DisorderedExchange.pooled_generator
#print axioms DisorderedExchange.same_total_distinct_role
#print axioms DisorderedExchange.low_survival
#print axioms DisorderedExchange.recovery_count
#print axioms DisorderedExchange.recovery_order
#print axioms DisorderedExchange.first_vacancy
#print axioms DisorderedExchange.paired_readout
#print axioms DisorderedExchange.interval_output
#print axioms DisorderedExchange.exchange_improves_iff
#print axioms DisorderedExchange.paused_output
#print axioms DisorderedExchange.renewal_clock
#print axioms DisorderedExchange.renewal_rate_iff
#print axioms DisorderedExchange.selective_renewal_iff
#print axioms DisorderedExchange.matched_clock
#print axioms DisorderedExchange.selective_budget
#print axioms DisorderedExchange.targeting_gain
#print axioms DisorderedExchange.retry_budget
#print axioms DisorderedExchange.single_attempt_bound
#print axioms DisorderedExchange.retry_sensitivity
#print axioms DisorderedExchange.retry_deadline
#print axioms DisorderedExchange.contact_deadline
#print axioms DisorderedExchange.matched_length_tail
#print axioms DisorderedExchange.mixed_first_step
#print axioms DisorderedExchange.adaptive_record_iff
#print axioms DisorderedExchange.silent_exit
#print axioms DisorderedExchange.adaptive_silent_record
#print axioms DisorderedExchange.record_unit
#print axioms DisorderedExchange.adaptive_repair
#print axioms DisorderedExchange.binary_score_error
#print axioms DisorderedExchange.closure_bias
#print axioms DisorderedExchange.refill_floor
#print axioms DisorderedExchange.balanced_split
#print axioms DisorderedExchange.curvature_current
#print axioms DisorderedExchange.skip_symbol
#print axioms DisorderedExchange.hit_symbol
#print axioms DisorderedExchange.binary_family
#print axioms DisorderedExchange.lag_first
#print axioms DisorderedExchange.lag_reverse
#print axioms DisorderedExchange.lag_mass
#print axioms DisorderedExchange.starts_next
#print axioms DisorderedExchange.singleton_reversal
#print axioms DisorderedExchange.switch_slope
#print axioms DisorderedExchange.switch_visible
#print axioms DisorderedExchange.spatial_repair
#print axioms DisorderedExchange.coverage_iff
#print axioms DisorderedExchange.persistent_coverage
#print axioms DisorderedExchange.transport_bound
#print axioms DisorderedExchange.rolling_floor
#print axioms DisorderedExchange.parity_drain
#print axioms DisorderedExchange.ticket_shortfall
#print axioms DisorderedExchange.rounded_window
#print axioms DisorderedExchange.finite_miss
#print axioms DisorderedExchange.finite_survival
#print axioms DisorderedExchange.crossing_order
#print axioms DisorderedExchange.crossing_bias_needed
#print axioms DisorderedExchange.crossing_figure_margin
#print axioms DisorderedExchange.fork_pause_bound
#print axioms DisorderedExchange.fork_pause_possible
#print axioms DisorderedExchange.synthesis_gap_error
#print axioms DisorderedExchange.stress_contrast_error
#print axioms DisorderedExchange.repair_contrast_floor
