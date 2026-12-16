# What does a third copy of a clock record add?

Suppose two oscillators already carry the same readable label. Add a
copy at a third oscillator. Close to alignment, the order of the three
frequencies matters. Putting the copy at the middle frequency gives a
cubic upper bound in elapsed time. If we instead copy to the lowest
frequency, the corresponding geometric bound starts out linear.

This calculation uses the tensor comparison rules from the
[extended Riemann hypothesis proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L889-L904).
It neither assumes nor proves a statement about zeros of a zeta function.

## The observable and the assumptions

A label has $q\ge1$ possible values. In the upstream Lean convention,
$\mathrm{bits}(J)=\log_2 q$ for a finite label type $J$. For example,
a bit already readable at two sites is still the same bit when copied
to a third. The cost here is a **tensor rate**, a mathematical
measure of the resources involved in comparing tensors with indices
at different sites. It does not count fresh information or give heat
in joules. The copying operation appends the readable label as a new
index. It makes no claim about cloning an arbitrary quantum state.

Use three unit complex phases with rates $u<v<w$, initially aligned.
For prime labels $a<b<c$ choose $u=\log a$, $v=\log b$ and $w=\log c$.
At time $t$, put $A=e^{iut}$, $B=e^{ivt}$ and $C=e^{iwt}$.
We make two assumptions.

* A tensor rate $P$ on sites in the complex plane induces the ordinary
  Euclidean distance $d$. The proof quantifies over rates satisfying
  this calibration. It does not construct a physical realization.
* The original tensor $T$ has a decomposition whose label is locally
  readable at both $A$ and $C$, in the sense of the upstream predicate
  [Reads](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Basic.lean#L15-L26).
  Whether those records exist is an input at the time of observation.

The [copy inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/CopyCost.lean#L24-L31)
bounds the additional price by the increase in width times $\log_2 q$.
Width on a pair is its distance. The
[triangle theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Triangle.lean#L109-L115)
bounds the width of three sites by their semiperimeter. Thus

$$
 P(T\text{ with label at }B)-P(T)
 \le D(t)\log_2 q,\qquad
 D(t)=\frac{d(A,B)+d(B,C)-d(A,C)}{2}.
$$

This is an upper bound. The actual rate increase can be smaller.

## Why a cubic power appears

Write $x=v-u$ and $y=w-v$. On the first arc
$0\le t\le 2\pi/(w-u)$ each chord has length twice the sine
of half the corresponding phase gap. The first-order terms cancel.
The exact remainder is

$$
D(t)=4\sin(xt/4)\sin(yt/4)\sin((x+y)t/4)
\le \frac{xy(x+y)}{16}t^3 .
$$

The quotient $D(t)/t^3$ tends to $xy(x+y)/16$ from the right.
The formula for the signed sines is restricted to the first arc.
For later times use the distances. Each chord has length twice the
absolute value of its half-angle sine. Apply this rule to each chord
before adding and subtracting. Taking absolute values of the three
factors in the product need not give the correct answer.

For comparison, start with $B,C$ and copy to $A$. The new geometric
bound per bit is $(d(A,B)+d(A,C)-d(B,C))/2$. Dividing by $t$ and
using $\sin z/z\to1$ gives the right limit $x$. This comparison
follows by hand and has a numerical check below. The Lean block proves
the middle case. The argument uses ordered rates and carries over to
other spectra. Primes supply one choice of rates.

For $a,b,c=2,3,5$ the two coefficients are about $0.0118615$ and
$0.405465$. The [control](../checks/verify_prime_copy.py) computes
the chord lengths directly and checks 7,224 configurations across
56 triples. It also tests coincident sites and a case beyond the first
arc, where omitting the absolute value gives a wrong answer.

| Elapsed time | Middle bound per bit | Outer bound per bit |
|---:|---:|---:|
| 1 | 0.0117060 | 0.3909873 |
| 1/2 | 0.00147781 | 0.2009077 |
| 1/4 | 0.000185183 | 0.1011377 |
| 1/8 | 0.0000231622 | 0.0506546 |

Reversing time conjugates all three phases and preserves every chord.
The theorem `copy_reflected` gives the same upper bound at the
reflected time if the endpoint records are then readable. This
conclusion concerns the bound. The tensor rate itself and the
availability of those records need not be symmetric. A physical
model would need an interaction law and a preparation to say which
labels are readable, when they were copied and how energy moved.

## Reproducing the calculation

Run `python3 checks/verify_prime_copy.py` for the numerical check.
The three source blocks below are a standalone Lean 4.34.1 calculation
for [openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
They stay outside the main Lean 4.36 project. The build uses the
upstream solution modules, including the proof of
[`labelCopyBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Cost.lean#L106-L125).
It makes no changes to the upstream files.

The numerical command also checks that these source blocks match the
versions compiled on Colab. To rebuild them, use a local Git checkout
of the upstream repository containing the pinned commit. The following
commands prepare a new directory and run the independent Lean project.

```sh
work=$(mktemp -d)
python3 checks/verify_prime_copy.py --prepare /path/to/openai-math "$work/placement"
(cd "$work/placement" && lake build CopyRate)
```

The preparation step reads 59 upstream modules with Git. It checks the
SHA-256 digest of all 65 inputs, including the three local modules and
three project files, before writing them. Lake needs access to the
pinned dependencies. The normal numerical check requires only Python.

Input SHA-256 is `ec512aae2f434ddafce8e570e69147f05395b42565fd2cc4b4cecba261c0d509`.

### CopyChords.lean

```lean
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace PrimePlacement

def site (w t : ℝ) : ℂ := Complex.exp (↑(w * t) * Complex.I)

theorem dist_site (u v t : ℝ) :
    dist (site u t) (site v t) = 2 * |Real.sin ((v - u) * t / 2)| := by
  have e : site v t - site u t =
      site u t * (Complex.exp (Complex.I * ↑((v - u) * t)) - 1) := by
    unfold site
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [dist_comm, dist_eq_norm, e, norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  unfold site
  rw [Complex.norm_exp_ofReal_mul_I, one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]

theorem dist_site_arc {u v t : ℝ}
    (h0 : 0 ≤ (v - u) * t) (hpi : (v - u) * t ≤ 2 * Real.pi) :
    dist (site u t) (site v t) = 2 * Real.sin ((v - u) * t / 2) := by
  rw [dist_site, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]

end PrimePlacement

#print axioms PrimePlacement.dist_site
#print axioms PrimePlacement.dist_site_arc
```

### CopyWindow.lean

```lean
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PrimePlacement
open Filter Topology

def defect (x y t : ℝ) : ℝ :=
  Real.sin (x * t / 2) + Real.sin (y * t / 2) - Real.sin ((x + y) * t / 2)

theorem defect_factor (x y t : ℝ) :
    defect x y t = 4 * Real.sin (x*t/4) * Real.sin (y*t/4) *
      Real.sin ((x+y)*t/4) := by
  unfold defect
  rw [show (x+y)*t/2 = 2*(x*t/4) + 2*(y*t/4) by ring,
    show (x+y)*t/4 = x*t/4 + y*t/4 by ring, show x*t/2 = 2*(x*t/4) by ring,
    show y*t/2 = 2*(y*t/4) by ring, Real.sin_add, Real.sin_add]
  simp only [Real.sin_two_mul, Real.cos_two_mul_eq_one_sub]
  ring

theorem defect_cubic_limit (x y : ℝ) :
    Tendsto (fun t : ℝ => defect x y t / t^3) (𝓝[≠] 0)
      (𝓝 (x*y*(x+y)/16)) := by
  let f := fun t : ℝ => x*y*(x+y)/16 * Real.sinc (x*t/4) * Real.sinc (y*t/4) *
    Real.sinc ((x+y)*t/4)
  have hc : Continuous f := by unfold f; fun_prop
  have h : Tendsto f (𝓝[≠] 0) (𝓝 (x*y*(x+y)/16)) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hs (a : ℝ) : Real.sin a = a * Real.sinc a := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.sinc_of_ne_zero ha, mul_div_cancel₀ _ ha]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  unfold f
  rw [defect_factor, hs, hs (y*t/4), hs ((x+y)*t/4)]
  field_simp
  ring

theorem defect_bound {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    defect x y t ≤ x*y*(x+y)/16 * t^3 := by
  refine (le_abs_self _).trans ?_
  rw [defect_factor, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hs (a : ℝ) (ha : 0 ≤ a) : |Real.sin (a*t/4)| ≤ a*t/4 :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  calc
    _ ≤ 4 * (x*t/4) * (y*t/4) * ((x+y)*t/4) := by
      gcongr
      · exact hs x hx
      · exact hs y hy
      · exact hs (x+y) (add_nonneg hx hy)
    _ = _ := by ring

end PrimePlacement

#print axioms PrimePlacement.defect_factor
#print axioms PrimePlacement.defect_cubic_limit
#print axioms PrimePlacement.defect_bound
```

### CopyRate.lean

```lean
import Mathlib.Data.Nat.Prime.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyCost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle
import Mathlib.Tactic.FinCases
import CopyChords
import CopyWindow

/-!
# Copying a readable label to an intermediate phase

The price and copying operation are the ones used in the ERH development.
We assume a rate whose distance on the chosen sites is Euclidean.
There is no hypothesis on zeta zeros.
-/

noncomputable section
namespace PrimePlacement
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice
open scoped Classical
attribute [local instance] labelCopyBound

variable {K X J : Type} [Field K] [Finite X] [Fintype J] [Nonempty J]

theorem width_increment (p : Rates K ℂ) (hd : p.d = dist) (a b c : ℂ) :
    p.width (Sum.elim (fun i : Bool => cond i a c) (fun _ : Unit => b)) -
        p.width (fun i : Bool => cond i a c) ≤
      (dist a b + dist b c - dist a c) / 2 := by
  have eq : Set.range (Sum.elim (fun i : Bool => cond i a c) (fun _ : Unit => b)) =
      Set.range ![a,b,c] := by
    ext z
    constructor
    · rintro ⟨(i|i), rfl⟩
      · cases i
        · exact ⟨2,rfl⟩
        · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact ⟨Sum.inl true,rfl⟩
      · exact ⟨Sum.inr (),rfl⟩
      · exact ⟨Sum.inl false,rfl⟩
  have h : 2 * p.width ![a,b,c] ≤ p.d a b + p.d b c + p.d c a :=
    triangleWidthLaw p ![a,b,c]
  rw [hd, dist_comm c a] at h
  rw [p.width_congr eq, (rates_rules p).width_pair, hd]
  linarith only [h]

theorem copy_between (p : Rates K ℂ) (hd : p.d = dist)
    (L : Layout ℂ X) (f : J → X → K) (u v w t : ℝ)
    (h₁ : 0 ≤ (v-u)*t) (h₂ : 0 ≤ (w-v)*t) (h₃ : (w-u)*t ≤ 2*Real.pi)
    (ha : Reads L f (site u t)) (hc : Reads L f (site w t)) :
    p (stamp L f (fun _ : Unit => site v t)).obj ≤
      p (Raw.of L (∑ j, f j)).obj + defect (v-u) (w-v) t * bits J := by
  let a := fun i : Bool => cond i (site u t) (site w t)
  have read : ∀ i, Reads L f (a i) := by intro i; cases i; exact hc; exact ha
  have h := width_increment p hd (site u t) (site v t) (site w t)
  have e : (w-u)*t = (v-u)*t + (w-v)*t := by ring
  rw [dist_site_arc h₁ (by linarith), dist_site_arc h₂ (by linarith),
    dist_site_arc (show 0 ≤ (w-u)*t by linarith) h₃] at h
  refine (p.copy_cost L f a (fun _ : Unit => site v t) read).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.trans ?_) (bits_nonneg _))
  unfold defect
  rw [show v-u+(w-v) = w-u by ring]
  exact le_of_eq (by ring)

/-- Once the label is readable at the two outer frequencies, appending it at
the intermediate one has a uniform cubic upper bound on the first arc. -/
theorem prime_copy (p : Rates K ℂ) (hd : p.d = dist)
    (L : Layout ℂ X) (f : J → X → K) (a b c : Nat.Primes)
    (hab : a.val < b.val) (hbc : b.val < c.val) {t : ℝ} (ht : 0 ≤ t)
    (arc : (Real.log c.val - Real.log a.val)*t ≤ 2*Real.pi)
    (ha : Reads L f (site (Real.log a.val) t)) (hc : Reads L f (site (Real.log c.val) t)) :
    p (stamp L f (fun _ : Unit => site (Real.log b.val) t)).obj ≤
      p (Raw.of L (∑ j, f j)).obj +
        ((Real.log b.val - Real.log a.val) * (Real.log c.val - Real.log b.val) *
         (Real.log c.val - Real.log a.val) / 16 * t^3) * bits J := by
  have hx : 0 ≤ Real.log b.val - Real.log a.val :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast a.property.pos)
      (by exact_mod_cast (show a.val ≤ b.val from hab.le)))
  have hy : 0 ≤ Real.log c.val - Real.log b.val :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast b.property.pos)
      (by exact_mod_cast (show b.val ≤ c.val from hbc.le)))
  refine (copy_between p hd L f _ _ _ t (mul_nonneg hx ht) (mul_nonneg hy ht) arc ha hc).trans ?_
  have h := defect_bound hx hy ht
  rw [show Real.log b.val - Real.log a.val + (Real.log c.val - Real.log b.val) =
    Real.log c.val - Real.log a.val by ring] at h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (bits_nonneg _))

/-- Holding the two endpoint readability hypotheses at the reflected time,
the same numerical envelope bounds the cost there. The rate itself and
the availability of the records need not be invariant under reflection. -/
theorem copy_reflected (p : Rates K ℂ) (hd : p.d = dist)
    (L : Layout ℂ X) (f : J → X → K) (u v w t : ℝ)
    (h₁ : 0 ≤ (v-u)*t) (h₂ : 0 ≤ (w-v)*t) (h₃ : (w-u)*t ≤ 2*Real.pi)
    (ha : Reads L f (site u (-t))) (hc : Reads L f (site w (-t))) :
    p (stamp L f (fun _ : Unit => site v (-t))).obj ≤
      p (Raw.of L (∑ j, f j)).obj + defect (v-u) (w-v) t * bits J := by
  have e₁ : (u-v)*(-t) = (v-u)*t := by ring
  have e₂ : (v-w)*(-t) = (w-v)*t := by ring
  have e₃ : (u-w)*(-t) = (w-u)*t := by ring
  have h := copy_between p hd L f w v u (-t) (by rw [e₂]; exact h₂) (by rw [e₁]; exact h₁)
    (by rw [e₃]; exact h₃) hc ha
  have e : defect (v-w) (u-v) (-t) = defect (v-u) (w-v) t := by
    unfold defect
    rw [e₁, e₂, show (v-w+(u-v))*(-t) = (v-u+(w-v))*t by ring, add_comm]
  rw [e] at h
  exact h

end PrimePlacement

#print axioms PrimePlacement.width_increment
#print axioms PrimePlacement.copy_between
#print axioms PrimePlacement.prime_copy
#print axioms PrimePlacement.copy_reflected
```
