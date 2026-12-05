import Mathlib.Topology.Instances.AddCircle.Defs
import Unification.DataProcessingCount
import Unification.NestedPulseClock
import Unification.NoReentry
import Unification.PulseSectors
import Unification.StructureBeforeClock

/-!
# Arrow of time from oscillators and irreversible change

Formalizes the claim (Ian, 5 Dec 2026):
*"So oscillators naturally generate an arrow of time provided you have the ability to have change.
Metatime."*

In the pulse spine (`Unification.Metatime`, `Unification.NoReentry`, `Unification.NestedPulseClock`,
`Unification.StructureBeforeClock`), underlying change precedes registered clocks. Here we
separate the claim into three distinct mathematical roles — **order**, **direction**, and
**persistence** — and explicitly flag where each piece comes from:

1. **Order from oscillators (metatime order, no external clock)** (`incommensurate_orbit_injective`,
   `order_from_oscillators`, `commensurate_orbit_periodic`):
   - Model the relative phase of two oscillators as rotation `x ↦ x + θ` on `Phase = AddCircle (1 : ℝ)`.
   - When `θ` is irrational (incommensurate frequencies), the `ℤ`-orbit `n ↦ x + n • θ` is
     injective (`incommensurate_orbit_injective`), so every visited state uniquely determines its
     orbit index and forward reachability (`∃ k > 0, (rot θ)^[k] y = z`) defines a strict linear
     order on the orbit with no external clock parameter assumed (`order_from_oscillators`).
   - Contrast: when `θ` is rational (`q : ℚ`), the orbit is periodic of period dividing `q.den`,
     states repeat, and no strict order on the orbit can make the rotation strictly increasing
     (`commensurate_orbit_periodic`).

2. **No direction from reversible oscillation** (`reversible_order_has_mirror`):
   - The inverse rotation `rot (-θ)` is an irrational rotation of the same kind on the exact same
     orbit, and its induced strict order is the exact reverse of `rot θ`'s order.
   - Reflection across `x` (`y ↦ 2 • x - y`) is an involutive bijection of `Phase` (and of the
     orbit) fixing `x`, conjugating `rot θ` to `rot (-θ)`, and reversing the induced linear order.
   - Moreover, `orbitLt θ x` is the *unique* strict order on the orbit making `rot θ` strictly
     increasing, and `orbitLt (-θ) x` is the *unique* strict order making `rot (-θ)` strictly
     increasing.
   - Linked to `Unification.NoReentry.group_no_exit` and `group_no_exit_without_return`: because
     rotations form a group bulk (`rotBulk θ`), no subset of phases can exhibit one-way exit
     without return. Reversible oscillation gives an unoriented linear order, never an arrow.

3. **Direction from irreversible change / recording** (`record_prefix_arrow`,
   `record_arrow_needs_erasure`, `arrow_from_change`):
   - Couple the oscillator to a non-injective readout `R : State → Code` (a collapse) and record
     its cumulative history `r_n = (R x_0, ..., R x_{n-1})`, reusing
     `Unification.StructureBeforeClock.prefixRecord` and `prefixCoarsen`.
   - Earlier records are strict prefixes of later records, never conversely (`record_prefix_arrow`).
   - **Flag**: strict prefix growth comes from the *record-appending step*, not from the
     oscillators; it requires unbounded record length (finite storage caps distinguished records,
     see `finite_storage_saturates`).
   - Running the recording step backwards is impossible inside the append-only monoid
     `PrefixMonoid` (reusing `Unification.NoReentry.exit_step_not_left_invertible`): reversing a
     recording step requires leaving append-only dynamics (i.e. erasure). Separately, a
     non-injective readout `R` has no left inverse (`record_arrow_needs_erasure`).
   - Among the two dynamically valid mirror orders `{orbitLt θ x, orbitLt (-θ) x}`, strict prefix
     extension selects a unique orientation (`arrow_from_change`). Recurrence is never return in
     time: even when phases approach earlier phases arbitrarily closely, the record strictly grows.

4. **Persistence: incommensurability keeps the arrow from stalling** (`morse_hedlund_strict`,
   `irrational_record_never_saturates`, `sturmian_complexity`, `commensurate_record_saturates`,
   `finite_storage_saturates`):
   - For any infinite word `w : ℕ → α` over a finite alphabet `α`, let `complexity w n` be the
     number of distinct length-`n` factors (which coincides with the number of distinct `n`-tick
     `StructureBeforeClock.prefixRecord` words along the forward orbit).
   - **Morse–Hedlund theorem** (`morse_hedlund_strict`): `complexity w` is monotone; if
     `complexity w (n + 1) = complexity w n` (or `complexity w n ≤ n`) for some `n`, then `w` is
     eventually periodic. Hence any non-eventually-periodic word has strictly increasing complexity
     with `n + 1 ≤ complexity w n`.
   - Reusing `Unification.NestedPulseClock.expandCollapse_log_dense_interval`, the forward orbit
     of any irrational rotation is dense in `[0, 1)`. Consequently, for *any* nontrivial arc
     readout `arcReadout c` (`0 < c < 1`), the itinerary is never eventually periodic and its
     record complexity grows strictly forever (`irrational_record_never_saturates`).
   - For the Sturmian arc `c = Int.fract θ`, we obtain the exact Sturmian count
     `complexity = n + 1` (`sturmian_complexity`).
   - Contrast: for rational `θ = q`, the itinerary under *any* finite-alphabet readout has period
     dividing `q.den`, so `complexity ≤ q.den` and saturates completely for all `n ≥ q.den`
     (`commensurate_record_saturates`).
   - Explicit caveat: with a fixed finite record capacity `B`, any readout saturates at `≤ B`
     distinguishable records (`finite_storage_saturates`), so unbounded record length is an
     essential hypothesis of persistence.

5. **Summary bundle and nested-pulse instance** (`oscillators_change_arrow`,
   `two_three_oscillator_arrow`):
   - Bundles order, mirror symmetry, irreversible direction, and irrational-vs-rational
     persistence, and instantiates it with `NestedPulseClock.two_three_irrational_ratio`
     (`θ = Real.log 3 / Real.log 2`).
-/

namespace Unification.OscillatorArrow

open Unification.FixedSector
open Unification.NestedPulseClock
open Unification.NoReentry
open Unification.PulseSectors
open Unification.StructureBeforeClock

/-! ## 1. Order from oscillators (metatime order, no external clock) -/

section OscillatorOrder

/-- Circle of phases `ℝ / ℤ`, representing the relative phase of two oscillators. -/
abbrev Phase : Type := AddCircle (1 : ℝ)

/-- One step of rotation by angle `θ` on `Phase = AddCircle (1 : ℝ)`. -/
noncomputable def rot (θ : ℝ) (x : Phase) : Phase :=
  x + (θ : Phase)

/-- The `ℤ`-orbit of `x` under rotation by `θ`: `n ↦ x + n • θ` on `AddCircle (1 : ℝ)`. -/
noncomputable def orbit (θ : ℝ) (x : Phase) (n : ℤ) : Phase :=
  x + n • (θ : Phase)

/-- The subset of phases visited by the `ℤ`-orbit of `x` under rotation by `θ`. -/
noncomputable def OrbitSet (θ : ℝ) (x : Phase) : Set Phase :=
  Set.range (orbit θ x)

/-- Group bulk of integer rotations by `θ` acting on `Phase`. -/
noncomputable def rotBulk (θ : ℝ) : Bulk (Multiplicative ℤ) Phase where
  action :=
    { smul := fun g x => orbit θ x (Multiplicative.toAdd g)
      one_smul := fun x => by
        change x + (0 : ℤ) • (θ : Phase) = x
        simp
      mul_smul := fun g₁ g₂ x => by
        change x + (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) • (θ : Phase) =
          (x + Multiplicative.toAdd g₂ • (θ : Phase)) + Multiplicative.toAdd g₁ • (θ : Phase)
        rw [add_zsmul]
        abel }

theorem orbit_zero (θ : ℝ) (x : Phase) : orbit θ x 0 = x := by
  simp [orbit]

theorem orbit_add (θ : ℝ) (x : Phase) (m n : ℤ) :
    orbit θ x (m + n) = orbit θ (orbit θ x m) n := by
  simp only [orbit, add_zsmul, add_assoc]

theorem rot_orbit (θ : ℝ) (x : Phase) (n : ℤ) :
    rot θ (orbit θ x n) = orbit θ x (n + 1) := by
  simp only [rot, orbit, add_zsmul, one_zsmul, add_assoc]

theorem rot_iterate (θ : ℝ) (x : Phase) (k : ℕ) :
    (rot θ)^[k] x = orbit θ x (k : ℤ) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rot_orbit, Nat.cast_succ]

theorem rot_iterate_orbit (θ : ℝ) (x : Phase) (n : ℤ) (k : ℕ) :
    (rot θ)^[k] (orbit θ x n) = orbit θ x (n + k) := by
  rw [rot_iterate, ← orbit_add]

/-- One forward step restricted to the orbit `OrbitSet θ x`. -/
noncomputable def rotStep (θ : ℝ) (x : Phase) (y : OrbitSet θ x) : OrbitSet θ x :=
  ⟨rot θ y.1, by
    obtain ⟨n, hn⟩ := y.2
    exact ⟨n + 1, by rw [← rot_orbit, hn]⟩⟩

theorem rotStep_iterate_val (θ : ℝ) (x : Phase) (k : ℕ) (y : OrbitSet θ x) :
    ((rotStep θ x)^[k] y).1 = (rot θ)^[k] y.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Intrinsic dynamical strict reachability on `OrbitSet θ x`: `y` precedes `z` if `z` is reached
from `y` by a positive number of forward oscillator steps `rot θ`. No external clock parameter
appears in this definition. -/
def orbitLt (θ : ℝ) (x : Phase) (y z : OrbitSet θ x) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (rot θ)^[k] y.1 = z.1

/-- An integer multiple of an irrational angle never lands on `0` in `AddCircle 1` unless the
integer is `0`. -/
theorem zsmul_coe_eq_zero_iff_of_irrational {θ : ℝ} (hθ : Irrational θ) (m : ℤ) :
    m • (θ : Phase) = 0 ↔ m = 0 := by
  constructor
  · intro hm
    by_contra hne
    have hcoe : (((m : ℝ) * θ : ℝ) : Phase) = 0 := by
      simpa [zsmul_eq_mul] using hm
    rw [AddCircle.coe_eq_zero_iff] at hcoe
    obtain ⟨k, hk⟩ := hcoe
    rw [zsmul_eq_mul, mul_one] at hk
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    refine hθ ⟨(k : ℚ) / (m : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hm_ne]
    linarith
  · rintro rfl
    simp

/-- **Order prerequisite (`incommensurate_orbit_injective`)**:
For an irrational rotation angle `θ`, the `ℤ`-orbit `n ↦ x + n • θ` on `AddCircle (1 : ℝ)` is
injective: no phase state ever repeats along the orbit. -/
theorem incommensurate_orbit_injective {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    Function.Injective (orbit θ x) := by
  intro m n hmn
  have hsub : (m - n) • (θ : Phase) = 0 := by
    have h1 : m • (θ : Phase) = n • (θ : Phase) := add_left_cancel hmn
    rw [sub_zsmul, h1]
    abel
  exact sub_eq_zero.mp ((zsmul_coe_eq_zero_iff_of_irrational hθ (m - n)).mp hsub)

/-- Canonical bijection between `ℤ` and the visited orbit `OrbitSet θ x` when `θ` is irrational:
each visited state determines its own orbit index. -/
noncomputable def orbitEquiv {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    ℤ ≃ OrbitSet θ x :=
  Equiv.ofBijective (fun n => ⟨orbit θ x n, n, rfl⟩)
    ⟨fun _ _ h => incommensurate_orbit_injective hθ x (congrArg Subtype.val h),
     fun ⟨_, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩

/-- Intrinsic orbit index recovered from a visited state on an irrational orbit. -/
noncomputable def orbitIndex {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    OrbitSet θ x → ℤ :=
  (orbitEquiv hθ x).symm

@[simp] theorem orbitIndex_orbit {θ : ℝ} (hθ : Irrational θ) (x : Phase) (n : ℤ) :
    orbitIndex hθ x ⟨orbit θ x n, n, rfl⟩ = n :=
  (orbitEquiv hθ x).symm_apply_apply n

@[simp] theorem orbit_orbitIndex {θ : ℝ} (hθ : Irrational θ) (x : Phase) (y : OrbitSet θ x) :
    orbit θ x (orbitIndex hθ x y) = y.1 :=
  congrArg Subtype.val ((orbitEquiv hθ x).apply_symm_apply y)

theorem orbitIndex_rotStep {θ : ℝ} (hθ : Irrational θ) (x : Phase) (y : OrbitSet θ x) :
    orbitIndex hθ x (rotStep θ x y) = orbitIndex hθ x y + 1 := by
  obtain ⟨n, rfl⟩ := (orbitEquiv hθ x).surjective y
  have hstep : rotStep θ x (orbitEquiv hθ x n) = orbitEquiv hθ x (n + 1) := by
    apply Subtype.ext
    exact rot_orbit θ x n
  rw [hstep]
  change (orbitEquiv hθ x).symm (orbitEquiv hθ x (n + 1)) =
    (orbitEquiv hθ x).symm (orbitEquiv hθ x n) + 1
  simp

/-- On an irrational orbit, forward reachability `orbitLt θ x` coincides with `<` on the recovered
orbit index `orbitIndex hθ x`. -/
theorem orbitLt_iff_index_lt {θ : ℝ} (hθ : Irrational θ) (x : Phase) (y z : OrbitSet θ x) :
    orbitLt θ x y z ↔ orbitIndex hθ x y < orbitIndex hθ x z := by
  obtain ⟨m, rfl⟩ := (orbitEquiv hθ x).surjective y
  obtain ⟨n, rfl⟩ := (orbitEquiv hθ x).surjective z
  simp only [orbitLt, orbitIndex, Equiv.symm_apply_apply]
  have hm : (orbitEquiv hθ x m).1 = orbit θ x m := rfl
  have hn : (orbitEquiv hθ x n).1 = orbit θ x n := rfl
  rw [hm, hn]
  constructor
  · rintro ⟨k, hk, hEq⟩
    rw [rot_iterate_orbit] at hEq
    have hmn := incommensurate_orbit_injective hθ x hEq
    omega
  · intro hmn
    refine ⟨(n - m).toNat, by omega, ?_⟩
    rw [rot_iterate_orbit]
    have hcast : m + ((n - m).toNat : ℤ) = n := by omega
    rw [hcast]

/-- The linear order induced on visited states `OrbitSet θ x` by an irrational rotation `θ`,
with no external clock parameter assumed. -/
@[instance_reducible]
noncomputable def orbitLinearOrder {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    LinearOrder (OrbitSet θ x) :=
  LinearOrder.lift' (orbitIndex hθ x) (orbitEquiv hθ x).symm.injective

/-- **Order from oscillators (`order_from_oscillators`)**:
For an irrational rotation `θ`, the dynamics `rot θ` alone induces a linear order on the visited
states `OrbitSet θ x` (with no external clock parameter assumed):
1. strict inequality in `orbitLinearOrder hθ x` coincides with forward dynamical reachability
   `orbitLt θ x` (`∃ k > 0, (rot θ)^[k] y = z`);
2. `rotStep θ x` is strictly increasing and is the immediate successor on the orbit;
3. `orbitLt θ x` is the *unique* strict order on `OrbitSet θ x` making `rotStep θ x` strictly
   increasing. -/
theorem order_from_oscillators {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    letI := orbitLinearOrder hθ x
    (∀ y z : OrbitSet θ x, y < z ↔ orbitLt θ x y z) ∧
    (∀ y : OrbitSet θ x, y < rotStep θ x y ∧
      ∀ z : OrbitSet θ x, y < z → rotStep θ x y ≤ z) ∧
    (∀ R : OrbitSet θ x → OrbitSet θ x → Prop,
      IsStrictOrder (OrbitSet θ x) R →
      (∀ y : OrbitSet θ x, R y (rotStep θ x y)) →
      ∀ y z : OrbitSet θ x, R y z ↔ orbitLt θ x y z) := by
  let _ := orbitLinearOrder hθ x
  have hlt : ∀ y z : OrbitSet θ x, y < z ↔ orbitLt θ x y z := fun y z =>
    (orbitLt_iff_index_lt hθ x y z).symm
  have hsucc : ∀ y : OrbitSet θ x, y < rotStep θ x y ∧
      ∀ z : OrbitSet θ x, y < z → rotStep θ x y ≤ z := by
    intro y
    refine ⟨?_, ?_⟩
    · change orbitIndex hθ x y < orbitIndex hθ x (rotStep θ x y)
      rw [orbitIndex_rotStep]
      omega
    · intro z hyz
      change orbitIndex hθ x (rotStep θ x y) ≤ orbitIndex hθ x z
      change orbitIndex hθ x y < orbitIndex hθ x z at hyz
      rw [orbitIndex_rotStep]
      omega
  have huniq : ∀ R : OrbitSet θ x → OrbitSet θ x → Prop,
      IsStrictOrder (OrbitSet θ x) R →
      (∀ y : OrbitSet θ x, R y (rotStep θ x y)) →
      ∀ y z : OrbitSet θ x, R y z ↔ orbitLt θ x y z := by
    intro R hR hstep
    have _ : IsStrictOrder (OrbitSet θ x) R := hR
    have hreach : ∀ k : ℕ, 0 < k → ∀ y : OrbitSet θ x, R y ((rotStep θ x)^[k] y) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro y
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · simpa using hstep y
        · rw [Function.iterate_succ_apply']
          exact _root_.trans (ih hk' y) (hstep ((rotStep θ x)^[k] y))
    have hfwd : ∀ y z : OrbitSet θ x, orbitLt θ x y z → R y z := by
      rintro y z ⟨k, hk, hEq⟩
      have hEq' : (rotStep θ x)^[k] y = z := Subtype.ext ((rotStep_iterate_val θ x k y).trans hEq)
      rw [← hEq']
      exact hreach k hk y
    intro y z
    refine ⟨fun hRyz => ?_, hfwd y z⟩
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact (hlt y z).mp hyz
    · exact (irrefl y hRyz).elim
    · exact (irrefl y (_root_.trans hRyz (hfwd z y ((hlt z y).mp hzy)))).elim
  exact ⟨hlt, hsucc, huniq⟩

/-- **Commensurate contrast (`commensurate_orbit_periodic`)**:
When `θ = (q : ℝ)` is rational, the orbit repeats with period dividing `q.den > 0`:
1. `orbit (q : ℝ) x (n + q.den) = orbit (q : ℝ) x n` for all `n : ℤ`;
2. `(rot (q : ℝ))^[q.den] x = x`;
3. `orbit (q : ℝ) x` is not injective;
4. no strict order on `OrbitSet (q : ℝ) x` can make `rotStep (q : ℝ) x` strictly increasing. -/
theorem commensurate_orbit_periodic (q : ℚ) (x : Phase) :
    0 < q.den ∧
    (∀ n : ℤ, orbit (q : ℝ) x (n + (q.den : ℤ)) = orbit (q : ℝ) x n) ∧
    (rot (q : ℝ))^[q.den] x = x ∧
    ¬ Function.Injective (orbit (q : ℝ) x) ∧
    ¬ ∃ R : OrbitSet (q : ℝ) x → OrbitSet (q : ℝ) x → Prop,
        IsStrictOrder (OrbitSet (q : ℝ) x) R ∧
        ∀ y : OrbitSet (q : ℝ) x, R y (rotStep (q : ℝ) x y) := by
  have hden_pos : 0 < q.den := q.pos
  have hq_mul : ((q.den : ℤ) : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Int.cast_natCast, Rat.cast_def]
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    field_simp [hden_ne]
  have hzsmul : (q.den : ℤ) • ((q : ℝ) : Phase) = 0 := by
    have hcoe : ((((q.den : ℤ) : ℝ) * (q : ℝ) : ℝ) : Phase) = 0 := by
      rw [hq_mul, AddCircle.coe_eq_zero_iff]
      exact ⟨q.num, by simp⟩
    simpa [zsmul_eq_mul] using hcoe
  have hper : ∀ n : ℤ, orbit (q : ℝ) x (n + (q.den : ℤ)) = orbit (q : ℝ) x n := by
    intro n
    simp only [orbit, add_zsmul, hzsmul, add_zero]
  have hret : (rot (q : ℝ))^[q.den] x = x := by
    rw [rot_iterate]
    simpa [orbit_zero] using hper 0
  have hnotinj : ¬ Function.Injective (orbit (q : ℝ) x) := by
    intro hinj
    have h0 := hinj (by simpa using hper 0)
    omega
  have hnoord : ¬ ∃ R : OrbitSet (q : ℝ) x → OrbitSet (q : ℝ) x → Prop,
      IsStrictOrder (OrbitSet (q : ℝ) x) R ∧
      ∀ y : OrbitSet (q : ℝ) x, R y (rotStep (q : ℝ) x y) := by
    rintro ⟨R, hR, hstep⟩
    have _ : IsStrictOrder (OrbitSet (q : ℝ) x) R := hR
    have hreach : ∀ k : ℕ, 0 < k → ∀ y : OrbitSet (q : ℝ) x,
        R y ((rotStep (q : ℝ) x)^[k] y) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro y
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · simpa using hstep y
        · rw [Function.iterate_succ_apply']
          exact _root_.trans (ih hk' y) (hstep ((rotStep (q : ℝ) x)^[k] y))
    let x₀ : OrbitSet (q : ℝ) x := ⟨x, 0, orbit_zero (q : ℝ) x⟩
    have hloop : (rotStep (q : ℝ) x)^[q.den] x₀ = x₀ :=
      Subtype.ext ((rotStep_iterate_val (q : ℝ) x q.den x₀).trans hret)
    have hself := hreach q.den hden_pos x₀
    rw [hloop] at hself
    exact irrefl x₀ hself
  exact ⟨hden_pos, hper, hret, hnotinj, hnoord⟩

end OscillatorOrder

/-! ## 2. No direction from reversible oscillation -/

section ReversibleMirror

/-- Reflection across `x` on `Phase = AddCircle (1 : ℝ)`: `y ↦ 2 • x - y`.
This involutive circle automorphism fixes `x` and conjugates `rot θ` to `rot (-θ)`. -/
noncomputable def reflectPhase (x y : Phase) : Phase :=
  (2 : ℤ) • x - y

theorem reflectPhase_involutive (x : Phase) : Function.Involutive (reflectPhase x) := by
  intro y
  simp only [reflectPhase]
  abel

theorem reflectPhase_self (x : Phase) : reflectPhase x x = x := by
  simp only [reflectPhase, two_zsmul]
  abel

theorem reflectPhase_conj_rot (θ : ℝ) (x y : Phase) :
    reflectPhase x (rot θ y) = rot (-θ) (reflectPhase x y) := by
  simp only [reflectPhase, rot, QuotientAddGroup.mk_neg]
  abel

theorem orbit_neg (θ : ℝ) (x : Phase) (n : ℤ) :
    orbit (-θ) x n = orbit θ x (-n) := by
  simp only [orbit, QuotientAddGroup.mk_neg, zsmul_neg, neg_zsmul]

theorem reflectPhase_orbit (θ : ℝ) (x : Phase) (n : ℤ) :
    reflectPhase x (orbit θ x n) = orbit θ x (-n) := by
  simp only [reflectPhase, orbit, two_zsmul, neg_zsmul]
  abel

/-- The forward rotation `rot θ` and inverse rotation `rot (-θ)` generate the exact same orbit. -/
theorem orbitSet_neg (θ : ℝ) (x : Phase) : OrbitSet (-θ) x = OrbitSet θ x := by
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨-n, (orbit_neg θ x n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨-n, by rw [orbit_neg, neg_neg]⟩

/-- Transport a point of `OrbitSet θ x` to `OrbitSet (-θ) x` along `orbitSet_neg`. -/
def toNegOrbit (θ : ℝ) (x : Phase) (y : OrbitSet θ x) : OrbitSet (-θ) x :=
  ⟨y.1, (orbitSet_neg θ x).symm ▸ y.2⟩

/-- Reflection across `x` restricted to `OrbitSet θ x`, as an involutive permutation. -/
noncomputable def reflectOrbit (θ : ℝ) (x : Phase) : Equiv.Perm (OrbitSet θ x) where
  toFun y := ⟨reflectPhase x y.1, by
    obtain ⟨n, hn⟩ := y.2
    exact ⟨-n, by rw [← hn, reflectPhase_orbit]⟩⟩
  invFun y := ⟨reflectPhase x y.1, by
    obtain ⟨n, hn⟩ := y.2
    exact ⟨-n, by rw [← hn, reflectPhase_orbit]⟩⟩
  left_inv y := Subtype.ext (reflectPhase_involutive x y.1)
  right_inv y := Subtype.ext (reflectPhase_involutive x y.1)

/-- **No direction from reversible oscillation (`reversible_order_has_mirror`)**:
For an irrational rotation `θ`:
1. the inverse rotation `rot (-θ)` is an irrational rotation of the exact same kind with the exact
   same orbit (`OrbitSet (-θ) x = OrbitSet θ x`);
2. the strict order induced by `rot (-θ)` is the exact reverse of the strict order induced by
   `rot θ` (`orbitLt (-θ) x y z ↔ orbitLt θ x z y`);
3. `reflectOrbit θ x` is an involutive bijection of `OrbitSet θ x` fixing `x` that conjugates
   `rot θ` to `rot (-θ)` and reverses `orbitLt θ x`;
4. for *every* strict order `R` on `OrbitSet θ x` compatible with `rot θ`, its pullback under
   `reflectOrbit θ x` is a strict order compatible with `rot (-θ)` and equals the exact reverse
   `flip R`;
5. link to `Unification.NoReentry.group_no_exit`: under the group bulk `rotBulk θ`, no subset of
   phases exhibits `ExitWithoutReturn` (every forward-closed set is backward-closed and invariant
   along all finite sequences). -/
theorem reversible_order_has_mirror {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    Irrational (-θ) ∧
    OrbitSet (-θ) x = OrbitSet θ x ∧
    (∀ y z : OrbitSet θ x,
      orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y) ∧
    (Function.Involutive (reflectOrbit θ x) ∧
      (reflectOrbit θ x ⟨x, 0, orbit_zero θ x⟩).1 = x ∧
      (∀ y : OrbitSet θ x, (reflectOrbit θ x (rotStep θ x y)).1 = rot (-θ) (reflectOrbit θ x y).1) ∧
      ∀ y z : OrbitSet θ x,
        orbitLt θ x (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ orbitLt θ x z y) ∧
    (∀ R : OrbitSet θ x → OrbitSet θ x → Prop,
      IsStrictOrder (OrbitSet θ x) R →
      (∀ y : OrbitSet θ x, R y (rotStep θ x y)) →
      let R' : OrbitSet θ x → OrbitSet θ x → Prop :=
        fun y z => R (reflectOrbit θ x y) (reflectOrbit θ x z)
      IsStrictOrder (OrbitSet θ x) R' ∧
      (∀ y z : OrbitSet θ x, R' y z ↔ R z y)) ∧
    (∀ C : Set Phase,
      ¬ ExitWithoutReturn (rotBulk θ) C ∧
      (ForwardClosed (rotBulk θ) C →
        (∀ g s, (rotBulk θ).act g s ∈ C → s ∈ C) ∧
        ForwardClosed (rotBulk θ) Cᶜ ∧
        ∀ w s, applySeq (rotBulk θ) w s ∈ C ↔ s ∈ C)) := by
  have hneg : Irrational (-θ) := hθ.neg
  have hset : OrbitSet (-θ) x = OrbitSet θ x := orbitSet_neg θ x
  have hrev_lt : ∀ y z : OrbitSet θ x,
      orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y := by
    intro y z
    obtain ⟨m, rfl⟩ := (orbitEquiv hθ x).surjective y
    obtain ⟨n, rfl⟩ := (orbitEquiv hθ x).surjective z
    rw [orbitLt_iff_index_lt hθ x]
    have hm : toNegOrbit θ x (orbitEquiv hθ x m) = orbitEquiv hneg x (-m) := by
      apply Subtype.ext
      change orbit θ x m = orbit (-θ) x (-m)
      rw [orbit_neg, neg_neg]
    have hn : toNegOrbit θ x (orbitEquiv hθ x n) = orbitEquiv hneg x (-n) := by
      apply Subtype.ext
      change orbit θ x n = orbit (-θ) x (-n)
      rw [orbit_neg, neg_neg]
    rw [hm, hn, orbitLt_iff_index_lt hneg x]
    simp only [orbitIndex, Equiv.symm_apply_apply]
    omega
  have hrefl_ord : ∀ y z : OrbitSet θ x,
      orbitLt θ x (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ orbitLt θ x z y := by
    intro y z
    obtain ⟨m, rfl⟩ := (orbitEquiv hθ x).surjective y
    obtain ⟨n, rfl⟩ := (orbitEquiv hθ x).surjective z
    have hrm : reflectOrbit θ x (orbitEquiv hθ x m) = orbitEquiv hθ x (-m) := by
      apply Subtype.ext
      exact reflectPhase_orbit θ x m
    have hrn : reflectOrbit θ x (orbitEquiv hθ x n) = orbitEquiv hθ x (-n) := by
      apply Subtype.ext
      exact reflectPhase_orbit θ x n
    rw [hrm, hrn, orbitLt_iff_index_lt hθ x, orbitLt_iff_index_lt hθ x]
    simp only [orbitIndex, Equiv.symm_apply_apply]
    omega
  have huniq := (order_from_oscillators hθ x).2.2
  refine ⟨hneg, hset, hrev_lt, ?_, ?_, ?_⟩
  · refine ⟨fun y => Subtype.ext (reflectPhase_involutive x y.1), reflectPhase_self x,
      fun y => reflectPhase_conj_rot θ x y.1, hrefl_ord⟩
  · intro R hR hstep
    have _ : IsStrictOrder (OrbitSet θ x) R := hR
    have hReq := huniq R hR hstep
    have hiff : ∀ y z : OrbitSet θ x, R (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ R z y := by
      intro y z
      rw [hReq, hReq, hrefl_ord]
    have _ : Std.Irrefl (fun y z => R (reflectOrbit θ x y) (reflectOrbit θ x z)) :=
      ⟨fun y hy => irrefl _ hy⟩
    have _ : IsTrans (OrbitSet θ x) (fun y z => R (reflectOrbit θ x y) (reflectOrbit θ x z)) :=
      ⟨fun _ _ _ hab hbc => _root_.trans hab hbc⟩
    exact ⟨{}, hiff⟩
  · intro C
    exact ⟨group_no_exit_without_return (rotBulk θ) C, group_no_exit (rotBulk θ) C⟩

end ReversibleMirror

/-! ## 3. Direction from irreversible change (recording) -/

section RecordingArrow

/-- Per-tick readout along a discrete dynamics `T : S → S` observed through `R : S → Code`.
Bridges directly into `StructureBeforeClock.prefixRecord` and `StructureBeforeClock.recordCode`. -/
def orbitRead {S Code : Type*} (T : S → S) (R : S → Code) (i : ℕ) (s : S) : Code :=
  R (T^[i] s)

/-- The length-`n` record history `(R s, R (T s), ..., R (T^[n-1] s))` as a list, built directly
from `StructureBeforeClock.prefixRecord (orbitRead T R) n s`. -/
def recordHistory {S Code : Type*} (T : S → S) (R : S → Code) (n : ℕ) (s : S) : List Code :=
  List.ofFn (prefixRecord (orbitRead T R) n s)

@[simp] theorem recordHistory_length {S Code : Type*} (T : S → S) (R : S → Code) (n : ℕ) (s : S) :
    (recordHistory T R n s).length = n := by
  simp [recordHistory]

theorem recordHistory_zero {S Code : Type*} (T : S → S) (R : S → Code) (s : S) :
    recordHistory T R 0 s = [] := by
  simp [recordHistory]

theorem recordHistory_succ {S Code : Type*} (T : S → S) (R : S → Code) (n : ℕ) (s : S) :
    recordHistory T R (n + 1) s = recordHistory T R n s ++ [R (T^[n] s)] := by
  unfold recordHistory
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem recordHistory_prefix {S Code : Type*} (T : S → S) (R : S → Code)
    {m n : ℕ} (hmn : m ≤ n) (s : S) :
    recordHistory T R m s <+: recordHistory T R n s := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | @step k _ ih =>
    rw [recordHistory_succ]
    exact ih.trans (List.prefix_append _ _)

/-- **Strict prefix arrow of records (`record_prefix_arrow`)**:
For any earlier step `m < n`, the record history `r_m` is a strict prefix of `r_n` (and `r_n` is
never a prefix of `r_m`), and the corresponding `StructureBeforeClock.prefixRecord` satisfies
`prefixCoarsen (Nat.le_of_lt hmn) (prefixRecord (orbitRead T R) n s) = prefixRecord (orbitRead T R) m s`.

*Flag*: this strict prefix ordering is produced by the unbounded record-appending step itself
(not by the underlying dynamics `T` alone), and assumes unbounded record length. -/
theorem record_prefix_arrow {S Code : Type*} (T : S → S) (R : S → Code) (s : S)
    {m n : ℕ} (hmn : m < n) :
    recordHistory T R m s <+: recordHistory T R n s ∧
    ¬ (recordHistory T R n s <+: recordHistory T R m s) ∧
    recordHistory T R m s ≠ recordHistory T R n s ∧
    prefixCoarsen (Alphabet := fun _ => Code) (Nat.le_of_lt hmn)
      (prefixRecord (Alphabet := fun _ => Code) (orbitRead T R) n s) =
      prefixRecord (Alphabet := fun _ => Code) (orbitRead T R) m s := by
  have hpre := recordHistory_prefix T R hmn.le s
  have hnot : ¬ (recordHistory T R n s <+: recordHistory T R m s) := by
    intro hrev
    have hlen := hrev.length_le
    simp only [recordHistory_length] at hlen
    omega
  have hne : recordHistory T R m s ≠ recordHistory T R n s := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [recordHistory_length] at hlen
    omega
  exact ⟨hpre, hnot, hne, prefixCoarsen_prefixRecord (orbitRead T R) hmn.le s⟩

/-- The monoid of append-only (prefix-preserving, erasure-free) transformations on `S × List Code`:
every allowed transformation extends the existing record tape without erasing any prior entry. -/
@[ext]
structure PrefixMonoid (S Code : Type*) where
  toFun : S × List Code → S × List Code
  preserves_prefix : ∀ p : S × List Code, p.2 <+: (toFun p).2

namespace PrefixMonoid

variable {S Code : Type*}

instance : Monoid (PrefixMonoid S Code) where
  mul f g :=
    { toFun := f.toFun ∘ g.toFun
      preserves_prefix := fun p => (g.preserves_prefix p).trans (f.preserves_prefix (g.toFun p)) }
  one :=
    { toFun := id
      preserves_prefix := fun p => List.prefix_refl p.2 }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

instance : MulAction (PrefixMonoid S Code) (S × List Code) where
  smul f p := f.toFun p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- One append-only recording step: advance state by `T` and append `R s` to the record tape. -/
def recStep (T : S → S) (R : S → Code) : PrefixMonoid S Code where
  toFun p := (T p.1, p.2 ++ [R p.1])
  preserves_prefix p := List.prefix_append p.2 [R p.1]

end PrefixMonoid

/-- The append-only record bulk on `S × List Code`. -/
def prefixBulk (S Code : Type*) : Bulk (PrefixMonoid S Code) (S × List Code) :=
  Bulk.ofAction (PrefixMonoid S Code) (S × List Code)

/-- States whose record tape has length at most `n`. -/
def recordLenLe (S Code : Type*) (n : ℕ) : Set (S × List Code) :=
  { p | p.2.length ≤ n }

theorem recordLenLe_compl_forwardClosed (S Code : Type*) (n : ℕ) :
    ForwardClosed (prefixBulk S Code) (recordLenLe S Code n)ᶜ := by
  intro f p hp hmem
  apply hp
  have hle : p.2.length ≤ (f.toFun p).2.length := (f.preserves_prefix p).length_le
  exact le_trans hle hmem

/-- **Running a record backwards requires erasure (`record_arrow_needs_erasure`)**:
1. In the append-only (erasure-free) bulk `prefixBulk S Code`, at every record length `n` the
   recording step `recStep T R` exits `recordLenLe S Code n` into its forward-closed complement
   (`ExitWithoutReturn`); hence by `Unification.NoReentry.exit_step_not_left_invertible`,
   `recStep T R` has *no* left inverse in `PrefixMonoid S Code`. Undoing a recording step
   necessarily leaves append-only dynamics (it requires erasure).
2. A non-injective readout `R : S → Code` (a collapse) has no left inverse `Code → S` at all:
   no decoder can recover the microstate from a single collapsed reading.
3. Moreover, any collapse endomorphism `collapse : S → S` factoring through a non-injective
   readout `R` (`∀ x y, R x = R y → collapse x = collapse y`) has no left inverse even in the
   unrestricted endomorphism monoid `Function.End S`. -/
theorem record_arrow_needs_erasure {S Code : Type*} [Nonempty S]
    (T : S → S) (R : S → Code) (hcollapse : ¬ Function.Injective R) :
    (∀ n : ℕ, ExitWithoutReturn (prefixBulk S Code) (recordLenLe S Code n)) ∧
    (∀ m' : PrefixMonoid S Code, m' * PrefixMonoid.recStep T R ≠ 1) ∧
    (¬ ∃ inv : Code → S, Function.LeftInverse inv R) ∧
    (∀ collapse : S → S, (∀ x y, R x = R y → collapse x = collapse y) →
      ¬ ∃ inv : S → S, Function.LeftInverse inv collapse) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hexit_at : ∀ n : ℕ,
      let p : S × List Code := (s₀, List.replicate n (R s₀))
      p ∈ recordLenLe S Code n ∧
      (prefixBulk S Code).act (PrefixMonoid.recStep T R) p ∉ recordLenLe S Code n := by
    intro n
    dsimp only
    refine ⟨?_, ?_⟩
    · simp [recordLenLe]
    · change ¬ ((List.replicate n (R s₀) ++ [R s₀]).length ≤ n)
      simp
  have hewr : ∀ n : ℕ, ExitWithoutReturn (prefixBulk S Code) (recordLenLe S Code n) := by
    intro n
    rw [exitWithoutReturn_iff_compl_forwardClosed]
    refine ⟨⟨(s₀, List.replicate n (R s₀)), (hexit_at n).1, PrefixMonoid.recStep T R,
      (hexit_at n).2⟩, recordLenLe_compl_forwardClosed S Code n⟩
  have hno_left : ∀ m' : PrefixMonoid S Code, m' * PrefixMonoid.recStep T R ≠ 1 :=
    exit_step_not_left_invertible (prefixBulk S Code) (recordLenLe S Code 0)
      (recordLenLe_compl_forwardClosed S Code 0) (hexit_at 0).1 (hexit_at 0).2
  have hno_R_inv : ¬ ∃ inv : Code → S, Function.LeftInverse inv R := by
    rintro ⟨inv, hinv⟩
    exact hcollapse hinv.injective
  have hno_col_inv : ∀ collapse : S → S, (∀ x y, R x = R y → collapse x = collapse y) →
      ¬ ∃ inv : S → S, Function.LeftInverse inv collapse := by
    rintro collapse hfac ⟨inv, hinv⟩
    apply hcollapse
    intro x y hxy
    have hc : collapse x = collapse y := hfac x y hxy
    simpa [hinv x, hinv y] using congrArg inv hc
  exact ⟨hewr, hno_left, hno_R_inv, hno_col_inv⟩

/-- Natural-number orbit state `orbit θ x (n : ℤ)` packaged as a member of `OrbitSet θ x`. -/
noncomputable def orbitNat (θ : ℝ) (x : Phase) (n : ℕ) : OrbitSet θ x :=
  ⟨orbit θ x (n : ℤ), (n : ℤ), rfl⟩

/-- **Arrow from change (`arrow_from_change`)**:
Couple an irrational oscillator `rot θ` to a recording process `recordHistory (rot θ) R · x`:
1. Along the forward orbit `n ↦ orbitNat θ x n`, the forward oscillator order `orbitLt θ x`
   coincides *exactly* with strict prefix extension of the record history
   (`r_m <+: r_n ∧ r_m ≠ r_n`).
2. The mirror oscillator order `orbitLt (-θ) x` from `reversible_order_has_mirror` is strictly
   incompatible with prefix extension (already violated at `m = 0, n = 1`).
3. Consequently, recording breaks the `rot θ ↔ rot (-θ)` symmetry and selects a unique direction
   on the oscillator order.

*Flag*: the orientation is supplied by appending records along `rot θ` (rather than `rot (-θ)`).
Oscillators supply the non-repeating order; irreversible recording supplies the direction. -/
theorem arrow_from_change {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    {Code : Type*} (R : Phase → Code) :
    (∀ m n : ℕ,
      orbitLt θ x (orbitNat θ x m) (orbitNat θ x n) ↔
        (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
         recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x)) ∧
    (¬ ∀ m n : ℕ,
      (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
       recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x) →
      orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n))) := by
  have hfwd : ∀ m n : ℕ,
      orbitLt θ x (orbitNat θ x m) (orbitNat θ x n) ↔
        (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
         recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x) := by
    intro m n
    rw [orbitLt_iff_index_lt hθ x]
    simp only [orbitNat, orbitIndex_orbit]
    constructor
    · intro hmn
      have hlt : m < n := Int.ofNat_lt.mp hmn
      have h := record_prefix_arrow (rot θ) R x hlt
      exact ⟨h.1, h.2.2.1⟩
    · rintro ⟨hpre, hne⟩
      have hle : m ≤ n := by
        have := hpre.length_le
        simpa only [recordHistory_length] using this
      have hlt : m < n := lt_of_le_of_ne hle (by
        rintro rfl
        exact hne rfl)
      exact Int.ofNat_lt.mpr hlt
  have hmir : ¬ ∀ m n : ℕ,
      (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
       recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x) →
      orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n)) := by
    intro hall
    have h01 := record_prefix_arrow (rot θ) R x (show 0 < 1 by decide)
    have hrev := hall 0 1 ⟨h01.1, h01.2.2.1⟩
    have hback := ((reversible_order_has_mirror hθ x).2.2.1 (orbitNat θ x 0) (orbitNat θ x 1)).mp hrev
    rw [orbitLt_iff_index_lt hθ x] at hback
    simp only [orbitNat, orbitIndex_orbit] at hback
    omega
  exact ⟨hfwd, hmir⟩

end RecordingArrow

/-! ## 4. Persistence: Morse–Hedlund, irrational rotation complexity, and rational saturation -/

section ComplexityAndPersistence

/-! ### 4A. Factor complexity and Morse–Hedlund -/

/-- The length-`n` factor of an infinite word `w : ℕ → α` starting at position `k`. -/
def factor {α : Type*} (w : ℕ → α) (n : ℕ) (k : ℕ) : Fin n → α :=
  fun i => w (k + i.val)

/-- The set of all length-`n` factors occurring in `w`. -/
def factors {α : Type*} (w : ℕ → α) (n : ℕ) : Set (Fin n → α) :=
  Set.range (factor w n)

/-- Factor complexity `p(n)`: the number of distinct length-`n` words occurring in `w`. -/
noncomputable def complexity {α : Type*} (w : ℕ → α) (n : ℕ) : ℕ :=
  Nat.card (factors w n)

/-- An infinite word `w` is eventually periodic if from some index `N` onward it repeats with a
positive period `p > 0`. -/
def EventuallyPeriodic {α : Type*} (w : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ k : ℕ, N ≤ k → w (k + p) = w k

/-- Link to `StructureBeforeClock.prefixRecord`: the length-`n` factor at position `k` of a
dynamical itinerary `k ↦ R (T^[k] x)` is literally `prefixRecord (orbitRead T R) n (T^[k] x)`. -/
theorem factor_itinerary_eq_prefixRecord {S α : Type*} (T : S → S) (R : S → α)
    (x : S) (n k : ℕ) :
    factor (fun j => R (T^[j] x)) n k =
      prefixRecord (orbitRead T R) n (T^[k] x) := by
  funext i
  simp only [factor, prefixRecord, orbitRead, ← Function.iterate_add_apply, Nat.add_comm]

theorem complexity_zero {α : Type*} (w : ℕ → α) : complexity w 0 = 1 := by
  unfold complexity
  have hunique : Unique (factors w 0) :=
    { default := ⟨factor w 0 0, 0, rfl⟩
      uniq := fun ⟨u, _, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
  exact Nat.card_unique

/-- Prefix restriction from length-`(n + 1)` factors to length-`n` factors (reusing
`StructureBeforeClock.prefixCoarsen`). -/
noncomputable def restrictFactor {α : Type*} (w : ℕ → α) (n : ℕ) :
    factors w (n + 1) → factors w n :=
  fun u =>
    ⟨prefixCoarsen (Alphabet := fun _ => α) (Nat.le_succ n) u.1,
      let k := Classical.choose u.2
      ⟨k, by
        have hk : factor w (n + 1) k = u.1 := Classical.choose_spec u.2
        funext i
        simpa [factor, prefixCoarsen] using congrFun hk (Fin.castLE (Nat.le_succ n) i)⟩⟩

theorem restrictFactor_surjective {α : Type*} (w : ℕ → α) (n : ℕ) :
    Function.Surjective (restrictFactor w n) := by
  rintro ⟨u, k, rfl⟩
  refine ⟨⟨factor w (n + 1) k, k, rfl⟩, Subtype.ext ?_⟩
  funext i
  rfl

/-- Factor complexity is monotone non-decreasing in word length `n`. -/
theorem complexity_mono {α : Type*} [Finite α] (w : ℕ → α) :
    Monotone (complexity w) := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold complexity
  exact Nat.card_le_card_of_surjective (restrictFactor w n) (restrictFactor_surjective w n)

/-- **Morse–Hedlund stagnation lemma**: if `complexity w (n + 1) = complexity w n` for some `n`,
then every length-`n` factor has a unique right extension, forcing `w` to be eventually periodic. -/
theorem eventuallyPeriodic_of_complexity_eq {α : Type*} [Finite α] {w : ℕ → α} {n : ℕ}
    (heq : complexity w (n + 1) = complexity w n) :
    EventuallyPeriodic w := by
  classical
  have : Fintype (factors w (n + 1)) := Fintype.ofFinite _
  have : Fintype (factors w n) := Fintype.ofFinite _
  have hcard : Fintype.card (factors w (n + 1)) = Fintype.card (factors w n) := by
    simpa only [complexity, Nat.card_eq_fintype_card] using heq
  have hbij : Function.Bijective (restrictFactor w n) :=
    (Fintype.bijective_iff_surjective_and_card (restrictFactor w n)).mpr
      ⟨restrictFactor_surjective w n, hcard⟩
  have hdet : ∀ j k : ℕ, factor w n j = factor w n k → factor w (n + 1) j = factor w (n + 1) k := by
    intro j k hjk
    have hres : restrictFactor w n ⟨factor w (n + 1) j, j, rfl⟩ =
        restrictFactor w n ⟨factor w (n + 1) k, k, rfl⟩ := by
      apply Subtype.ext
      funext i
      exact congrFun hjk i
    exact congrArg Subtype.val (hbij.1 hres)
  have hshift : ∀ j k : ℕ, factor w n j = factor w n k →
      ∀ m : ℕ, factor w n (j + m) = factor w n (k + m) := by
    intro j k hjk m
    induction m with
    | zero => simpa using hjk
    | succ m ih =>
      have hsucc := hdet (j + m) (k + m) ih
      funext i
      have hi := congrFun hsucc i.succ
      simpa only [factor, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using hi
  obtain ⟨j, k, hne, hjk⟩ := Finite.exists_ne_map_eq_of_infinite (factor w n)
  wlog hlt : j < k generalizing j k
  · exact this k j hne.symm hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨j + n, k - j, Nat.sub_pos_of_lt hlt, fun r hr => ?_⟩
  let m := r - (j + n)
  have hm_eq : factor w n (j + m) = factor w n (k + m) := hshift j k hjk m
  have hlast := congrFun (hdet (j + m) (k + m) hm_eq) (Fin.last n)
  simp only [factor, Fin.val_last] at hlast
  have h1 : j + m + n = r := by omega
  have h2 : k + m + n = r + (k - j) := by omega
  rw [h1, h2] at hlast
  exact hlast.symm

/-- **Morse–Hedlund strict growth (`morse_hedlund_strict`)**:
For any infinite word `w : ℕ → α` over a finite alphabet `α`:
1. if `w` is not eventually periodic, then `complexity w` is strictly increasing (`StrictMono`)
   and `n + 1 ≤ complexity w n` for every `n : ℕ`;
2. contrapositively, if `complexity w n ≤ n` for some `n`, then `w` is eventually periodic. -/
theorem morse_hedlund_strict {α : Type*} [Finite α] (w : ℕ → α) :
    (¬ EventuallyPeriodic w →
      StrictMono (complexity w) ∧ ∀ n : ℕ, n + 1 ≤ complexity w n) ∧
    ((∃ n : ℕ, complexity w n ≤ n) → EventuallyPeriodic w) := by
  have hmain : ¬ EventuallyPeriodic w →
      StrictMono (complexity w) ∧ ∀ n : ℕ, n + 1 ≤ complexity w n := by
    intro hnot
    have hstrict : StrictMono (complexity w) := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      refine lt_of_le_of_ne (complexity_mono w (Nat.le_succ n)) ?_
      intro heq
      exact hnot (eventuallyPeriodic_of_complexity_eq heq.symm)
    have hbound : ∀ n : ℕ, n + 1 ≤ complexity w n := by
      intro n
      induction n with
      | zero => rw [complexity_zero]
      | succ k ih =>
        have hlt : complexity w k < complexity w (k + 1) := hstrict (Nat.lt_succ_self k)
        omega
    exact ⟨hstrict, hbound⟩
  refine ⟨hmain, fun ⟨n, hn⟩ => ?_⟩
  by_contra hnot
  have hge := (hmain hnot).2 n
  omega

/-! ### 4B. Two-letter arc readout on `AddCircle (1 : ℝ)` and forward orbit density -/

/-- Canonical fractional-part representative `Phase → ℝ` landing in `[0, 1)`, satisfying
`toUnit (t : Phase) = Int.fract t`. -/
noncomputable def toUnit (y : Phase) : ℝ :=
  Quotient.liftOn' y Int.fract (fun a b hab => by
    have hsub : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.leftRel_apply (s := AddSubgroup.zmultiples (1 : ℝ))).mp hab
    obtain ⟨k, hk⟩ := hsub
    dsimp only at hk
    rw [zsmul_eq_mul, mul_one] at hk
    have hb : b = a + (k : ℝ) := by linarith
    rw [hb, Int.fract_add_intCast])

@[simp] theorem toUnit_coe (t : ℝ) : toUnit (t : Phase) = Int.fract t := rfl

theorem coe_int_eq_zero_phase (k : ℤ) : ((k : ℝ) : Phase) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩

theorem coe_toUnit (y : Phase) : ((toUnit y : ℝ) : Phase) = y := by
  induction y using Quotient.inductionOn' with
  | h t =>
    show ((Int.fract t : ℝ) : Phase) = (t : Phase)
    rw [Int.fract, QuotientAddGroup.mk_sub, coe_int_eq_zero_phase, sub_zero]

theorem toUnit_nonneg (y : Phase) : 0 ≤ toUnit y := by
  induction y using Quotient.inductionOn' with
  | h t => exact Int.fract_nonneg t

theorem toUnit_lt_one (y : Phase) : toUnit y < 1 := by
  induction y using Quotient.inductionOn' with
  | h t => exact Int.fract_lt_one t

/-- Two-letter arc readout on `Phase = AddCircle (1 : ℝ)`: `true` on `[0, c)` and `false` on
`[c, 1)`. Any `0 < c < 1` gives a nontrivial, non-injective collapse readout. -/
noncomputable def arcReadout (c : ℝ) (y : Phase) : Bool :=
  decide (toUnit y < c)

/-- Every nontrivial arc readout (`0 < c < 1`) is a genuine collapse (not injective) and attains
both symbols `true` and `false`. -/
theorem arcReadout_not_injective {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ Function.Injective (arcReadout c) ∧
    arcReadout c ((0 : ℝ) : Phase) = true ∧
    arcReadout c ((c : ℝ) : Phase) = false := by
  have h0 : arcReadout c ((0 : ℝ) : Phase) = true := by
    change decide (toUnit ((0 : ℝ) : Phase) < c) = true
    rw [toUnit_coe, Int.fract_zero]
    exact decide_eq_true hc0
  have hc_fract : Int.fract c = c := Int.fract_eq_self.mpr ⟨hc0.le, hc1⟩
  have h1 : arcReadout c ((c : ℝ) : Phase) = false := by
    change decide (toUnit ((c : ℝ) : Phase) < c) = false
    rw [toUnit_coe, hc_fract]
    exact decide_eq_false (lt_irrefl c)
  have hhalf_fract : Int.fract (c / 2) = c / 2 :=
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hhalf : arcReadout c (((c / 2 : ℝ) : Phase)) = true := by
    change decide (toUnit (((c / 2 : ℝ) : Phase)) < c) = true
    rw [toUnit_coe, hhalf_fract]
    exact decide_eq_true (by linarith)
  have hne : ((0 : ℝ) : Phase) ≠ (((c / 2 : ℝ) : Phase)) := by
    intro heq
    have hfr := congrArg toUnit heq
    simp only [toUnit_coe, Int.fract_zero, hhalf_fract] at hfr
    linarith
  refine ⟨fun hinj => hne (hinj (h0.trans hhalf.symm)), h0, h1⟩

/-- The symbolic itinerary of initial phase `x` under rotation by `θ`, coded by `arcReadout c`. -/
noncomputable def arcItinerary (θ c : ℝ) (x : Phase) : ℕ → Bool :=
  fun k => arcReadout c (orbit θ x (k : ℤ))

/-- Forward orbit density on `[0, 1)`: reusing `NestedPulseClock.expandCollapse_log_dense_interval`,
for any irrational `θ`, any initial phase `x`, and any nonempty open subinterval `(a, b) ⊆ [0, 1]`,
some nonnegative iterate `m : ℕ` lands in `(a, b)`. -/
theorem irrational_forward_orbit_dense {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, a < toUnit (orbit θ x (m : ℤ)) ∧ toUnit (orbit θ x (m : ℤ)) < b := by
  induction x using Quotient.inductionOn' with
  | h x₀ =>
    let α : ℝ := Int.fract θ
    have hα_irr : Irrational α := by
      dsimp [α]
      rw [Int.fract]
      exact hθ.sub_intCast ⌊θ⌋
    have hα_pos : 0 < α :=
      lt_of_le_of_ne (Int.fract_nonneg θ) (fun h => hα_irr.ne_zero h.symm)
    have hα_div : Irrational (α / 1) := by simpa using hα_irr
    obtain ⟨m, n, hlo, hhi⟩ :=
      expandCollapse_log_dense_interval hα_pos zero_lt_one hα_div
        (show a - Int.fract x₀ < b - Int.fract x₀ by linarith)
    let y : ℝ := Int.fract x₀ + (m : ℝ) * α - (n : ℝ)
    have hy_lo : a < y := by dsimp [y]; linarith
    have hy_hi : y < b := by dsimp [y]; linarith
    have hy_fract : Int.fract y = y :=
      Int.fract_eq_self.mpr ⟨le_trans ha hy_lo.le, lt_of_lt_of_le hy_hi hb⟩
    have horb : orbit θ (x₀ : Phase) (m : ℤ) = ((x₀ + (m : ℝ) * θ : ℝ) : Phase) := by
      change (x₀ : Phase) + (m : ℤ) • (θ : Phase) = _
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      congr 1
      rw [zsmul_eq_mul, Int.cast_natCast]
    have hsum : x₀ + (m : ℝ) * θ = y + ((⌊x₀⌋ + (m : ℤ) * ⌊θ⌋ + (n : ℤ) : ℤ) : ℝ) := by
      dsimp [y, α]
      simp only [Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
    refine ⟨m, ?_, ?_⟩
    · rw [horb, toUnit_coe, hsum, Int.fract_add_intCast, hy_fract]
      exact hy_lo
    · rw [horb, toUnit_coe, hsum, Int.fract_add_intCast, hy_fract]
      exact hy_hi

/-- **Recurrence is not return in time (`recurrence_not_return`)**:
For any irrational rotation `θ`, any initial phase `x`, any readout `R`, and any tolerance `ε > 0`,
there is a strictly positive step `k > 0` at which the phase recurs within `ε` of `x` in `[0, 1)`,
yet the phase is never identical to `x` and the cumulative record strictly extends the initial
record (never returning to it). -/
theorem recurrence_not_return {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    {Code : Type*} (R : Phase → Code) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      |toUnit (orbit θ x (k : ℤ)) - toUnit x| < ε ∧
      orbit θ x (k : ℤ) ≠ x ∧
      recordHistory (rot θ) R 0 x <+: recordHistory (rot θ) R k x ∧
      ¬ (recordHistory (rot θ) R k x <+: recordHistory (rot θ) R 0 x) := by
  let u₀ : ℝ := toUnit x
  have hu₀_nn : 0 ≤ u₀ := toUnit_nonneg x
  have hu₀_lt : u₀ < 1 := toUnit_lt_one x
  let a : ℝ := max 0 (u₀ - ε / 2)
  let b : ℝ := min 1 (u₀ + ε / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨m, hm_lo, hm_hi⟩ := irrational_forward_orbit_dense hθ (rot θ x) ha0 hab hb1
  refine ⟨m + 1, Nat.succ_pos m, ?_, ?_, ?_, ?_⟩
  · have hstep : orbit θ x ((m + 1 : ℕ) : ℤ) = orbit θ (rot θ x) (m : ℤ) := by
      rw [Nat.cast_succ, add_comm, orbit_add]
      simp [rot, orbit]
    rw [hstep, abs_lt]
    have ha_ge : u₀ - ε / 2 ≤ a := le_max_right _ _
    have hb_le : b ≤ u₀ + ε / 2 := min_le_right _ _
    constructor <;> linarith
  · intro heq
    have h0 := incommensurate_orbit_injective hθ x (heq.trans (orbit_zero θ x).symm)
    omega
  · exact (record_prefix_arrow (rot θ) R x (Nat.succ_pos m)).1
  · exact (record_prefix_arrow (rot θ) R x (Nat.succ_pos m)).2.1

/-- **Irrational record never saturates (`irrational_record_never_saturates`)**:
For any irrational rotation `θ`, any nontrivial arc readout `arcReadout c` (`0 < c < 1`), and any
initial phase `x : Phase`:
1. the symbolic itinerary `arcItinerary θ c x` is never eventually periodic;
2. its factor complexity `complexity (arcItinerary θ c x)` is strictly increasing (`StrictMono`);
3. `n + 1 ≤ complexity (arcItinerary θ c x) n` for all `n : ℕ`.

*Flag*: persistence requires (i) irrational `θ`, (ii) a nontrivial arc `0 < c < 1`, and
(iii) unbounded record length `n` (contrast `commensurate_record_saturates` and
`finite_storage_saturates`). -/
theorem irrational_record_never_saturates {θ c : ℝ} (hθ : Irrational θ)
    (hc0 : 0 < c) (hc1 : c < 1) (x : Phase) :
    ¬ EventuallyPeriodic (arcItinerary θ c x) ∧
    StrictMono (complexity (arcItinerary θ c x)) ∧
    ∀ n : ℕ, n + 1 ≤ complexity (arcItinerary θ c x) n := by
  have hnot : ¬ EventuallyPeriodic (arcItinerary θ c x) := by
    rintro ⟨N, p, hp, hper⟩
    let x₀ : Phase := orbit θ x (N : ℤ)
    let δ : ℝ := (p : ℝ) * θ
    have hδ_irr : Irrational δ := by
      have hp_ne : ((p : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have := hθ.ratCast_mul (show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne')
      simpa [δ] using this
    let d : ℝ := Int.fract δ
    have hd_irr : Irrational d := by
      dsimp [d]
      rw [Int.fract]
      exact hδ_irr.sub_intCast ⌊δ⌋
    have hd0 : 0 < d := lt_of_le_of_ne (Int.fract_nonneg δ) (fun h => hd_irr.ne_zero h.symm)
    have hd1 : d < 1 := Int.fract_lt_one δ
    let a : ℝ := max 0 (c - d)
    let b : ℝ := min c (1 - d)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := (min_le_left _ _).trans hc1.le
    have hab : a < b := by
      dsimp [a, b]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨hc0, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := irrational_forward_orbit_dense hθ x₀ ha0 hab hb1
    set u : ℝ := toUnit (orbit θ x₀ (m : ℤ))
    have hu_pos : 0 < u := lt_of_le_of_lt ha0 hm_lo
    have hu_lt_c : u < c := lt_of_lt_of_le hm_hi (min_le_left _ _)
    have hud_gt_c : c < u + d := by
      have : c - d ≤ a := le_max_right _ _
      linarith
    have hud_lt_one : u + d < 1 := by
      have : b ≤ 1 - d := min_le_right _ _
      linarith
    have hEq := hper (N + m) (Nat.le_add_right N m)
    -- Left side: `arcReadout c (orbit θ x (N + m))` is `true` since `u < c`.
    have horb_m : orbit θ x ((N + m : ℕ) : ℤ) = orbit θ x₀ (m : ℤ) := by
      rw [Nat.cast_add, orbit_add]
    have hleft : arcItinerary θ c x (N + m) = true := by
      simp only [arcItinerary, horb_m, arcReadout]
      exact decide_eq_true hu_lt_c
    -- Right side: `toUnit (orbit θ x (N + m + p)) = u + d > c`, so `arcReadout c` is `false`.
    have horb_mp : orbit θ x ((N + m + p : ℕ) : ℤ) =
        orbit θ x₀ (m : ℤ) + (δ : Phase) := by
      rw [Nat.cast_add, orbit_add, horb_m]
      change orbit θ x₀ (m : ℤ) + (p : ℤ) • (θ : Phase) = _
      congr 1
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast]
    have htoUnit_shift : toUnit (orbit θ x₀ (m : ℤ) + (δ : Phase)) = u + d := by
      have hrep : orbit θ x₀ (m : ℤ) = (u : Phase) := (coe_toUnit (orbit θ x₀ (m : ℤ))).symm
      rw [hrep, ← QuotientAddGroup.mk_add, toUnit_coe]
      have hδ_eq : u + δ = (u + d) + (⌊δ⌋ : ℝ) := by
        dsimp [d]
        rw [Int.fract]
        ring
      rw [hδ_eq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, hud_lt_one⟩
    have hright : arcItinerary θ c x (N + m + p) = false := by
      simp only [arcItinerary, horb_mp, arcReadout, htoUnit_shift]
      exact decide_eq_false (not_lt.mpr hud_gt_c.le)
    rw [hleft, hright] at hEq
    exact Bool.false_ne_true hEq
  exact ⟨hnot, (morse_hedlund_strict (arcItinerary θ c x)).1 hnot⟩

/-! ### 4C. Exact Sturmian complexity `p(n) = n + 1` for `c = Int.fract θ` -/

/-- **Sturmian complexity (`sturmian_complexity`)**:
For the canonical Sturmian arc readout `c = Int.fract θ` of an irrational rotation `θ`, the factor
complexity of the itinerary is *exact*: `complexity (arcItinerary θ (Int.fract θ) x) n = n + 1`
for every `n : ℕ`. -/
theorem sturmian_complexity {θ : ℝ} (hθ : Irrational θ) (x : Phase) (n : ℕ) :
    complexity (arcItinerary θ (Int.fract θ) x) n = n + 1 := by
  classical
  let α : ℝ := Int.fract θ
  have hα_irr : Irrational α := by
    dsimp [α]
    rw [Int.fract]
    exact hθ.sub_intCast ⌊θ⌋
  have hα0 : 0 < α := lt_of_le_of_ne (Int.fract_nonneg θ) (fun h => hα_irr.ne_zero h.symm)
  have hα1 : α < 1 := Int.fract_lt_one θ
  have hge : n + 1 ≤ complexity (arcItinerary θ α x) n :=
    (irrational_record_never_saturates hθ hα0 hα1 x).2.2 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact complexity_zero _
  refine le_antisymm ?_ hge
  -- Partition `[0, 1)` by the `n + 1` breakpoints `b j = Int.fract ((1 - j) * α)`.
  let b : Fin (n + 1) → ℝ := fun j => Int.fract ((1 - (j.val : ℝ)) * α)
  let bin : ℝ → ℕ := fun u => (Finset.univ.filter (fun j : Fin (n + 1) => b j ≤ u)).card
  have hb1 : b ⟨1, Nat.succ_lt_succ hn⟩ = 0 := by
    simp [b]
  have hbin_pos : ∀ u : ℝ, 0 ≤ u → 1 ≤ bin u := by
    intro u hu
    refine Finset.card_pos.mpr ⟨⟨1, Nat.succ_lt_succ hn⟩, ?_⟩
    simp [hb1, hu]
  have hbin_le : ∀ u : ℝ, bin u ≤ n + 1 := fun u =>
    (Finset.card_filter_le _ _).trans (by simp)
  -- Two points in `[0, 1)` in the same bin have no breakpoint in `(u, v]`, hence equal length-`n`
  -- Sturmian codes.
  have hsame_bin : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v < 1 → bin u = bin v →
      ∀ i : Fin n, decide (Int.fract (u + (i.val : ℝ) * α) < α) =
        decide (Int.fract (v + (i.val : ℝ) * α) < α) := by
    intro u v hu huv hv hbin i
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    have hsub : Finset.univ.filter (fun j : Fin (n + 1) => b j ≤ u) ⊆
        Finset.univ.filter (fun j : Fin (n + 1) => b j ≤ v) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans huv
    have hset_eq : Finset.univ.filter (fun j : Fin (n + 1) => b j ≤ u) =
        Finset.univ.filter (fun j : Fin (n + 1) => b j ≤ v) :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hbin.symm)
    have hno_bp : ∀ j : Fin (n + 1), ¬ (u < b j ∧ b j ≤ v) := by
      intro j ⟨hju, hjv⟩
      have hmem : j ∈ Finset.univ.filter (fun j : Fin (n + 1) => b j ≤ v) := by simp [hjv]
      rw [← hset_eq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      linarith
    -- First show `⌊u + i * α⌋ = ⌊v + i * α⌋` (no integer lies in `(u + i * α, v + i * α]`).
    let A : ℝ := u + (i.val : ℝ) * α
    let B : ℝ := v + (i.val : ℝ) * α
    have hfloor : ⌊A⌋ = ⌊B⌋ := by
      have hle : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono (by dsimp [A, B]; linarith)
      refine le_antisymm hle ?_
      by_contra hlt_fl
      push Not at hlt_fl
      have hA_lt : A < (⌊B⌋ : ℝ) := by
        have h1 : A < (⌊A⌋ : ℝ) + 1 := Int.lt_floor_add_one A
        have h2 : (⌊A⌋ : ℝ) + 1 ≤ (⌊B⌋ : ℝ) := by exact_mod_cast (show ⌊A⌋ + 1 ≤ ⌊B⌋ by omega)
        linarith
      have hB_ge : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
      let t : ℝ := (⌊B⌋ : ℝ) - (i.val : ℝ) * α
      have ht_lo : u < t := by dsimp [t, A] at *; linarith
      have ht_hi : t ≤ v := by dsimp [t, B] at *; linarith
      have ht_fract : Int.fract t = t :=
        Int.fract_eq_self.mpr ⟨le_trans hu ht_lo.le, lt_of_le_of_lt ht_hi hv⟩
      have hbp : b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = t := by
        dsimp [b]
        have hrew : (1 - ((i.val + 1 : ℕ) : ℝ)) * α = t + ((-⌊B⌋ : ℤ) : ℝ) := by
          dsimp [t]
          push_cast
          ring
        rw [hrew, Int.fract_add_intCast, ht_fract]
      exact hno_bp ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨hbp ▸ ht_lo, hbp ▸ ht_hi⟩
    -- Second, no `⌊A⌋ + α` lies in `(A, B]`, so `Int.fract A < α ↔ Int.fract B < α`.
    have hfrA_lt_B : Int.fract A < Int.fract B := by
      simp only [Int.fract, hfloor, A, B]
      linarith
    have hiff : Int.fract A < α ↔ Int.fract B < α := by
      constructor
      · intro hA
        by_contra hB
        push Not at hB
        let t : ℝ := (⌊A⌋ : ℝ) + α - (i.val : ℝ) * α
        have ht_lo : u < t := by
          have : A < (⌊A⌋ : ℝ) + α := by simp only [Int.fract] at hA; linarith
          dsimp [t, A] at *; linarith
        have ht_hi : t ≤ v := by
          have : (⌊A⌋ : ℝ) + α ≤ B := by simp only [Int.fract, ← hfloor] at hB; linarith
          dsimp [t, B] at *; linarith
        have ht_fract : Int.fract t = t :=
          Int.fract_eq_self.mpr ⟨le_trans hu ht_lo.le, lt_of_le_of_lt ht_hi hv⟩
        have hbp : b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = t := by
          dsimp [b]
          have hrew : (1 - (i.val : ℝ)) * α = t + ((-⌊A⌋ : ℤ) : ℝ) := by
            dsimp [t]
            push_cast
            ring
          rw [hrew, Int.fract_add_intCast, ht_fract]
        exact hno_bp ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨hbp ▸ ht_lo, hbp ▸ ht_hi⟩
      · intro hB
        exact hfrA_lt_B.trans hB
    change decide (Int.fract A < α) = decide (Int.fract B < α)
    simp only [decide_eq_decide]
    exact hiff
  -- Map each factor index `k` to its bin in `Fin (n + 1)` and show factors factor through bins.
  have hcode_eq : ∀ k : ℕ, ∀ i : Fin n,
      arcItinerary θ α x (k + i.val) =
        decide (Int.fract (toUnit (orbit θ x (k : ℤ)) + (i.val : ℝ) * α) < α) := by
    intro k i
    simp only [arcItinerary, arcReadout]
    have horb : orbit θ x ((k + i.val : ℕ) : ℤ) =
        ((toUnit (orbit θ x (k : ℤ)) + (i.val : ℝ) * α : ℝ) : Phase) := by
      rw [Nat.cast_add, orbit_add]
      have hrep : orbit θ x (k : ℤ) = ((toUnit (orbit θ x (k : ℤ)) : ℝ) : Phase) :=
        (coe_toUnit (orbit θ x (k : ℤ))).symm
      have hθ_rep : (θ : Phase) = (α : Phase) := by
        dsimp [α]
        rw [Int.fract, QuotientAddGroup.mk_sub, coe_int_eq_zero_phase, sub_zero]
      change orbit θ x (k : ℤ) + (i.val : ℤ) • (θ : Phase) = _
      conv_lhs => rw [hrep, hθ_rep]
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      congr 1
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [horb, toUnit_coe]
  let binFin : factors (arcItinerary θ α x) n → Fin (n + 1) := fun f =>
    let k := Classical.choose f.2
    let u := toUnit (orbit θ x (k : ℤ))
    ⟨bin u - 1, by
      have h1 := hbin_pos u (toUnit_nonneg _)
      have h2 := hbin_le u
      omega⟩
  have hbinFin_inj : Function.Injective binFin := by
    intro f₁ f₂ heq
    let k₁ := Classical.choose f₁.2
    let k₂ := Classical.choose f₂.2
    let u₁ := toUnit (orbit θ x (k₁ : ℤ))
    let u₂ := toUnit (orbit θ x (k₂ : ℤ))
    have hbin_eq : bin u₁ = bin u₂ := by
      have hv : bin u₁ - 1 = bin u₂ - 1 := congrArg Fin.val heq
      have h1 := hbin_pos u₁ (toUnit_nonneg _)
      have h2 := hbin_pos u₂ (toUnit_nonneg _)
      omega
    have hk₁ : factor (arcItinerary θ α x) n k₁ = f₁.1 := Classical.choose_spec f₁.2
    have hk₂ : factor (arcItinerary θ α x) n k₂ = f₂.1 := Classical.choose_spec f₂.2
    apply Subtype.ext
    rw [← hk₁, ← hk₂]
    funext i
    simp only [factor, hcode_eq]
    rcases le_total u₁ u₂ with hle | hle
    · exact hsame_bin u₁ u₂ (toUnit_nonneg _) hle (toUnit_lt_one _) hbin_eq i
    · exact (hsame_bin u₂ u₁ (toUnit_nonneg _) hle (toUnit_lt_one _) hbin_eq.symm i).symm
  unfold complexity
  simpa using Nat.card_le_card_of_injective binFin hbinFin_inj

/-! ### 4D. Contrast: rational rotation saturates, and finite storage saturates -/

/-- **Commensurate record saturates (`commensurate_record_saturates`)**:
For any rational rotation angle `θ = (q : ℝ)`, any initial phase `x`, and *any* finite-alphabet
readout `R : Phase → α`, the itinerary `w k = R (orbit (q : ℝ) x k)` is periodic of period
dividing `q.den`:
1. `EventuallyPeriodic w`;
2. `complexity w n ≤ q.den` for every `n : ℕ` (bounded complexity);
3. `complexity w n = complexity w q.den` for every `n ≥ q.den` (the arrow stalls completely:
   nothing new is recorded past length `q.den`). -/
theorem commensurate_record_saturates {α : Type*} [Finite α]
    (q : ℚ) (x : Phase) (R : Phase → α) :
    let w : ℕ → α := fun k => R (orbit (q : ℝ) x (k : ℤ))
    EventuallyPeriodic w ∧
    (∀ n : ℕ, complexity w n ≤ q.den) ∧
    (∀ n : ℕ, q.den ≤ n → complexity w n = complexity w q.den) := by
  dsimp only
  set w : ℕ → α := fun k => R (orbit (q : ℝ) x (k : ℤ))
  have hcomm := commensurate_orbit_periodic q x
  have hp_pos : 0 < q.den := hcomm.1
  have hw_per : ∀ k : ℕ, w (k + q.den) = w k := by
    intro k
    dsimp [w]
    exact congrArg R (hcomm.2.1 (k : ℤ))
  have hev : EventuallyPeriodic w := ⟨0, q.den, hp_pos, fun k _ => hw_per k⟩
  have hw_mod : ∀ k : ℕ, w k = w (k % q.den) := by
    intro k
    have hdiv : ∀ m : ℕ, w (k % q.den + m * q.den) = w (k % q.den) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, hw_per, ih]
    have hdecomp : k = k % q.den + (k / q.den) * q.den := by
      rw [mul_comm, add_comm]
      exact (Nat.div_add_mod k q.den).symm
    conv_lhs => rw [hdecomp]
    exact hdiv (k / q.den)
  have hle : ∀ n : ℕ, complexity w n ≤ q.den := by
    intro n
    let g : Fin q.den → factors w n := fun r => ⟨factor w n r.val, r.val, rfl⟩
    have hg_surj : Function.Surjective g := by
      rintro ⟨u, k, rfl⟩
      refine ⟨⟨k % q.den, Nat.mod_lt k hp_pos⟩, Subtype.ext ?_⟩
      funext i
      dsimp [g, factor]
      rw [hw_mod (k % q.den + i.val), hw_mod (k + i.val), Nat.mod_add_mod]
    unfold complexity
    simpa using Nat.card_le_card_of_surjective g hg_surj
  have hstep : ∀ n : ℕ, q.den ≤ n → complexity w (n + 1) = complexity w n := by
    intro n hn
    have hrinj : Function.Injective (restrictFactor w n) := by
      rintro ⟨u₁, k₁, rfl⟩ ⟨u₂, k₂, rfl⟩ heq
      have hpre : factor w n k₁ = factor w n k₂ := by
        funext i
        exact congrFun (congrArg Subtype.val heq) i
      apply Subtype.ext
      funext i
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | hlast
      · exact congrFun hpre ⟨i.val, hlt⟩
      · dsimp [factor]
        rw [hlast]
        have hsub_lt : n - q.den < n := Nat.sub_lt (lt_of_lt_of_le hp_pos hn) hp_pos
        have h1 : k₁ + n = (k₁ + (n - q.den)) + q.den := by omega
        have h2 : k₂ + n = (k₂ + (n - q.den)) + q.den := by omega
        rw [h1, h2, hw_per, hw_per]
        exact congrFun hpre ⟨n - q.den, hsub_lt⟩
    unfold complexity
    exact Nat.card_congr (Equiv.ofBijective (restrictFactor w n)
      ⟨hrinj, restrictFactor_surjective w n⟩)
  have hconst : ∀ n : ℕ, q.den ≤ n → complexity w n = complexity w q.den := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, hstep (q.den + m) (Nat.le_add_right _ _)]
      exact ih (Nat.le_add_right _ _)
  exact ⟨hev, hle, hconst⟩

/-- **Finite-storage caveat (`finite_storage_saturates`)**:
If a record channel maps states into a fixed finite storage type `Storage` (say of capacity
`Nat.card Storage`), then no matter how complex or incommensurate the underlying oscillator is,
the number of distinguishable records never exceeds `Nat.card Storage`. Reuses
`DataProcessingCount.card_range_le_codomain` (and `StructureBeforeClock.record_capacity_bound`
for finite-tick prefixes). Thus unbounded record length is an essential hypothesis of
`irrational_record_never_saturates`. -/
theorem finite_storage_saturates {S Storage : Type*} [Fintype Storage]
    (store : ℕ → S → Storage) (s : S) :
    ∀ n : ℕ, Nat.card (Set.range (fun k : Fin n => store k.val s)) ≤ Fintype.card Storage := by
  intro n
  classical
  have h := DataProcessingCount.card_range_le_codomain (fun k : Fin n => store k.val s)
  simpa only [Nat.card_eq_fintype_card] using h

end ComplexityAndPersistence

/-! ## 5. Summary theorem and nested-pulse instance -/

section Summary

/-- **Oscillators + change generate a persistent arrow of time (`oscillators_change_arrow`)**:
Bundles the three distinct components on `Phase = AddCircle (1 : ℝ)` with a nontrivial arc readout
`arcReadout c` (`0 < c < 1`), contrasting irrational `θ` with rational `q : ℚ`:
1. **Order (from incommensurate oscillators, no external clock)**: `orbit θ x` is injective and
   `orbitLt θ x` defines a linear order on `OrbitSet θ x` uniquely characterized by `rotStep θ x`.
2. **No direction (from reversible oscillation alone)**: `rot (-θ)` has the same orbit with the
   exact reverse order, conjugated by the involution `reflectOrbit θ x`, and `rotBulk θ` forbids
   `ExitWithoutReturn` everywhere (`NoReentry.group_no_exit`).
3. **Direction (from irreversible recording)**: `recordHistory (rot θ) (arcReadout c) · x` grows
   by strict prefixes; reversing the recording step has no left inverse in `PrefixMonoid`
   (`NoReentry.exit_step_not_left_invertible`) and `arcReadout c` itself has no left inverse;
   prefix growth uniquely selects the forward order `orbitLt θ x` over its mirror `orbitLt (-θ) x`.
4. **Persistence (from incommensurability + unbounded record length)**: for irrational `θ`,
   `complexity (arcItinerary θ c x)` is strictly increasing (`≥ n + 1` for all `n`); for any
   rational `q`, `complexity (arcItinerary (q : ℝ) c x)` is bounded by `q.den` and stalls for all
   `n ≥ q.den`. -/
theorem oscillators_change_arrow {θ c : ℝ} (hθ : Irrational θ) (hc0 : 0 < c) (hc1 : c < 1)
    (x : Phase) (q : ℚ) :
    -- (1) Order from irrational oscillator
    (Function.Injective (orbit θ x) ∧
      letI := orbitLinearOrder hθ x
      ∀ y z : OrbitSet θ x, y < z ↔ orbitLt θ x y z) ∧
    -- (2) No direction from reversible oscillation (mirror + group no-exit)
    ((∀ y z : OrbitSet θ x,
        orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ y z : OrbitSet θ x,
        orbitLt θ x (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ C : Set Phase, ¬ ExitWithoutReturn (rotBulk θ) C)) ∧
    -- (3) Direction from recording (strict prefix + no left inverse + mirror broken)
    ((∀ m n : ℕ, m < n →
        recordHistory (rot θ) (arcReadout c) m x <+: recordHistory (rot θ) (arcReadout c) n x ∧
        ¬ (recordHistory (rot θ) (arcReadout c) n x <+: recordHistory (rot θ) (arcReadout c) m x)) ∧
      (∀ m' : PrefixMonoid Phase Bool, m' * PrefixMonoid.recStep (rot θ) (arcReadout c) ≠ 1) ∧
      (¬ ∃ inv : Bool → Phase, Function.LeftInverse inv (arcReadout c)) ∧
      (∀ m n : ℕ,
        orbitLt θ x (orbitNat θ x m) (orbitNat θ x n) ↔
          (recordHistory (rot θ) (arcReadout c) m x <+: recordHistory (rot θ) (arcReadout c) n x ∧
           recordHistory (rot θ) (arcReadout c) m x ≠ recordHistory (rot θ) (arcReadout c) n x)) ∧
      (¬ ∀ m n : ℕ,
        (recordHistory (rot θ) (arcReadout c) m x <+: recordHistory (rot θ) (arcReadout c) n x ∧
         recordHistory (rot θ) (arcReadout c) m x ≠ recordHistory (rot θ) (arcReadout c) n x) →
        orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n)))) ∧
    -- (4) Persistence for irrational θ vs saturation for rational q
    ((StrictMono (complexity (arcItinerary θ c x)) ∧
        ∀ n : ℕ, n + 1 ≤ complexity (arcItinerary θ c x) n) ∧
      ((∀ n : ℕ, complexity (arcItinerary (q : ℝ) c x) n ≤ q.den) ∧
        ∀ n : ℕ, q.den ≤ n →
          complexity (arcItinerary (q : ℝ) c x) n = complexity (arcItinerary (q : ℝ) c x) q.den)) := by
  have hord := order_from_oscillators hθ x
  have hmir := reversible_order_has_mirror hθ x
  have hcol := (arcReadout_not_injective hc0 hc1).1
  have hrec := record_arrow_needs_erasure (rot θ) (arcReadout c) hcol
  have harr := arrow_from_change hθ x (arcReadout c)
  have hirr := irrational_record_never_saturates hθ hc0 hc1 x
  have hrat := commensurate_record_saturates q x (arcReadout c)
  refine ⟨⟨incommensurate_orbit_injective hθ x, hord.1⟩,
    ⟨hmir.2.2.1, hmir.2.2.2.1.2.2.2, fun C => (hmir.2.2.2.2.2 C).1⟩,
    ⟨fun m n hmn => ⟨(record_prefix_arrow (rot θ) (arcReadout c) x hmn).1,
        (record_prefix_arrow (rot θ) (arcReadout c) x hmn).2.1⟩,
      hrec.2.1, hrec.2.2.1, harr.1, harr.2⟩,
    ⟨⟨hirr.2.1, hirr.2.2⟩, ⟨hrat.2.1, hrat.2.2⟩⟩⟩

/-- Concrete nested-pulse instantiation using `NestedPulseClock.two_three_irrational_ratio`
(`θ = Real.log 3 / Real.log 2`) and the half-circle arc `c = 1 / 2`: the doubling/tripling
oscillator ratio generates a strict metatime order, admits a reversible mirror with no group exit,
acquires a unique direction under irreversible recording, and never stalls (with exact Sturmian
complexity `n + 1` under the Sturmian arc `Int.fract (Real.log 3 / Real.log 2)`). -/
theorem two_three_oscillator_arrow (x : Phase) (q : ℚ) :
    let θ := Real.log 3 / Real.log 2
    (Function.Injective (orbit θ x) ∧
      StrictMono (complexity (arcItinerary θ (1 / 2) x)) ∧
      (∀ n : ℕ, n + 1 ≤ complexity (arcItinerary θ (1 / 2) x) n) ∧
      (∀ n : ℕ, complexity (arcItinerary θ (Int.fract θ) x) n = n + 1) ∧
      (∀ n : ℕ, q.den ≤ n →
        complexity (arcItinerary (q : ℝ) (1 / 2) x) n =
          complexity (arcItinerary (q : ℝ) (1 / 2) x) q.den)) := by
  dsimp only
  have hθ := two_three_irrational_ratio
  have hmain := oscillators_change_arrow hθ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) x q
  exact ⟨hmain.1.1, hmain.2.2.2.1.1, hmain.2.2.2.1.2,
    fun n => sturmian_complexity hθ x n, hmain.2.2.2.2.2⟩

end Summary

end Unification.OscillatorArrow
