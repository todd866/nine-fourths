import Unification.S3Closure

/-!
# S³ Closure No-Go Without Compact Type (SO(4)-invariant norms)

"2D" and "3D" name the **record domain** (S² and S³), never the system. The 3D field on S³ is
the record of a high-dimensional whole, not the whole; the theorem says that no
finite-dimensional Lie algebra is a faithful model of that record once the norms are coupled to
the symmetry, compact type or not. Text proof: `turbulence-ninefourths/docs/S3_NONCOMPACT_PROOF.md`
(hostile-reviewed, revised; verdict NO-GO FOR SO(4)-INVARIANT NORMS).

`Unification.S3Closure.s3_no_compact_closure` assumes a positive **ad-invariant** inner product
on every `g_N`. Here that hypothesis is replaced by hypothesis 0 of the text: `SO(4)` acts on
`g_N` by Lie automorphisms that are **isometries** of the inner product (`act_isometry`);
ad-invariance is not assumed, so `g_N` may have any radical, of any derived length.

## The class (`GeneralClosure`)

A sequence of finite-dimensional real inner-product spaces `g_N` with a Lie bracket `br_N`
(bilinear, alternating, Jacobi), `G` acting by Lie automorphisms that preserve the inner product,
and linear maps `p_N : X → g_N` that are equivariant, surjective, asymptotically
bracket-consistent (`‖p_N[f,f'] − [p_N f, p_N f']‖ → 0`, the length-2 word only) and
`L²`-convergent (`‖p_N f‖ → ‖f‖`).

## Machine-checked here

Stage 1 (algebraic core):
- `eq_bot_of_le_span_lie`, `LieSubalgebra.eq_bot_of_perfect`, `cross_copy_eq_zero`: a solvable
  Lie algebra (or solvable ideal) contains no nonzero subspace lying in the span of its own
  brackets; in particular no nonzero perfect subalgebra and no copy of `so(3) ≅ su(2)` (the
  cross product, scaled by any `c ≠ 0`; auxiliary, not used by the main theorem).
- `kappa_eight_one_seven`, `kappa_down`, `kappa_up`: the vector-operator coefficient of text §5,
  `κ(8,1,7) = −1/8`, `κ(a,1,a−1) = −1/a` (`a ≥ 2`), `κ(a,1,a+1) = 1/(a+1)`, all nonzero.
- `dimT_highType`, `type_maps_into_of_finrank`, `high_mem_radical`: `(2·8+1)(2·7+1) = 255 > 248`;
  a type of dimension `> B` cannot embed in a quotient of dimension `≤ B`, so the `(8,7)` type
  lies in the radical, for every `N` (text §4).

Structure used on the way (text §2–§3, §6):
- `radical_map_mem`: the solvable radical is characteristic (Mathlib's `LieAlgebra.radical`, the
  maximal solvable ideal), so `SO(4)` preserves it (text §2 (i)).
- `finrank_levi_le_dimSum`, `finrank_levi_le_248`: the **Levi quotient** `g_N / rad g_N` has
  dimension at most the total dimension of the record types not sent into the radical, hence at
  most `248` under the named input (text §3, Theorem 3). No Levi subalgebra is assumed or built.
- `mN_le_orthogonal`, `dichotomy`: an invariant inner product makes the image `k_N` of the Killing
  type orthogonal to the image of all other types, and every invariant subspace of `g_N` either
  contains `k_N` or is orthogonal to it (text §6; the only use of hypothesis 0).
- `eventually_kN_le`: bracket consistency plus `L²` convergence force every invariant subspace
  that contains `[p_N u, p_N v]` to contain `k_N`, for all large `N`, whenever `[u, v]` has a
  nonzero Killing component.

Stage 2:
- `s3_no_closure_general'` (**main theorem, narrowest input**): no closure family on the S³ record
  model, given `MultiplicityOne`, `KillingPairing` and `LeviExcludes`.
- `s3_no_closure_general` (**corollary**): the same from `LeviInput`, via
  `LeviInput.toLeviExcludes` (through `finrank_levi_le_248`).

## Departure from the text in §7 (stronger, shorter route)

Text §7 identifies the bracket on `k_N` as `c_N ×` (cross product) with `c_N ↛ 0`, so
`k_N ≅ su(2)`. Here, instead: the span `[k_N, k_N]` of brackets of `k_N` is an invariant subspace,
so (by the dichotomy) it contains `k_N` or is orthogonal to it; the Killing word `[E₁, E₂]` and
`L²` convergence exclude the second for large `N`. So `k_N ⊆ [k_N, k_N]`, which with `k_N ≠ 0` and
`k_N ⊆ rad g_N` contradicts solvability (`eq_bot_of_le_span_lie`). No `Hom(Λ²U_{0,1}, U_{0,1})`
computation is needed.

## Named inputs (each strictly weaker than the theorem: the record-side inputs mention no closure
family; the closure-side inputs constrain each `g_N` separately and say nothing about convergence)

- `MultiplicityOne` (record side, text (I1)): the types are independent and every invariant
  subspace of the record is the sum of the types it contains.
- `KillingPairing` (record side, text §1 convention, §5 and §7): two Killing fields with nonzero
  bracket in the Killing type, and two fields of type `(8,7)` whose bracket has a nonzero Killing
  component. The projector identity behind the second, `P Σ P = κ P J P` with `κ = −1/8` on the
  rational module spin 8 ⊗ spin 1 → spin 7, is `Unification.S3Kappa.projector_identity`. The step
  from that identity to the field `cross` still needs the vector fields on S³ (text §5.1 and the
  Peter–Weyl identification of the type); see `Unification.S3Kappa.killingComponent_ne_zero`.
- **`LeviExcludes` (narrowest closure-side input):** for each `N` separately, the Levi quotient
  `g_N / rad g_N` admits no injective `SO(4)`-equivariant embedding of the type `(8,7)`
  (dimension `255`). A condition on `(g_N, br_N, act_N)` alone, not mentioning `p_N`; it holds
  whenever every Levi quotient has dimension `≤ 254` (`LeviExcludes.of_finrank_lt`), e.g. for
  solvable `g_N`, so it does not entail `False` on its own.
- `LeviInput` (stronger, classical; text §3 + `S3_NOGO_PROOF.md` §5.3 + Killing–Cartan): the
  record types not sent into the radical form a classical-or-exceptional content. It implies
  `LeviExcludes` (`LeviInput.toLeviExcludes`).
-/

namespace Unification.S3ClosureGeneral

open Filter Topology Unification.S3Closure Module

/-! ## Stage 1(a): solvable Lie algebras contain no perfect pieces -/

section Solvable

open LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Stage 1(a), core.** Inside a solvable ideal `I`, a submodule `K` that lies in the span of
its own brackets is zero: by induction `K` lies in every term of the derived series of `I`, and
some term is `⊥`. -/
theorem eq_bot_of_le_span_lie (I : LieIdeal R L) [IsSolvable I] (K : Submodule R L)
    (hKI : ∀ x ∈ K, x ∈ I)
    (hK : K ≤ Submodule.span R {w | ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ = w}) : K = ⊥ := by
  have key : ∀ n, ∀ x ∈ K, x ∈ derivedSeriesOfIdeal R L n I := by
    intro n
    induction n with
    | zero => simpa using hKI
    | succ n ih =>
      intro x hx
      have hle : Submodule.span R {w | ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ = w} ≤
          (derivedSeriesOfIdeal R L (n + 1) I).toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie (ih a ha) (ih b hb)
      exact hle (hK hx)
  obtain ⟨n, hn⟩ := IsSolvable.solvable (R := R) (L := I)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine eq_bot_iff.2 fun x hx => ?_
  have := key n x hx
  rw [hn, LieSubmodule.mem_bot] at this
  exact (Submodule.mem_bot R).2 this

/-- **Stage 1(a).** A solvable Lie algebra contains no nonzero perfect subalgebra
(`[k, k] = k`). -/
theorem LieSubalgebra.eq_bot_of_perfect [IsSolvable L] (k : LieSubalgebra R L)
    (hk : derivedSeries R k 1 = ⊤) : k = ⊥ := by
  have : IsSolvable k :=
    Function.Injective.lieAlgebra_isSolvable (f := k.incl) Subtype.val_injective
  obtain ⟨n, hn⟩ := IsSolvable.solvable (R := R) (L := k)
  rw [LieIdeal.derivedSeries_eq_top n hk] at hn
  refine eq_bot_iff.2 fun x hx => ?_
  have h : (⟨x, hx⟩ : k) ∈ (⊤ : LieIdeal R k) := LieSubmodule.mem_top _
  rw [hn, LieSubmodule.mem_bot] at h
  rw [LieSubalgebra.mem_bot]
  exact congrArg Subtype.val h

/-- **Stage 1(a), su(2) form.** A solvable ideal contains no copy of `so(3) ≅ su(2)`: a linear
map `ψ` from `ℝ³` into a solvable ideal with `[ψ v, ψ w] = c • ψ (v × w)`, `c ≠ 0`, is zero.
Auxiliary lemma (the text's §7 route); not used by the main theorem, which goes through
`eq_bot_of_le_radicalSub` instead. -/
theorem cross_copy_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L)
    [IsSolvable I] (ψ : (Fin 3 → ℝ) →ₗ[ℝ] L) (hI : ∀ v, ψ v ∈ I) (c : ℝ) (hc : c ≠ 0)
    (hψ : ∀ v w, ⁅ψ v, ψ w⁆ = c • ψ (crossProduct v w)) : ψ = 0 := by
  set e₁ : Fin 3 → ℝ := ![1, 0, 0]
  set e₂ : Fin 3 → ℝ := ![0, 1, 0]
  set e₃ : Fin 3 → ℝ := ![0, 0, 1]
  have h23 : crossProduct e₂ e₃ = e₁ := by ext i; fin_cases i <;> simp [e₁, e₂, e₃, cross_apply]
  have h31 : crossProduct e₃ e₁ = e₂ := by ext i; fin_cases i <;> simp [e₁, e₂, e₃, cross_apply]
  have h12 : crossProduct e₁ e₂ = e₃ := by ext i; fin_cases i <;> simp [e₁, e₂, e₃, cross_apply]
  have hv : ∀ v : Fin 3 → ℝ, v = v 0 • e₁ + v 1 • e₂ + v 2 • e₃ := by
    intro v; ext i; fin_cases i <;> simp [e₁, e₂, e₃]
  set S := Submodule.span ℝ {w | ∃ x ∈ LinearMap.range ψ, ∃ y ∈ LinearMap.range ψ, ⁅x, y⁆ = w}
  have hbr : ∀ a b, ⁅ψ a, ψ b⁆ ∈ S := fun a b =>
    Submodule.subset_span ⟨ψ a, ⟨a, rfl⟩, ψ b, ⟨b, rfl⟩, rfl⟩
  have hmem : ∀ v, ψ v ∈ S := by
    intro v
    have e : ψ v = c⁻¹ • (v 0 • ⁅ψ e₂, ψ e₃⁆ + v 1 • ⁅ψ e₃, ψ e₁⁆ + v 2 • ⁅ψ e₁, ψ e₂⁆) := by
      rw [hψ, hψ, hψ, h23, h31, h12, smul_comm (v 0), smul_comm (v 1), smul_comm (v 2),
        ← smul_add, ← smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, ← map_smul, ← map_smul,
        ← map_smul, ← map_add, ← map_add, ← hv]
    rw [e]
    exact S.smul_mem _ (S.add_mem (S.add_mem (S.smul_mem _ (hbr _ _)) (S.smul_mem _ (hbr _ _)))
      (S.smul_mem _ (hbr _ _)))
  have hbot := eq_bot_of_le_span_lie I (LinearMap.range ψ) (by rintro _ ⟨v, rfl⟩; exact hI v)
    (by rintro _ ⟨v, rfl⟩; exact hmem v)
  exact LinearMap.range_eq_bot.1 hbot

/-- **The radical is characteristic** (text §2 (i)). A surjective Lie endomorphism maps the
solvable radical into itself: the image of a solvable ideal is a solvable ideal. -/
theorem radical_map_mem [IsNoetherian R L] (e : L →ₗ⁅R⁆ L) (he : Function.Surjective e) {x : L}
    (hx : x ∈ radical R L) : e x ∈ radical R L := by
  set I := radical R L
  have hD : ∀ n, derivedSeriesOfIdeal R L n (I.map e) = (derivedSeriesOfIdeal R L n I).map e := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, ih, LieIdeal.map_bracket_eq e he]
  obtain ⟨n, hn⟩ := IsSolvable.solvable (R := R) (L := I)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  have : IsSolvable (I.map e) := by
    refine IsSolvable.mk (R := R) (k := n) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff, hD, hn, LieIdeal.map_eq_bot_iff]; exact bot_le
  exact (LieAlgebra.LieIdeal.solvable_iff_le_radical R L (I.map e)).1 this (LieIdeal.mem_map hx)

end Solvable

/-! ## Stage 1(b): the vector-operator coefficient of text §5 -/

section Kappa

/-- The projection-theorem coefficient `κ(ℓ, s, b) = [b(b+1) + s(s+1) − ℓ(ℓ+1)] / [2b(b+1)]`
(text §5.2: `P Σ_i P = κ · P J_i P` on a right-spin-`b` multiplet built from orbital spin `ℓ`
and frame spin `s`). -/
noncomputable def kappa (ℓ s b : ℝ) : ℝ :=
  (b * (b + 1) + s * (s + 1) - ℓ * (ℓ + 1)) / (2 * b * (b + 1))

/-- `κ(8, 1, 7) = (56 + 2 − 72)/112 = −1/8` (the type `(8,7)` feeding the Killing type). -/
theorem kappa_eight_one_seven : kappa 8 1 7 = -1 / 8 := by norm_num [kappa]

theorem kappa_eight_one_seven_ne_zero : kappa 8 1 7 ≠ 0 := by
  rw [kappa_eight_one_seven]; norm_num

/-- `κ(a, 1, a − 1) = −1/a` for `a ≥ 2` (for `a = 1` the multiplet has `b = 0` and `κ` is
undefined). -/
theorem kappa_down (a : ℝ) (ha : 2 ≤ a) : kappa a 1 (a - 1) = -1 / a := by
  have h0 : a ≠ 0 := by positivity
  have h1 : a - 1 ≠ 0 := by intro h; linarith
  unfold kappa
  rw [div_eq_div_iff (by
    have : 2 * (a - 1) * (a - 1 + 1) = 2 * (a - 1) * a := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h0) h0]
  ring

/-- `κ(a, 1, a + 1) = 1/(a + 1)` for `a ≥ 0`. -/
theorem kappa_up (a : ℝ) (ha : 0 ≤ a) : kappa a 1 (a + 1) = 1 / (a + 1) := by
  have h1 : a + 1 ≠ 0 := by positivity
  have h2 : a + 1 + 1 ≠ 0 := by positivity
  unfold kappa
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) h1]
  ring

theorem kappa_down_ne_zero (a : ℝ) (ha : 2 ≤ a) : kappa a 1 (a - 1) ≠ 0 := by
  rw [kappa_down a ha]
  have : a ≠ 0 := by positivity
  exact div_ne_zero (by norm_num) this

theorem kappa_up_ne_zero (a : ℝ) (ha : 0 ≤ a) : kappa a 1 (a + 1) ≠ 0 := by
  rw [kappa_up a ha]
  exact div_ne_zero one_ne_zero (by positivity)

end Kappa

/-! ## Stage 1(c): dimension bookkeeping -/

/-- The Killing type `(0, 1)`, doubled: `(0, 2)` (the left-invariant frame, text §1). -/
def killingType : ℕ × ℕ := (0, 2)

/-- The high type `(8, 7)`, doubled: `(16, 14)`. -/
def highType : ℕ × ℕ := (16, 14)

theorem isA_killingType : IsA killingType := Or.inr rfl

theorem isA_highType : IsA highType := Or.inl rfl

/-- `(2·8 + 1)(2·7 + 1) = 255`. -/
theorem dimT_highType : dimT highType = 255 := rfl

theorem levi_bound_lt_dimT_highType : 248 < dimT highType := by decide

/-! ## A bracket as a Mathlib Lie algebra -/

section LieOf

variable {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]

/-- A Lie bracket on `g`: bilinear (by type), alternating, and Jacobi. -/
structure IsLieBracket (br : g →ₗ[ℝ] g →ₗ[ℝ] g) : Prop where
  alt : ∀ x, br x x = 0
  jacobi : ∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)

/-- `g` viewed as a Mathlib Lie algebra through the bracket `br` (a type synonym). -/
@[nolint unusedArguments]
def LieOf (_br : g →ₗ[ℝ] g →ₗ[ℝ] g) : Type _ := g

variable (br : g →ₗ[ℝ] g →ₗ[ℝ] g) [hbr : Fact (IsLieBracket br)]

instance : LieRing (LieOf br) where
  toAddCommGroup := inferInstanceAs (AddCommGroup g)
  bracket x y := br x y
  add_lie x y z := LinearMap.map_add₂ br (x : g) (y : g) (z : g)
  lie_add x y z := (br (x : g)).map_add (y : g) (z : g)
  lie_self x := hbr.out.alt x
  leibniz_lie x y z := hbr.out.jacobi x y z

instance : LieAlgebra ℝ (LieOf br) where
  toModule := inferInstanceAs (Module ℝ g)
  lie_smul t x y := (br (x : g)).map_smul t (y : g)

instance [FiniteDimensional ℝ g] : FiniteDimensional ℝ (LieOf br) :=
  inferInstanceAs (FiniteDimensional ℝ g)

/-- The identity, from `g` to `g` with the Lie structure of `br`. -/
def toLie : g ≃ₗ[ℝ] LieOf br := LinearEquiv.refl ℝ g

theorem toLie_bracket (x y : g) : ⁅toLie br x, toLie br y⁆ = toLie br (br x y) := rfl

/-- The **solvable radical** of `(g, br)` (Mathlib's `LieAlgebra.radical`: the maximal solvable
ideal), as a subspace of `g`. -/
noncomputable def radicalSub : Submodule ℝ g :=
  (LieAlgebra.radical ℝ (LieOf br)).toSubmodule.comap (toLie br).toLinearMap

theorem mem_radicalSub {x : g} :
    x ∈ radicalSub br ↔ toLie br x ∈ LieAlgebra.radical ℝ (LieOf br) := Iff.rfl

theorem br_mem_radicalSub (x : g) {y : g} (hy : y ∈ radicalSub br) : br x y ∈ radicalSub br :=
  (LieAlgebra.radical ℝ (LieOf br)).lie_mem (x := toLie br x) hy

/-- **Stage 1(a) in `g`.** A subspace of the radical lying in the span of its own brackets is
zero. -/
theorem eq_bot_of_le_radicalSub [FiniteDimensional ℝ g] (K : Submodule ℝ g)
    (hKr : K ≤ radicalSub br)
    (hK : K ≤ Submodule.span ℝ {z | ∃ x ∈ K, ∃ y ∈ K, br x y = z}) : K = ⊥ := by
  have hbot := eq_bot_of_le_span_lie (LieAlgebra.radical ℝ (LieOf br))
    (K.map (toLie br).toLinearMap) (by rintro _ ⟨y, hy, rfl⟩; exact hKr hy) (by
      rintro _ ⟨y, hy, rfl⟩
      have h1 : toLie br y ∈ (Submodule.span ℝ {z | ∃ x ∈ K, ∃ y ∈ K, br x y = z}).map
          (toLie br).toLinearMap := ⟨y, hK hy, rfl⟩
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨toLie br a, ⟨a, ha, rfl⟩, toLie br b, ⟨b, hb, rfl⟩, rfl⟩)
  refine eq_bot_iff.2 fun y hy => ?_
  have : toLie br y ∈ K.map (toLie br).toLinearMap := ⟨y, hy, rfl⟩
  rw [hbot] at this
  exact this

end LieOf

/-! ## Closure families without compact type -/

/-- A subspace invariant under a group action. -/
abbrev Invariant {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : G →* (V →ₗ[ℝ] V)) (W : Submodule ℝ V) : Prop :=
  ∀ σ, ∀ x ∈ W, ρ σ x ∈ W

section Family

variable {G : Type*} [Group G] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {T : Type*} {g : ℕ → Type*} [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
  [∀ N, FiniteDimensional ℝ (g N)]

/-- A **closure family without compact type** (text §0, hypotheses 0–4) on a record model:
Lie brackets `br_N` on `g_N` (no ad-invariance), `G` acting by Lie automorphisms that are
isometries of the inner product of `g_N` (hypothesis 0), and linear maps `p_N : X → g_N` that are
equivariant (1), surjective (2), asymptotically bracket-consistent on the word `[x₁, x₂]` (3) and
`L²`-convergent (4). -/
structure GeneralClosure (M : RecordModel G X T) (g : ℕ → Type*)
    [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
    [∀ N, FiniteDimensional ℝ (g N)] where
  br : ∀ N, g N →ₗ[ℝ] g N →ₗ[ℝ] g N
  lie : ∀ N, IsLieBracket (br N)
  act : ∀ N, G →* (g N →ₗ[ℝ] g N)
  act_aut : ∀ N σ x y, act N σ (br N x y) = br N (act N σ x) (act N σ y)
  act_isometry : ∀ N σ x y, inner ℝ (act N σ x) (act N σ y) = inner ℝ x y
  p : ∀ N, X →ₗ[ℝ] g N
  equivariant : ∀ N σ f, p N (M.act σ f) = act N σ (p N f)
  surjective : ∀ N, Function.Surjective (p N)
  bracket_consistent : ∀ f f' : X,
    Tendsto (fun N => ‖p N (M.brX f f') - br N (p N f) (p N f')‖) atTop (𝓝 0)
  converges : ∀ f : X, Tendsto (fun N => ‖p N f‖) atTop (𝓝 ‖f‖)

namespace GeneralClosure

variable {M : RecordModel G X T} (F : GeneralClosure M g)

instance fact (N : ℕ) : Fact (IsLieBracket (F.br N)) := ⟨F.lie N⟩

/-- The solvable radical `r_N = rad g_N`. -/
noncomputable def rad (N : ℕ) : Submodule ℝ (g N) := radicalSub (F.br N)

/-- `σ` acting on `g_N`, as a Lie endomorphism of `LieOf br_N`. -/
def actLie (N : ℕ) (σ : G) : LieOf (F.br N) →ₗ⁅ℝ⁆ LieOf (F.br N) :=
  { toLinearMap := (toLie (F.br N)).toLinearMap ∘ₗ F.act N σ ∘ₗ (toLie (F.br N)).symm.toLinearMap
    map_lie' := fun {x y} => F.act_aut N σ x y }

/-- **`SO(4)` preserves the radical** (text §2 (i): `r_N` is characteristic). -/
theorem rad_invariant (N : ℕ) : Invariant (F.act N) (F.rad N) := by
  intro σ x hx
  have hs : Function.Surjective (F.actLie N σ) := fun y =>
    ⟨F.act N σ⁻¹ y, act_mul_inv (F.act N) σ y⟩
  exact radical_map_mem (F.actLie N σ) hs hx

theorem br_mem_rad (N : ℕ) (x : g N) {y : g N} (hy : y ∈ F.rad N) : F.br N x y ∈ F.rad N :=
  br_mem_radicalSub (F.br N) x hy

theorem invariant_map (N : ℕ) {W : Submodule ℝ X} (hW : Invariant M.act W) :
    Invariant (F.act N) (W.map (F.p N)) := by
  rintro σ _ ⟨x, hx, rfl⟩
  exact ⟨M.act σ x, hW σ x hx, F.equivariant N σ x⟩

theorem invariant_comap (N : ℕ) {V : Submodule ℝ (g N)} (hV : Invariant (F.act N) V) :
    Invariant M.act (V.comap (F.p N)) := by
  intro σ x hx
  change F.p N (M.act σ x) ∈ V
  rw [F.equivariant]
  exact hV σ _ hx

/-- The span of all brackets of an invariant subspace is invariant. -/
theorem span_br_invariant (N : ℕ) {k : Submodule ℝ (g N)} (hk : Invariant (F.act N) k) :
    Invariant (F.act N) (Submodule.span ℝ {z | ∃ x ∈ k, ∃ y ∈ k, F.br N x y = z}) := by
  intro σ z hz
  have hle : Submodule.span ℝ {z | ∃ x ∈ k, ∃ y ∈ k, F.br N x y = z} ≤
      (Submodule.span ℝ {z | ∃ x ∈ k, ∃ y ∈ k, F.br N x y = z}).comap (F.act N σ) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change F.act N σ (F.br N x y) ∈ Submodule.span ℝ {z | ∃ x ∈ k, ∃ y ∈ k, F.br N x y = z}
    rw [F.act_aut]
    exact Submodule.subset_span ⟨_, hk σ x hx, _, hk σ y hy, rfl⟩
  exact hle hz

/-- **Schur's lemma** for an equivariant map out of an irreducible type: if it does not vanish on
the type, it is injective on the type. -/
theorem _root_.Unification.S3ClosureGeneral.schur_injective (M : RecordModel G X T) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (φ : X →ₗ[ℝ] V) (τ : T)
    (hinv : ∀ σ, ∀ x ∈ M.type τ, φ x = 0 → φ (M.act σ x) = 0)
    (hne : ∃ f ∈ M.type τ, φ f ≠ 0) : Function.Injective (φ ∘ₗ (M.type τ).subtype) := by
  let W : Submodule ℝ X := M.type τ ⊓ LinearMap.ker φ
  have hinvW : ∀ σ, ∀ f ∈ W, M.act σ f ∈ W := fun σ f hf =>
    ⟨M.type_invariant τ σ f hf.1, hinv σ f hf.1 hf.2⟩
  have hinj : ∀ f ∈ M.type τ, φ f = 0 → f = 0 := by
    rcases M.type_irreducible τ W inf_le_left hinvW with hbot | htop
    · intro f hf h0
      have : f ∈ W := ⟨hf, h0⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℝ).1 this
    · exfalso
      obtain ⟨f, hf, hne⟩ := hne
      rw [← htop] at hf
      exact hne hf.2
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (hinj x x.2 hx)

/-- **Schur's lemma**, dimension form: if an equivariant map does not vanish on an irreducible
type, the type embeds. -/
theorem _root_.Unification.S3ClosureGeneral.schur_finrank_le (M : RecordModel G X T) {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (φ : X →ₗ[ℝ] V) (τ : T)
    [FiniteDimensional ℝ (M.type τ)]
    (hinv : ∀ σ, ∀ x ∈ M.type τ, φ x = 0 → φ (M.act σ x) = 0)
    (hne : ∃ f ∈ M.type τ, φ f ≠ 0) : finrank ℝ (M.type τ) ≤ finrank ℝ V :=
  LinearMap.finrank_le_finrank_of_injective (schur_injective M φ τ hinv hne)

/-- **Stage 1(c).** If `r ⊆ g_N` is invariant, the quotient `g_N / r` has dimension at most `B`,
and a type has dimension greater than `B`, then `p_N` maps that type into `r`. -/
theorem type_maps_into_of_finrank (N : ℕ) (r : Submodule ℝ (g N)) (hr : Invariant (F.act N) r)
    (B : ℕ) (hB : finrank ℝ (g N ⧸ r) ≤ B) (τ : T) [FiniteDimensional ℝ (M.type τ)]
    (hτ : B < finrank ℝ (M.type τ)) : ∀ f ∈ M.type τ, F.p N f ∈ r := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hfr⟩ := hcon
  have h := schur_finrank_le M (r.mkQ ∘ₗ F.p N) τ (by
      intro σ x _ h0
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0 ⊢
      rw [F.equivariant]
      exact hr σ _ h0)
    ⟨f, hf, by simpa [Submodule.Quotient.mk_eq_zero] using hfr⟩
  omega

/-- `σ` acting on the Levi quotient `g_N / rad g_N` (well defined: `rad_invariant`). -/
noncomputable def leviAct (N : ℕ) (σ : G) : (g N ⧸ F.rad N) →ₗ[ℝ] (g N ⧸ F.rad N) :=
  (F.rad N).mapQ (F.rad N) (F.act N σ) fun x hx => F.rad_invariant N σ x hx

theorem leviAct_mk (N : ℕ) (σ : G) (x : g N) :
    F.leviAct N σ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F.act N σ x) := rfl

end GeneralClosure

/-! ### Multiplicity one on the record side, and the isotypic dichotomy in `g_N` -/

/-- **Named input (record side): multiplicity one** (text (I1), citing `S3_NOGO_PROOF.md` §1,
Proposition 1 and its Consequence: `X_fin = ⊕_A U_{a,b}`, each type once, pairwise
non-isomorphic; Peter–Weyl + Clebsch–Gordan + Hodge, cross-checked against the curl spectrum of
Ikeda–Taniguchi 1978 / Bär 2019). The sum of the types is direct, and every invariant subspace of
the record is the sum of the types it contains (this is where non-isomorphism of distinct types
enters: a graph of an isomorphism between two types would be invariant but not a sum of types).
It is a statement about the record alone. -/
structure MultiplicityOne (M : RecordModel G X T) : Prop where
  independent : iSupIndep M.type
  invariant_le : ∀ W : Submodule ℝ X, Invariant M.act W → W ≤ ⨆ τ, W ⊓ M.type τ

/-- The sum of all types other than `K`. -/
def others (M : RecordModel G X T) (K : T) : Submodule ℝ X := ⨆ τ, ⨆ (_ : τ ≠ K), M.type τ

theorem type_sup_others (M : RecordModel G X T) (K : T) : M.type K ⊔ others M K = ⊤ := by
  rw [eq_top_iff, ← M.spans]
  refine iSup_le fun τ => ?_
  by_cases h : τ = K
  · subst h; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le τ h le_rfl)

/-- **Dichotomy in the record.** An invariant subspace contains the type `K` or lies in the sum of
the other types. -/
theorem dichotomyX {M : RecordModel G X T} (hM : MultiplicityOne M) (K : T) {W : Submodule ℝ X}
    (hW : Invariant M.act W) : M.type K ≤ W ∨ W ≤ others M K := by
  have hinv : Invariant M.act (W ⊓ M.type K) := fun σ x hx =>
    ⟨hW σ x hx.1, M.type_invariant K σ x hx.2⟩
  rcases M.type_irreducible K _ inf_le_right hinv with h | h
  · right
    refine (hM.invariant_le W hW).trans (iSup_le fun τ => ?_)
    by_cases hτ : τ = K
    · subst hτ; rw [h]; exact bot_le
    · exact inf_le_right.trans (le_iSup₂_of_le τ hτ le_rfl)
  · left; rw [← h]; exact inf_le_left

namespace GeneralClosure

variable {M : RecordModel G X T} (F : GeneralClosure M g)

/-- `k_N`: the image of the type `K` (for `K` the Killing type, the `(0,1)`-isotypic part of
`g_N`). -/
def kN (K : T) (N : ℕ) : Submodule ℝ (g N) := (M.type K).map (F.p N)

/-- `m_N`: the image of all other types. -/
def mN (K : T) (N : ℕ) : Submodule ℝ (g N) := (others M K).map (F.p N)

theorem kN_invariant (K : T) (N : ℕ) : Invariant (F.act N) (F.kN K N) :=
  F.invariant_map N (M.type_invariant K)

/-- An invariant subspace of `g_N` contains `k_N` or lies in `m_N`. -/
theorem dichotomy_mN (hM : MultiplicityOne M) (K : T) (N : ℕ) {V : Submodule ℝ (g N)}
    (hV : Invariant (F.act N) V) : F.kN K N ≤ V ∨ V ≤ F.mN K N := by
  rcases dichotomyX hM K (F.invariant_comap N hV) with h | h
  · exact Or.inl (Submodule.map_le_iff_le_comap.2 h)
  · right
    rw [← Submodule.map_comap_eq_of_surjective (F.surjective N) V]
    exact Submodule.map_mono h

/-- `k_N ∩ m_N = 0`. -/
theorem kN_inf_mN (hM : MultiplicityOne M) (K : T) (N : ℕ) : F.kN K N ⊓ F.mN K N = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨y, hy, rfl⟩, ⟨w, hw, hwy⟩⟩
  have hZ : Invariant M.act (LinearMap.ker (F.p N)) := by
    intro σ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [F.equivariant, hx, map_zero]
  rcases dichotomyX hM K hZ with h | h
  · exact (Submodule.mem_bot ℝ).2 (LinearMap.mem_ker.1 (h hy))
  · have hyw : y - w ∈ others M K := h (by rw [LinearMap.mem_ker, map_sub, hwy, sub_self])
    have hy' : y ∈ others M K := by simpa using add_mem hyw hw
    have hdis := (iSupIndep_def.1 hM.independent) K
    rw [Submodule.disjoint_def] at hdis
    rw [hdis y hy hy', map_zero]
    exact Submodule.zero_mem _

/-- The orthogonal complement of `k_N` is invariant (hypothesis 0: `SO(4)` acts by isometries). -/
theorem kN_orthogonal_invariant (K : T) (N : ℕ) : Invariant (F.act N) (F.kN K N)ᗮ := by
  intro σ x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  have h := F.act_isometry N σ (F.act N σ⁻¹ u) x
  rw [act_mul_inv] at h
  rw [h]
  exact hx _ (F.kN_invariant K N σ⁻¹ u hu)

/-- **Distinct isotypics are orthogonal** (text §6): `m_N ⊆ k_Nᗮ`. -/
theorem mN_le_orthogonal (hM : MultiplicityOne M) (K : T) (N : ℕ) :
    F.mN K N ≤ (F.kN K N)ᗮ := by
  rcases F.dichotomy_mN hM K N (F.kN_orthogonal_invariant K N) with h | h
  · have hk : F.kN K N = ⊥ :=
      disjoint_self.1 ((Submodule.orthogonal_disjoint (F.kN K N)).mono_right h)
    rw [hk, Submodule.bot_orthogonal_eq_top]
    exact le_top
  · intro x hx
    have hb : x - (F.kN K N).starProjection x ∈ (F.kN K N)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hPm : (F.kN K N).starProjection x ∈ F.mN K N := by
      simpa using sub_mem hx (h hb)
    have hPk : (F.kN K N).starProjection x ∈ F.kN K N :=
      Submodule.starProjection_apply_mem _ x
    have h0 : (F.kN K N).starProjection x = 0 := by
      have : (F.kN K N).starProjection x ∈ F.kN K N ⊓ F.mN K N := ⟨hPk, hPm⟩
      rw [F.kN_inf_mN hM K N] at this
      exact (Submodule.mem_bot ℝ).1 this
    exact (Submodule.starProjection_apply_eq_zero_iff _).1 h0

/-- **The dichotomy** (text §6): every invariant subspace of `g_N` contains `k_N` or is orthogonal
to it. -/
theorem dichotomy (hM : MultiplicityOne M) (K : T) (N : ℕ) {V : Submodule ℝ (g N)}
    (hV : Invariant (F.act N) V) : F.kN K N ≤ V ∨ V ≤ (F.kN K N)ᗮ :=
  (F.dichotomy_mN hM K N hV).imp_right fun h => h.trans (F.mN_le_orthogonal hM K N)

/-- **The analytic step** (text §6, with hypotheses 3–4). If `[u, v] = h₀ + w` in the record, with
`0 ≠ h₀` of type `K` and `w` in the other types, then for all large `N`: `k_N ≠ 0`, and every
invariant subspace of `g_N` containing `[p_N u, p_N v]` contains `k_N`. -/
theorem eventually_kN_le (hM : MultiplicityOne M) (K : T) {u v h₀ w : X}
    (hh₀ : h₀ ∈ M.type K) (hne : h₀ ≠ 0) (hw : w ∈ others M K) (huv : M.brX u v = h₀ + w) :
    ∀ᶠ N in atTop, F.kN K N ≠ ⊥ ∧ ∀ V : Submodule ℝ (g N), Invariant (F.act N) V →
      F.br N (F.p N u) (F.p N v) ∈ V → F.kN K N ≤ V := by
  set c := ‖h₀‖ / 2 with hc
  have hpos : 0 < ‖h₀‖ := norm_pos_iff.2 hne
  have hc0 : 0 < c := by positivity
  have hclt : c < ‖h₀‖ := by linarith
  have h1 : ∀ᶠ N in atTop, c < ‖F.p N h₀‖ := (F.converges h₀).eventually (lt_mem_nhds hclt)
  have h2 : ∀ᶠ N in atTop, ‖F.p N (M.brX u v) - F.br N (F.p N u) (F.p N v)‖ < c :=
    (F.bracket_consistent u v).eventually (gt_mem_nhds hc0)
  filter_upwards [h1, h2] with N hN1 hN2
  have hk : F.p N h₀ ∈ F.kN K N := Submodule.mem_map_of_mem hh₀
  refine ⟨fun hbot => ?_, fun V hV hmem => ?_⟩
  · rw [hbot, Submodule.mem_bot] at hk
    rw [hk, norm_zero] at hN1
    linarith
  · rcases F.dichotomy hM K N hV with h | h
    · exact h
    · exfalso
      have hPw : (F.kN K N).starProjection (F.p N w) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).2
          (F.mN_le_orthogonal hM K N (Submodule.mem_map_of_mem hw))
      have hPb : (F.kN K N).starProjection (F.br N (F.p N u) (F.p N v)) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).2 (h hmem)
      have hPh : (F.kN K N).starProjection (F.p N h₀) = F.p N h₀ :=
        Submodule.starProjection_eq_self_iff.2 hk
      have hP : (F.kN K N).starProjection
          (F.p N (M.brX u v) - F.br N (F.p N u) (F.p N v)) = F.p N h₀ := by
        rw [map_sub, huv, map_add, map_add, hPw, hPb, hPh, add_zero, sub_zero]
      have hle := Submodule.norm_starProjection_apply_le (F.kN K N)
        (F.p N (M.brX u v) - F.br N (F.p N u) (F.p N v))
      rw [hP] at hle
      linarith

end GeneralClosure

end Family

/-! ## The S³ record: Levi quotient, named inputs, main theorem -/

section S3

variable {G : Type*} [Group G] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {g : ℕ → Type*} [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
  [∀ N, FiniteDimensional ℝ (g N)]

/-- **Named input (record side): the Killing pairing** (text §1 convention and §5, §7). It is a
statement about the record alone: it mentions no `g_N`, no closure map and no limit.
1. `killing`: the left-invariant frame `E₁, E₂` lies in the Killing type `(0,1)` and
   `[E₁, E₂] = c E₃ ≠ 0` lies in it again (text §1 convention, §7).
2. `cross`: there are `f, f'` of type `(8,7)` (doubled `(16,14)`) whose bracket has a nonzero
   component in the Killing type. This is the record-side conclusion of text §5 (a nonzero
   Killing component of a `(16,14) × (16,14)` bracket). The projector identity
   `P Σ_i P = κ P J_i P` with `κ(8,1,7) = −1/8` is `Unification.S3Kappa.projector_identity`
   (Chevalley generators on the spin-7 submodule). Integration by parts (text §5.1) and the
   realisation of the record type as that submodule are not in this development, so `cross`
   remains a field of the named input. -/
structure KillingPairing (M : S3RecordModel G X) : Prop where
  killing : ∃ h ∈ M.type killingType, ∃ h' ∈ M.type killingType,
    M.brX h h' ≠ 0 ∧ M.brX h h' ∈ M.type killingType
  cross : ∃ f ∈ M.type highType, ∃ f' ∈ M.type highType,
    M.brX f f' ∉ others M.toRecordModel killingType

/-- The **content of the Levi quotient** `g_N / rad g_N`: the record types not sent into the
radical. Searched in a box that provably contains all of them (`mem_leviContent`). -/
noncomputable def leviContent (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g)
    (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (finrank ℝ (g N) + 1) ×ˢ Finset.range (finrank ℝ (g N) + 1)).filter
    fun τ => IsA τ ∧ ∃ f ∈ M.type τ, F.p N f ∉ F.rad N

theorem schur_levi (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g) (N : ℕ)
    (τ : ℕ × ℕ) (h : ∃ f ∈ M.type τ, F.p N f ∉ F.rad N) :
    @finrank ℝ (M.type τ) _ _ _ ≤ finrank ℝ (g N ⧸ F.rad N) := by
  have := M.finite_type τ
  refine schur_finrank_le M.toRecordModel ((F.rad N).mkQ ∘ₗ F.p N) τ ?_ ?_
  · intro σ x _ h0
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0 ⊢
    rw [F.equivariant]
    exact F.rad_invariant N σ _ h0
  · obtain ⟨f, hf, hfr⟩ := h
    exact ⟨f, hf, by simpa [Submodule.Quotient.mk_eq_zero] using hfr⟩

theorem mem_leviContent (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g) (N : ℕ)
    (τ : ℕ × ℕ) :
    τ ∈ leviContent M F N ↔ IsA τ ∧ ∃ f ∈ M.type τ, F.p N f ∉ F.rad N := by
  classical
  simp only [leviContent, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := M.finite_type τ
    have h1 := schur_levi M F N τ h.2
    have h2 := Submodule.finrank_quotient_le (F.rad N)
    rw [M.finrank_type τ h.1, dimT] at h1
    constructor <;> nlinarith

/-- **Surjectivity bound for the Levi quotient** (text §2 (iii)). `dim(g_N / rad g_N)` is at most
the total dimension of the record types not sent into the radical. -/
theorem finrank_levi_le_dimSum (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g)
    (N : ℕ) : finrank ℝ (g N ⧸ F.rad N) ≤ dimSum (leviContent M F N).val := by
  classical
  set φ : X →ₗ[ℝ] g N ⧸ F.rad N := (F.rad N).mkQ ∘ₗ F.p N with hφ
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact (Submodule.mkQ_surjective _).comp (F.surjective N)
  have hR : LinearMap.range φ ≤ (leviContent M F N).sup fun τ => (M.type τ).map φ := by
    rw [LinearMap.range_eq_map, ← M.spans, Submodule.map_iSup]
    refine iSup_le fun τ => ?_
    by_cases hτ : τ ∈ leviContent M F N
    · exact Finset.le_sup (f := fun τ => (M.type τ).map φ) hτ
    · have hzero : ∀ x ∈ M.type τ, φ x = 0 := by
        intro x hx
        by_cases hA : IsA τ
        · by_contra hx0
          refine hτ ((mem_leviContent M F N τ).2 ⟨hA, x, hx, fun hr => hx0 ?_⟩)
          simpa [φ, Submodule.Quotient.mk_eq_zero] using hr
        · rw [M.type_eq_bot τ hA, Submodule.mem_bot] at hx
          rw [hx, map_zero]
      refine le_trans ?_ bot_le
      rintro _ ⟨x, hx, rfl⟩
      simp [hzero x hx]
  have hsum : ∑ τ ∈ leviContent M F N, finrank ℝ ((M.type τ).map φ) ≤
      ∑ τ ∈ leviContent M F N, dimT τ := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    have := M.finite_type τ
    rw [← M.finrank_type τ ((mem_leviContent M F N τ).1 hτ).1]
    exact Submodule.finrank_map_le φ (M.type τ)
  calc finrank ℝ (g N ⧸ F.rad N)
      = finrank ℝ (LinearMap.range φ) := by rw [hsurj, finrank_top]
    _ ≤ finrank ℝ ↥((leviContent M F N).sup fun τ => (M.type τ).map φ) :=
        Submodule.finrank_mono hR
    _ ≤ ∑ τ ∈ leviContent M F N, finrank ℝ ((M.type τ).map φ) := finrank_finset_sup_le _ _
    _ ≤ ∑ τ ∈ leviContent M F N, dimT τ := hsum
    _ = dimSum (leviContent M F N).val := by rw [dimSum, Finset.sum_eq_multiset_sum]

/-- **Named input: the Killing–Cartan step for the Levi quotient** (text §3 with (I2)).

For every `N`, the content of `g_N / rad g_N` (`leviContent`: the record types not sent into the
radical) has the shape allowed by the Killing–Cartan list: the adjoint content of `su(V)`,
`so(V)` or `sp(V)` for some `sl₂ ⊕ sl₂`-module `V`, or the dimension of an exceptional algebra
(`14, 52, 78, 133, 248`).

Mathematical facts this stands for, and nothing else:
1. `g_N / rad g_N` is semisimple and, by surjectivity of `q_N ∘ p_N`, Schur and multiplicity one,
   its complexification is `⊕_{τ ∈ leviContent} V_τ` as an `SO(4)`-module (text §2 (ii)–(iii));
2. the action on the Levi quotient is inner, through a Lie map `so(4) → g_N / rad g_N`
   (text §3.1: continuous homomorphisms are smooth; derivations of a semisimple algebra are inner,
   Humphreys §5.3, by base change over ℝ);
3. the complexified Levi quotient has at most two simple ideals, two only for `sl₂ ⊕ sl₂`
   (content `alt2V [(1,1)]`), and otherwise is simple, which covers every non-compact real form
   (text §3.2–§3.3);
4. the **Killing–Cartan classification** of simple complex Lie algebras (Humphreys, GTM 9, §11.4
   with §14, §18), applied to the simple complexification as in `S3_NOGO_PROOF.md` §5.3.

It is strictly weaker than `s3_no_closure_general`: it constrains each `g_N` separately and says
nothing about convergence or bracket consistency (it holds, for instance, whenever every record
type is sent into the radical). -/
structure LeviInput (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g) : Prop where
  classified : ∀ N, ClassicalOrExceptional (leviContent M F N).val

/-- **Uniform bound on the Levi quotient** (text §3, Theorem 3): `dim(g_N / rad g_N) ≤ 248`. -/
theorem finrank_levi_le_248 (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g)
    (hL : LeviInput M F) (N : ℕ) : finrank ℝ (g N ⧸ F.rad N) ≤ 248 := by
  refine (finrank_levi_le_dimSum M F N).trans (admissible_bound ⟨(leviContent M F N).nodup, ?_⟩
    (hL.classified N))
  intro τ hτ
  exact ((mem_leviContent M F N τ).1 hτ).1

/-- **The `(8,7)` type lies in the radical, for every `N`** (text §4). -/
theorem high_mem_radical (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g)
    (hL : LeviInput M F) (N : ℕ) : ∀ f ∈ M.type highType, F.p N f ∈ F.rad N := by
  have := M.finite_type highType
  refine F.type_maps_into_of_finrank N (F.rad N) (F.rad_invariant N) 248
    (finrank_levi_le_248 M F hL N) highType ?_
  rw [M.finrank_type highType isA_highType]
  exact levi_bound_lt_dimT_highType

/-- **Narrowest named input (closure side): the Levi quotient excludes the `(8,7)` type.**

For each `N` separately, the Levi quotient `g_N / rad g_N` admits no injective `G`-equivariant
linear embedding of the record type `(16,14)` (spin `(8,7)`, dimension `255`). This is a condition
on `(g_N, br_N, act_N)` alone, one `N` at a time: it does not mention the maps `p_N`, bracket
consistency or convergence. It is the Levi-quotient analogue of
`Unification.S3Closure.ExcludesTypeIn` (which excludes the type from `[g_N, g_N]`).

It does not entail `False` on its own: it holds whenever every `dim(g_N / rad g_N)` is at most
`254` (`LeviExcludes.of_finrank_lt`), in particular for solvable `g_N` (`rad g_N = g_N`, quotient
`0`) whatever the maps `p_N`, and for Levi quotients of any dimension with no `(8,7)` constituent.
The contradiction still needs `MultiplicityOne`, `KillingPairing` and hypotheses 0–4 of
`GeneralClosure` (the dichotomy, bracket consistency and `L²` convergence in `eventually_kN_le`,
and solvability of the radical). It is implied by `LeviInput` (`LeviInput.toLeviExcludes`). -/
structure LeviExcludes (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g) : Prop where
  excludes : ∀ N, ¬ ∃ φ : M.type highType →ₗ[ℝ] (g N ⧸ F.rad N), Function.Injective φ ∧
    ∀ σ (x : M.type highType),
      φ ⟨M.act σ x, M.type_invariant highType σ x x.2⟩ = F.leviAct N σ (φ x)

/-- A Levi quotient of dimension below `255` excludes the `(8,7)` type. -/
theorem LeviExcludes.of_finrank_lt (M : S3RecordModel G X) (F : GeneralClosure M.toRecordModel g)
    (h : ∀ N, finrank ℝ (g N ⧸ F.rad N) < dimT highType) : LeviExcludes M F := by
  refine ⟨fun N ⟨φ, hφ, _⟩ => ?_⟩
  have := M.finite_type highType
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [M.finrank_type highType isA_highType] at h1
  have h2 := h N
  omega

/-- `LeviInput → LeviExcludes`, through the uniform bound `dim(g_N / rad g_N) ≤ 248 < 255`. -/
theorem LeviInput.toLeviExcludes {M : S3RecordModel G X} {F : GeneralClosure M.toRecordModel g}
    (hL : LeviInput M F) : LeviExcludes M F :=
  LeviExcludes.of_finrank_lt M F fun N =>
    (finrank_levi_le_248 M F hL N).trans_lt levi_bound_lt_dimT_highType

/-- **The `(8,7)` type lies in the radical, for every `N`, under the narrowed input**: otherwise
`q_N ∘ p_N` embeds it equivariantly in `g_N / rad g_N` (Schur). -/
theorem LeviExcludes.high_mem_radical {M : S3RecordModel G X}
    {F : GeneralClosure M.toRecordModel g} (hX : LeviExcludes M F) (N : ℕ) :
    ∀ f ∈ M.type highType, F.p N f ∈ F.rad N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hfr⟩ := hcon
  set φ : X →ₗ[ℝ] g N ⧸ F.rad N := (F.rad N).mkQ ∘ₗ F.p N with hφ
  have hinj := schur_injective M.toRecordModel φ highType (by
      intro σ x _ h0
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h0 ⊢
      rw [F.equivariant]
      exact F.rad_invariant N σ _ h0)
    ⟨f, hf, by simpa [φ, Submodule.Quotient.mk_eq_zero] using hfr⟩
  refine hX.excludes N ⟨φ ∘ₗ (M.type highType).subtype, hinj, fun σ x => ?_⟩
  simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
  rw [F.equivariant]
  exact (F.leviAct_mk N σ _).symm

/-- **The S³ closure no-go without compact type, narrowed input** (record domain 3D).

The same conclusion as `s3_no_closure_general`, with `LeviInput` replaced by the per-`N`
exclusion `LeviExcludes` (no `(8,7)` type in any Levi quotient `g_N / rad g_N`). -/
theorem s3_no_closure_general' (M : S3RecordModel G X) (hM : MultiplicityOne M.toRecordModel)
    (hK : KillingPairing M) (F : GeneralClosure M.toRecordModel g) (hX : LeviExcludes M F) :
    False := by
  obtain ⟨f, hf, f', hf', hcross⟩ := hK.cross
  have hdec : M.brX f f' ∈ M.type killingType ⊔ others M.toRecordModel killingType := by
    rw [type_sup_others]; exact Submodule.mem_top
  obtain ⟨h₀, hh₀, w, hw, hsum⟩ := Submodule.mem_sup.1 hdec
  have hne : h₀ ≠ 0 := by
    rintro rfl
    apply hcross
    rw [← hsum, zero_add]
    exact hw
  obtain ⟨h, hh, h', hh', hbr, hbrK⟩ := hK.killing
  have E1 := F.eventually_kN_le hM killingType hh₀ hne hw hsum.symm
  have E2 := F.eventually_kN_le hM killingType hbrK hbr (Submodule.zero_mem _) (add_zero _).symm
  obtain ⟨N, ⟨hk0, hV1⟩, ⟨_, hV2⟩⟩ := (E1.and E2).exists
  have hkr : F.kN killingType N ≤ F.rad N :=
    hV1 _ (F.rad_invariant N) (F.br_mem_rad N _ (hX.high_mem_radical N f' hf'))
  have hkS := hV2 _ (F.span_br_invariant N (F.kN_invariant killingType N))
    (Submodule.subset_span ⟨_, Submodule.mem_map_of_mem hh, _, Submodule.mem_map_of_mem hh', rfl⟩)
  exact hk0 (eq_bot_of_le_radicalSub (F.br N) _ hkr hkS)

/-- **The S³ closure no-go without compact type (SO(4)-invariant norms)** (record domain 3D).

There is no sequence of finite-dimensional real Lie algebras `g_N` with inner products,
`SO(4)` acting by Lie automorphisms that are isometries of those inner products (ad-invariance
**not** assumed; any radical allowed), and linear maps `p_N` from the divergence-free fields of S³
(abstracted as an `S3RecordModel`) that are equivariant, surjective, satisfy
`‖p_N[f,f'] − [p_N f, p_N f']‖ → 0` and `‖p_N f‖ → ‖f‖_{L²}` — given the named inputs
`MultiplicityOne` and `KillingPairing` (facts about the record alone) and `LeviInput` (the
Killing–Cartan step, for each `g_N` separately).

Proof (`s3_no_closure_general'`, via `LeviInput.toLeviExcludes`): `k_N`, the image of the Killing
type, lies in the radical for large `N` (the `(8,7)` type is in the radical; its bracket has a
nonzero Killing component); the span of brackets of `k_N` contains `k_N` for large `N` (the Killing
word); `k_N ≠ 0` for large `N`; and a nonzero subspace of a solvable ideal cannot lie in the span
of its own brackets. -/
theorem s3_no_closure_general (M : S3RecordModel G X) (hM : MultiplicityOne M.toRecordModel)
    (hK : KillingPairing M) (F : GeneralClosure M.toRecordModel g) (hL : LeviInput M F) :
    False :=
  s3_no_closure_general' M hM hK F hL.toLeviExcludes

end S3

end Unification.S3ClosureGeneral

/-! ### Audit -/
#print axioms Unification.S3ClosureGeneral.eq_bot_of_le_span_lie
#print axioms Unification.S3ClosureGeneral.LieSubalgebra.eq_bot_of_perfect
#print axioms Unification.S3ClosureGeneral.cross_copy_eq_zero
#print axioms Unification.S3ClosureGeneral.radical_map_mem
#print axioms Unification.S3ClosureGeneral.kappa_eight_one_seven
#print axioms Unification.S3ClosureGeneral.kappa_eight_one_seven_ne_zero
#print axioms Unification.S3ClosureGeneral.kappa_down
#print axioms Unification.S3ClosureGeneral.kappa_up
#print axioms Unification.S3ClosureGeneral.kappa_down_ne_zero
#print axioms Unification.S3ClosureGeneral.kappa_up_ne_zero
#print axioms Unification.S3ClosureGeneral.dimT_highType
#print axioms Unification.S3ClosureGeneral.levi_bound_lt_dimT_highType
#print axioms Unification.S3ClosureGeneral.eq_bot_of_le_radicalSub
#print axioms Unification.S3ClosureGeneral.GeneralClosure.rad_invariant
#print axioms Unification.S3ClosureGeneral.schur_finrank_le
#print axioms Unification.S3ClosureGeneral.GeneralClosure.type_maps_into_of_finrank
#print axioms Unification.S3ClosureGeneral.dichotomyX
#print axioms Unification.S3ClosureGeneral.GeneralClosure.kN_inf_mN
#print axioms Unification.S3ClosureGeneral.GeneralClosure.mN_le_orthogonal
#print axioms Unification.S3ClosureGeneral.GeneralClosure.dichotomy
#print axioms Unification.S3ClosureGeneral.GeneralClosure.eventually_kN_le
#print axioms Unification.S3ClosureGeneral.finrank_levi_le_dimSum
#print axioms Unification.S3ClosureGeneral.finrank_levi_le_248
#print axioms Unification.S3ClosureGeneral.high_mem_radical
#print axioms Unification.S3ClosureGeneral.schur_injective
#print axioms Unification.S3ClosureGeneral.LeviExcludes.of_finrank_lt
#print axioms Unification.S3ClosureGeneral.LeviInput.toLeviExcludes
#print axioms Unification.S3ClosureGeneral.LeviExcludes.high_mem_radical
#print axioms Unification.S3ClosureGeneral.s3_no_closure_general'
#print axioms Unification.S3ClosureGeneral.s3_no_closure_general
