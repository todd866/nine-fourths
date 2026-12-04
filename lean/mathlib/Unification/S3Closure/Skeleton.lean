import Unification.S3Closure.Casework

/-!
# S³ Closure No-Go, Part 3: Compact Type, Schur, the Skeleton and the Main Theorem

"2D" and "3D" name the **record domain** (S² and S³), never the system: the theorem is about a
whole whose record domain is S³, and says it has no finite compact-type closure in this class.

## The class (conventions of `Unification.ClosureRigidity`)

- A **compact-type bracket** on a finite-dimensional real inner-product space `g` is a bilinear
  `br : g →ₗ[ℝ] g →ₗ[ℝ] g` that is skew, satisfies Jacobi, and has an ad-invariant inner product
  `⟪[x,y], z⟫ = ⟪x, [y,z]⟫` (`IsCompactTypeBracket`).
- A **record model** (`RecordModel`) is the record algebra `X` (bracket `brX`, inner product giving
  the `L²` norm), a group `G` acting linearly, and a family of `G`-invariant irreducible type
  subspaces spanning `X`, on each of which the bracket acts nontrivially. The **S³ record model**
  (`S3RecordModel`) has types indexed by doubled `Spin(4)` types, nonzero exactly on the record
  types `|a - b| = 1` (`IsA`), with dimension `(2a+1)(2b+1)`. This is the shape of the
  `SO(4)`-finite divergence-free fields on S³ (text `S3_NOGO_PROOF.md` §1, Proposition 1; that
  proposition is proved in the text, not here).
- A **compact closure family** (`CompactClosure`) is a sequence `(g_N, br_N)` of compact-type
  brackets with `G` acting by Lie automorphisms and linear maps `p_N : X → g_N` that are
  equivariant, surjective, word-consistent on every fixed Lie word (`LieWord`) and `L²`-convergent.

## What is machine-checked here

- `derivedAlg_orthogonal`: for a compact-type bracket, the orthogonal complement of the derived
  algebra is the centre (text §2).
- `projD_comm_aut`: the orthogonal projection onto the derived algebra commutes with every Lie
  automorphism.
- `eventually_projD_ne_zero`: convergence plus consistency on the word `[x₁, x₂]` push every `f`
  with `[h, f] ≠ 0` out of the centre for all large `N` (text §6).
- `schur_injective`, `schur_embed_derived`, `finrank_type_le_derived`: Schur's lemma for the
  equivariant map `π_N ∘ p_N` on an irreducible type, embedding it `G`-equivariantly into
  `[g_N, g_N]`.
- `no_closure_of_excludes`, `no_closure_of_bounded` (**skeletons**): if a nonzero irreducible
  record type cannot embed `G`-equivariantly into any `[g_N, g_N]` (in particular, if every
  `[g_N, g_N]` has dimension at most `B` and some record type has dimension `> B`), no compact
  closure family exists.
- `finrank_derived_le_dimSum`: by surjectivity, `dim [g_N, g_N]` is at most the total dimension of
  the record types not sent into the centre (`content`).
- `s3_no_compact_closure'` (**main theorem, narrowed input**): no compact closure family exists on
  the S³ record model, given only `ExcludesType M F (16, 14)`.
- `s3_no_compact_closure` (**corollary**): the same conclusion from `KillingCartanInput`, via
  `KillingCartanInput.toExcludesType` (through `admissible_bound`).

## The named inputs

- **`ExcludesType M F (16, 14)` (narrowest named input):** for each `N` separately, the derived
  algebra `[g_N, g_N]` admits no injective `G`-equivariant linear embedding of the single
  irreducible S³ record type `(16, 14)` (spin `(8, 7)`, dimension `255`). This is a pointwise
  representation-theoretic condition on each `(g_N, br_N, act_N)` alone: it does not mention the
  maps `p_N`, convergence, or Lie-word consistency, and it holds trivially for any abelian algebra
  (`excludesTypeIn_zero_bracket`), any algebra with derived dimension `≤ 254`
  (`excludesType_of_dimSum_le`), and any algebra of arbitrarily large dimension whose
  `G`-representation omits `(8, 7)`. Thus it is strictly weaker than `KillingCartanInput` (even
  the intermediate cap `dimSum ≤ 254` is strictly weaker: `dimSum_le_254_strictly_weaker`) and is
  not hollow: the contradiction still requires `eventually_projD_ne_zero` (word consistency plus
  `L²` convergence) and `schur_embed_derived` / `schur_injective` forcing `(16, 14)` into
  `[g_N, g_N]`.
- **`KillingCartanInput` (stronger, classical input):** states, for each `N`, that `content M F N`
  (the record types whose image is not central, which by surjectivity, Schur and multiplicity one
  is the `Spin(4)` content of `[g_N, g_N]`) has the shape allowed by the Killing–Cartan
  classification: the adjoint content of `su(V)`, `so(V)` or `sp(V)` for some `sl₂ ⊕ sl₂`-module
  `V`, or the dimension of an exceptional algebra (14, 52, 78, 133 or 248). The machine-checked
  casework `admissible_bound` caps `dimSum` at `248`, which implies `ExcludesType M F (16, 14)`
  (`KillingCartanInput.toExcludesType`).
-/

namespace Unification.S3Closure

open Filter Topology

/-! ### Compact type -/

section CompactType

variable {g : Type*} [NormedAddCommGroup g] [InnerProductSpace ℝ g]

/-- A compact-type Lie bracket: skew, Jacobi, and a positive-definite ad-invariant inner product
(`⟪[x,y], z⟫ = ⟪x, [y,z]⟫`). -/
structure IsCompactTypeBracket (br : g →ₗ[ℝ] g →ₗ[ℝ] g) : Prop where
  skew : ∀ x y, br x y = -br y x
  jacobi : ∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)
  invariant : ∀ x y z, inner ℝ (br x y) z = inner ℝ x (br y z)

/-- The derived algebra `[g, g]` (span of all brackets). -/
def derivedAlg (br : g →ₗ[ℝ] g →ₗ[ℝ] g) : Submodule ℝ g :=
  Submodule.span ℝ {w | ∃ x y, br x y = w}

/-- The centre `{z | [y, z] = 0 for all y}`. -/
def centreOf (br : g →ₗ[ℝ] g →ₗ[ℝ] g) : Submodule ℝ g := ⨅ y : g, LinearMap.ker (br y)

theorem mem_centreOf {br : g →ₗ[ℝ] g →ₗ[ℝ] g} {z : g} : z ∈ centreOf br ↔ ∀ y, br y z = 0 := by
  simp [centreOf, Submodule.mem_iInf]

/-- **Compact type (text §2).** The orthogonal complement of the derived algebra is the centre. -/
theorem derivedAlg_orthogonal {br : g →ₗ[ℝ] g →ₗ[ℝ] g} (h : IsCompactTypeBracket br) :
    (derivedAlg br)ᗮ = centreOf br := by
  ext w
  rw [Submodule.mem_orthogonal, mem_centreOf]
  constructor
  · intro hw y
    have hv : ∀ v, inner ℝ (br y w) v = 0 := by
      intro v
      rw [h.skew, inner_neg_left, h.invariant, real_inner_comm (br y v) w,
        hw _ (Submodule.subset_span ⟨y, v, rfl⟩), neg_zero]
    exact inner_self_eq_zero.1 (hv _)
  · intro hz u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      rw [h.invariant, hz, inner_zero_right]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

variable [FiniteDimensional ℝ g]

/-- Orthogonal projection onto the derived algebra (along the centre). -/
noncomputable def projD (br : g →ₗ[ℝ] g →ₗ[ℝ] g) : g →ₗ[ℝ] g :=
  ((derivedAlg br).starProjection : g →L[ℝ] g)

theorem projD_mem (br : g →ₗ[ℝ] g →ₗ[ℝ] g) (x : g) : projD br x ∈ derivedAlg br :=
  Submodule.starProjection_apply_mem _ x

theorem projD_eq_self {br : g →ₗ[ℝ] g →ₗ[ℝ] g} {x : g} (hx : x ∈ derivedAlg br) :
    projD br x = x :=
  Submodule.starProjection_eq_self_iff.2 hx

theorem sub_projD_mem_centre {br : g →ₗ[ℝ] g →ₗ[ℝ] g} (h : IsCompactTypeBracket br) (x : g) :
    x - projD br x ∈ centreOf br := by
  rw [← derivedAlg_orthogonal h]
  exact Submodule.sub_starProjection_mem_orthogonal x

/-- An element with zero projection is central. -/
theorem bracket_eq_zero_of_projD_eq_zero {br : g →ₗ[ℝ] g →ₗ[ℝ] g} (h : IsCompactTypeBracket br)
    {x : g} (hx : projD br x = 0) (y : g) : br y x = 0 := by
  have hc := sub_projD_mem_centre h x
  rw [hx, sub_zero, mem_centreOf] at hc
  exact hc y

/-- **Equivariance of the projection.** A Lie automorphism (`A` bracket-preserving with a right
inverse `B`) preserves the derived algebra and the centre, so it commutes with `projD`. -/
theorem projD_comm_aut {br : g →ₗ[ℝ] g →ₗ[ℝ] g} (h : IsCompactTypeBracket br)
    (A B : g →ₗ[ℝ] g) (hAB : ∀ x, A (B x) = x) (hA : ∀ x y, A (br x y) = br (A x) (A y))
    (x : g) : projD br (A x) = A (projD br x) := by
  have hD : ∀ u ∈ derivedAlg br, A u ∈ derivedAlg br := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, b, rfl⟩ := hv
      exact Submodule.subset_span ⟨A a, A b, (hA a b).symm⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  have hZ : ∀ z ∈ centreOf br, A z ∈ centreOf br := by
    intro z hz
    rw [mem_centreOf] at hz ⊢
    intro y
    rw [← hAB y, ← hA, hz, map_zero]
  apply Submodule.eq_starProjection_of_mem_orthogonal (hD _ (projD_mem br x))
  rw [← map_sub, derivedAlg_orthogonal h]
  exact hZ _ (sub_projD_mem_centre h x)

end CompactType

/-! ### Lie words -/

/-- Lie words in `k` variables. -/
inductive LieWord (k : ℕ) : Type
  | var : Fin k → LieWord k
  | bracket : LieWord k → LieWord k → LieWord k

/-- Evaluation of a Lie word with a given bilinear bracket. -/
def LieWord.eval {V : Type*} [AddCommGroup V] [Module ℝ V] (br : V →ₗ[ℝ] V →ₗ[ℝ] V) {k : ℕ}
    (f : Fin k → V) : LieWord k → V
  | .var i => f i
  | .bracket w₁ w₂ => br (w₁.eval br f) (w₂.eval br f)

/-! ### Record models and closure families -/

/-- An abstract **record model**: the record algebra `X` (bracket `brX`, inner product giving the
`L²` norm), a group `G` acting linearly, and a family of `G`-invariant, irreducible type subspaces
spanning `X`, on each of which the bracket acts nontrivially. -/
structure RecordModel (G : Type*) [Group G] (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (T : Type*) where
  /-- The bracket of the record algebra. -/
  brX : X →ₗ[ℝ] X →ₗ[ℝ] X
  /-- The symmetry action. -/
  act : G →* (X →ₗ[ℝ] X)
  /-- The type subspaces. -/
  type : T → Submodule ℝ X
  type_invariant : ∀ τ σ, ∀ f ∈ type τ, act σ f ∈ type τ
  type_irreducible : ∀ τ (W : Submodule ℝ X), W ≤ type τ →
    (∀ σ, ∀ f ∈ W, act σ f ∈ W) → W = ⊥ ∨ W = type τ
  spans : ⨆ τ, type τ = ⊤
  acts_nontrivially : ∀ τ, ∀ f ∈ type τ, f ≠ 0 → ∃ h, brX h f ≠ 0

/-- The **S³ record model** (record domain 3D): types indexed by doubled `Spin(4)` types, nonzero
exactly on the record types `|a - b| = 1`, of dimension `(2a+1)(2b+1)`. The `SO(4)`-finite
divergence-free vector fields on S³, with `G = SO(4)` and the Killing fields acting by Lie
derivative, have this shape (text `S3_NOGO_PROOF.md` §1, Proposition 1, and §6 for the nontrivial
action; proved in the text, not in Lean). -/
structure S3RecordModel (G : Type*) [Group G] (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] extends RecordModel G X (ℕ × ℕ) where
  finite_type : ∀ τ, FiniteDimensional ℝ (type τ)
  finrank_type : ∀ τ, IsA τ → Module.finrank ℝ (type τ) = dimT τ
  type_eq_bot : ∀ τ, ¬ IsA τ → type τ = ⊥

/-- A **compact closure family** on a record model: compact-type brackets `br_N` on `g_N`, `G`
acting by Lie automorphisms, and linear maps `p_N : X → g_N` that are equivariant, surjective,
consistent on every fixed Lie word, and `L²`-convergent (`‖p_N f‖ → ‖f‖`). -/
structure CompactClosure {G : Type*} [Group G] {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : Type*} (M : RecordModel G X T) (g : ℕ → Type*)
    [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
    [∀ N, FiniteDimensional ℝ (g N)] where
  br : ∀ N, g N →ₗ[ℝ] g N →ₗ[ℝ] g N
  compact : ∀ N, IsCompactTypeBracket (br N)
  act : ∀ N, G →* (g N →ₗ[ℝ] g N)
  act_aut : ∀ N σ x y, act N σ (br N x y) = br N (act N σ x) (act N σ y)
  p : ∀ N, X →ₗ[ℝ] g N
  equivariant : ∀ N σ f, p N (M.act σ f) = act N σ (p N f)
  surjective : ∀ N, Function.Surjective (p N)
  word_consistent : ∀ (k : ℕ) (w : LieWord k) (f : Fin k → X),
    Tendsto (fun N => ‖p N (w.eval M.brX f) - w.eval (br N) (fun i => p N (f i))‖) atTop (𝓝 0)
  converges : ∀ f : X, Tendsto (fun N => ‖p N f‖) atTop (𝓝 ‖f‖)

section Family

variable {G : Type*} [Group G] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {T : Type*} {M : RecordModel G X T} {g : ℕ → Type*} [∀ N, NormedAddCommGroup (g N)]
  [∀ N, InnerProductSpace ℝ (g N)] [∀ N, FiniteDimensional ℝ (g N)]

theorem act_mul_inv {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : G →* (V →ₗ[ℝ] V)) (σ : G)
    (x : V) : ρ σ (ρ σ⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- `π_N ∘ p_N` is equivariant. -/
theorem projD_p_equivariant (F : CompactClosure M g) (N : ℕ) (σ : G) (f : X) :
    projD (F.br N) (F.p N (M.act σ f)) = F.act N σ (projD (F.br N) (F.p N f)) := by
  rw [F.equivariant]
  exact projD_comm_aut (F.compact N) (F.act N σ) (F.act N σ⁻¹) (act_mul_inv (F.act N) σ)
    (F.act_aut N σ) _

/-- **Step (e), analytic half.** If `[h, f] ≠ 0` in the record algebra, then for all large `N`
the image of `f` is not central (its projection to `[g_N, g_N]` is nonzero). Uses only the word
`[x₁, x₂]` and `L²` convergence. -/
theorem eventually_projD_ne_zero (F : CompactClosure M g) {f h : X} (hhf : M.brX h f ≠ 0) :
    ∀ᶠ N in atTop, projD (F.br N) (F.p N f) ≠ 0 := by
  set c := ‖M.brX h f‖ / 2 with hc
  have hpos : 0 < ‖M.brX h f‖ := norm_pos_iff.2 hhf
  have hc0 : 0 < c := by positivity
  have hclt : c < ‖M.brX h f‖ := by linarith
  have hw := F.word_consistent 2 (.bracket (.var 0) (.var 1)) ![h, f]
  have h1 : ∀ᶠ N in atTop, c < ‖F.p N (M.brX h f)‖ :=
    (F.converges (M.brX h f)).eventually (lt_mem_nhds hclt)
  have h2 : ∀ᶠ N in atTop,
      ‖F.p N (M.brX h f) - F.br N (F.p N h) (F.p N f)‖ < c := by
    have := hw.eventually (gt_mem_nhds hc0)
    simpa [LieWord.eval] using this
  filter_upwards [h1, h2] with N hN1 hN2 hzero
  have hb : F.br N (F.p N h) (F.p N f) = 0 :=
    bracket_eq_zero_of_projD_eq_zero (F.compact N) hzero _
  rw [hb, sub_zero] at hN2
  linarith

/-- **Schur's lemma** for `π_N ∘ p_N` on an irreducible type: if it is nonzero on the type, it is
injective there. -/
theorem schur_injective (F : CompactClosure M g) (N : ℕ) (τ : T)
    (hne : ∃ f ∈ M.type τ, projD (F.br N) (F.p N f) ≠ 0) :
    ∀ f ∈ M.type τ, projD (F.br N) (F.p N f) = 0 → f = 0 := by
  let W : Submodule ℝ X := M.type τ ⊓ LinearMap.ker (projD (F.br N) ∘ₗ F.p N)
  have hW : W ≤ M.type τ := inf_le_left
  have hinv : ∀ σ, ∀ f ∈ W, M.act σ f ∈ W := by
    intro σ f hf
    refine ⟨M.type_invariant τ σ f hf.1, ?_⟩
    have h0 : projD (F.br N) (F.p N f) = 0 := hf.2
    change projD (F.br N) (F.p N (M.act σ f)) = 0
    rw [projD_p_equivariant, h0, map_zero]
  rcases M.type_irreducible τ W hW hinv with hbot | htop
  · intro f hf h0
    have : f ∈ W := ⟨hf, h0⟩
    rw [hbot] at this
    exact (Submodule.mem_bot ℝ).1 this
  · exfalso
    obtain ⟨f, hf, hne⟩ := hne
    rw [← htop] at hf
    exact hne hf.2

/-- A single Lie algebra `(g₀, br)` with `G`-action `act` **excludes** the record type `τ` if its
derived algebra `[g₀, g₀]` admits no injective `G`-equivariant linear embedding of `M.type τ`.
This constrains one finite-dimensional `G`-Lie algebra at a time and makes no reference to any
closure map `p_N`, convergence, or Lie-word consistency. -/
def ExcludesTypeIn (M : RecordModel G X T) (τ : T)
    {g₀ : Type*} [NormedAddCommGroup g₀] [InnerProductSpace ℝ g₀]
    (br : g₀ →ₗ[ℝ] g₀ →ₗ[ℝ] g₀) (act : G →* (g₀ →ₗ[ℝ] g₀)) : Prop :=
  ¬ ∃ φ : M.type τ →ₗ[ℝ] derivedAlg br,
    Function.Injective φ ∧
    ∀ σ (x : M.type τ),
      (φ ⟨M.act σ x, M.type_invariant τ σ x x.2⟩ : g₀) = act σ (φ x)

/-- **Schur embedding.** An irreducible type that is not sent into the centre embeds
`G`-equivariantly and injectively into `[g_N, g_N]` via `π_N ∘ p_N`. -/
theorem schur_embed_derived (F : CompactClosure M g) (N : ℕ) (τ : T)
    (hne : ∃ f ∈ M.type τ, projD (F.br N) (F.p N f) ≠ 0) :
    ∃ φ : M.type τ →ₗ[ℝ] derivedAlg (F.br N),
      Function.Injective φ ∧
      ∀ σ (x : M.type τ),
        (φ ⟨M.act σ x, M.type_invariant τ σ x x.2⟩ : g N) = F.act N σ (φ x) := by
  let φ : M.type τ →ₗ[ℝ] derivedAlg (F.br N) :=
    LinearMap.codRestrict _ ((projD (F.br N) ∘ₗ F.p N) ∘ₗ (M.type τ).subtype)
      fun x => projD_mem _ _
  refine ⟨φ, ?_, fun σ x => projD_p_equivariant F N σ x⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : projD (F.br N) (F.p N x) = 0 := by
    have := congrArg Subtype.val hx
    simpa [φ] using this
  exact Subtype.ext (schur_injective F N τ hne x x.2 h0)

/-- An irreducible type that is not sent into the centre embeds in `[g_N, g_N]`. -/
theorem finrank_type_le_derived (F : CompactClosure M g) (N : ℕ) (τ : T)
    [FiniteDimensional ℝ (M.type τ)] (hne : ∃ f ∈ M.type τ, projD (F.br N) (F.p N f) ≠ 0) :
    Module.finrank ℝ (M.type τ) ≤ Module.finrank ℝ (derivedAlg (F.br N)) := by
  obtain ⟨φ, hφ, _⟩ := schur_embed_derived F N τ hne
  exact LinearMap.finrank_le_finrank_of_injective hφ

/-- **The exclusion skeleton.** If a nonzero irreducible record type `τ` admits no injective
`G`-equivariant embedding into any derived algebra `[g_N, g_N]`, there is no compact closure
family. The contradiction comes from `eventually_projD_ne_zero` (word consistency plus `L²`
convergence) pushing a vector of `M.type τ` out of the centre, and `schur_embed_derived`
(`schur_injective`) forcing the whole irreducible representation `M.type τ` into `[g_N, g_N]`. -/
theorem no_closure_of_excludes (F : CompactClosure M g) (τ : T) (hne : M.type τ ≠ ⊥)
    (hex : ∀ N, ExcludesTypeIn M τ (F.br N) (F.act N)) : False := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨h, hh⟩ := M.acts_nontrivially τ f hf hf0
  obtain ⟨N, hN⟩ := (eventually_projD_ne_zero F hh).exists
  exact hex N (schur_embed_derived F N τ ⟨f, hf, hN⟩)

/-- **The skeleton (Stage 1).** If every derived algebra `[g_N, g_N]` has dimension at most `B`
and some record type has dimension greater than `B`, there is no compact closure family. -/
theorem no_closure_of_bounded (F : CompactClosure M g) (B : ℕ)
    (hB : ∀ N, Module.finrank ℝ (derivedAlg (F.br N)) ≤ B) (τ : T)
    [FiniteDimensional ℝ (M.type τ)] (hτ : B < Module.finrank ℝ (M.type τ)) : False := by
  have hne : M.type τ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hτ
    omega
  refine no_closure_of_excludes F τ hne fun N ⟨φ, hφ, _⟩ => ?_
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  have h2 := hB N
  omega

end Family

/-! ### The S³ record: content, surjectivity bound, named input, main theorem -/

section S3

variable {G : Type*} [Group G] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {g : ℕ → Type*} [∀ N, NormedAddCommGroup (g N)] [∀ N, InnerProductSpace ℝ (g N)]
  [∀ N, FiniteDimensional ℝ (g N)]

/-- The **content** of `[g_N, g_N]`: the record types whose image under `π_N ∘ p_N` is nonzero
(equivalently, not central). Searched in a box that provably contains all of them
(`mem_content`). -/
noncomputable def content (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (Module.finrank ℝ (g N) + 1) ×ˢ
    Finset.range (Module.finrank ℝ (g N) + 1)).filter
      fun τ => IsA τ ∧ ∃ f ∈ M.type τ, projD (F.br N) (F.p N f) ≠ 0

theorem mem_content (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g) (N : ℕ)
    (τ : ℕ × ℕ) :
    τ ∈ content M F N ↔ IsA τ ∧ ∃ f ∈ M.type τ, projD (F.br N) (F.p N f) ≠ 0 := by
  classical
  simp only [content, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := M.finite_type τ
    have h1 := finrank_type_le_derived F N τ h.2
    have h2 := Submodule.finrank_le (derivedAlg (F.br N))
    rw [M.finrank_type τ h.1, dimT] at h1
    constructor <;> nlinarith

theorem finrank_finset_sup_le {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} (s : Finset ι) (W : ι → Submodule ℝ V) :
    Module.finrank ℝ ↥(s.sup W) ≤ ∑ i ∈ s, Module.finrank ℝ (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)

/-- **Surjectivity bound.** `dim [g_N, g_N]` is at most the total dimension of the content. -/
theorem finrank_derived_le_dimSum (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (N : ℕ) : Module.finrank ℝ (derivedAlg (F.br N)) ≤ dimSum (content M F N).val := by
  classical
  set φ : X →ₗ[ℝ] g N := projD (F.br N) ∘ₗ F.p N with hφ
  have hD : derivedAlg (F.br N) ≤ LinearMap.range φ := by
    intro d hd
    obtain ⟨x, hx⟩ := F.surjective N d
    exact ⟨x, by simp [φ, hx, projD_eq_self hd]⟩
  have hR : LinearMap.range φ ≤ (content M F N).sup fun τ => (M.type τ).map φ := by
    rw [LinearMap.range_eq_map, ← M.spans, Submodule.map_iSup]
    refine iSup_le fun τ => ?_
    by_cases hτ : τ ∈ content M F N
    · exact Finset.le_sup (f := fun τ => (M.type τ).map φ) hτ
    · have hzero : ∀ x ∈ M.type τ, φ x = 0 := by
        intro x hx
        by_cases hA : IsA τ
        · by_contra hx0
          exact hτ ((mem_content M F N τ).2 ⟨hA, x, hx, hx0⟩)
        · rw [M.type_eq_bot τ hA, Submodule.mem_bot] at hx
          rw [hx, map_zero]
      refine le_trans ?_ bot_le
      rintro _ ⟨x, hx, rfl⟩
      simp [hzero x hx]
  have hsum : ∑ τ ∈ content M F N, Module.finrank ℝ ((M.type τ).map φ) ≤
      ∑ τ ∈ content M F N, dimT τ := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    have := M.finite_type τ
    rw [← M.finrank_type τ ((mem_content M F N τ).1 hτ).1]
    exact Submodule.finrank_map_le φ (M.type τ)
  calc Module.finrank ℝ (derivedAlg (F.br N))
      ≤ Module.finrank ℝ ↥((content M F N).sup fun τ => (M.type τ).map φ) :=
        Submodule.finrank_mono (hD.trans hR)
    _ ≤ ∑ τ ∈ content M F N, Module.finrank ℝ ((M.type τ).map φ) :=
        finrank_finset_sup_le _ _
    _ ≤ ∑ τ ∈ content M F N, dimT τ := hsum
    _ = dimSum (content M F N).val := by
        rw [dimSum, Finset.sum_eq_multiset_sum]

/-- **Named input: the Killing–Cartan step (text §5.3, with §3 and §5.1).**

For every `N`, the content of `[g_N, g_N]` (`content`: the record types not sent into the
centre) has the shape allowed by the classification of compact simple Lie algebras: it is the
adjoint content of `su(V)`, `so(V)` or `sp(V)` for some `sl₂ ⊕ sl₂`-module `V`, or its total
dimension is that of an exceptional algebra (`14, 52, 78, 133, 248`).

Mathematical facts this stands for, and nothing else:
1. by surjectivity, Schur and multiplicity one, `[g_N, g_N] ⊗ ℂ` is `⊕_{τ ∈ content} V_τ` as an
   `SO(4)`-module (text §1–§2);
2. `SO(4)` acts on `[g_N, g_N]` through a Lie map `φ : so(4) → [g_N, g_N]` (text §3; its algebraic
   half is `Unification.S3Closure.lift_through_ad`), and there are at most two simple ideals, two
   only for `so(4) = su(2) ⊕ su(2)` (text §5.1);
3. the **Killing–Cartan classification**: a compact simple Lie algebra has complexification
   `sl(V)`, `so(V)`, `sp(V)` (defining module `V`, adjoint `V ⊗ V ⊖ ℂ`, `Λ²V`, `S²V`) or is
   exceptional with dimension in `{14, 52, 78, 133, 248}`. Sources: Humphreys, *Introduction to Lie
   Algebras and Representation Theory*, §11.4 (with §14, §18); Knapp, *Lie Groups Beyond an
   Introduction*, Thm 6.11 (compact real forms).

It is strictly weaker than `s3_no_compact_closure`: it constrains each `g_N` separately and says
nothing about convergence or word consistency. -/
structure KillingCartanInput (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g) :
    Prop where
  classified : ∀ N, ClassicalOrExceptional (content M F N).val

/-- **Narrowed named input: single-type exclusion.**

For every `N` separately, the derived algebra `[g_N, g_N]` of `(g_N, br_N, act_N)` admits no
injective `G`-equivariant linear embedding of the irreducible S³ record type `τ` (for the main
theorem, `τ = (16, 14)`, i.e. spin `(8, 7)` of dimension `255`).

**Why it is strictly weaker than `KillingCartanInput`:**
`KillingCartanInput` requires each `content M F N` to have classical (`su`, `so`, `sp`) or
exceptional (`14, 52, 78, 133, 248`) shape, which via `admissible_bound` caps `dimSum` at `248`.
`ExcludesType M F (16, 14)` drops the entire Killing–Cartan classification, the bound `248`, and
even the weaker dimension cap `dimSum ≤ 254` (`excludesType_of_dimSum_le`): it allows `[g_N, g_N]`
to have arbitrary structure and arbitrarily large dimension as long as the single `G`-type `(8, 7)`
does not embed equivariantly into it. Even the intermediate bound `dimSum ≤ 254` is strictly weaker
than `ClassicalOrExceptional` (`dimSum_le_254_strictly_weaker`).

**Why it is not hollow (not the conclusion in disguise):**
Each condition `ExcludesTypeIn M.toRecordModel τ (F.br N) (F.act N)` constrains a single
finite-dimensional `G`-Lie algebra `(g_N, br_N, act_N)` in isolation and does not mention the
closure maps `p_N`, Lie-word consistency, or `L²` convergence. It holds trivially for every abelian
compact-type algebra (`excludesTypeIn_zero_bracket`) and every algebra of derived dimension `< 255`
(`excludesTypeIn_of_finrank_derived_lt`). The contradiction in `s3_no_compact_closure'` still
comes from `eventually_projD_ne_zero` (word consistency plus `L²` convergence) forcing a vector of
`M.type (16, 14)` out of the centre, followed by `schur_embed_derived` (`schur_injective`,
equivariance and irreducibility) forcing an injective `G`-equivariant copy of the entire
255-dimensional representation `(16, 14)` into `[g_N, g_N]`. -/
structure ExcludesType (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (τ : ℕ × ℕ) : Prop where
  excludes : ∀ N, ExcludesTypeIn M.toRecordModel τ (F.br N) (F.act N)

/-- Any algebra whose derived algebra has dimension strictly below `dimT τ` excludes `τ`. -/
theorem excludesTypeIn_of_finrank_derived_lt (M : S3RecordModel G X) (τ : ℕ × ℕ) (hτ : IsA τ)
    {g₀ : Type*} [NormedAddCommGroup g₀] [InnerProductSpace ℝ g₀] [FiniteDimensional ℝ g₀]
    (br : g₀ →ₗ[ℝ] g₀ →ₗ[ℝ] g₀) (act : G →* (g₀ →ₗ[ℝ] g₀))
    (hdim : Module.finrank ℝ (derivedAlg br) < dimT τ) :
    ExcludesTypeIn M.toRecordModel τ br act := by
  intro ⟨φ, hφ, _⟩
  have := M.finite_type τ
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [M.finrank_type τ hτ] at h1
  omega

/-- Non-hollowness witness: any abelian compact-type algebra (`br = 0`, any finite dimension, any
`G`-action) excludes every record type `τ`. -/
theorem excludesTypeIn_zero_bracket (M : S3RecordModel G X) (τ : ℕ × ℕ) (hτ : IsA τ)
    {g₀ : Type*} [NormedAddCommGroup g₀] [InnerProductSpace ℝ g₀] [FiniteDimensional ℝ g₀]
    (act : G →* (g₀ →ₗ[ℝ] g₀)) :
    ExcludesTypeIn M.toRecordModel τ (0 : g₀ →ₗ[ℝ] g₀ →ₗ[ℝ] g₀) act := by
  refine excludesTypeIn_of_finrank_derived_lt M τ hτ 0 act ?_
  have hbot : derivedAlg (0 : g₀ →ₗ[ℝ] g₀ →ₗ[ℝ] g₀) = ⊥ := by
    rw [derivedAlg, Submodule.span_eq_bot]
    rintro w ⟨x, y, rfl⟩
    simp
  rw [hbot, finrank_bot, dimT]
  positivity

/-- A direct dimension bound on `content M F N` (in particular `dimSum ≤ 254` for `τ = (16, 14)`)
implies `ExcludesType M F τ` via `finrank_derived_le_dimSum`. -/
theorem excludesType_of_dimSum_le (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (τ : ℕ × ℕ) (hτ : IsA τ) (hB : ∀ N, dimSum (content M F N).val < dimT τ) :
    ExcludesType M F τ where
  excludes N := excludesTypeIn_of_finrank_derived_lt M τ hτ (F.br N) (F.act N)
    (lt_of_le_of_lt (finrank_derived_le_dimSum M F N) (hB N))

/-- **Step (d) for the family.** Under the named input, every derived algebra has dimension at
most `248`. -/
theorem finrank_derived_le_248 (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (hKC : KillingCartanInput M F) (N : ℕ) :
    Module.finrank ℝ (derivedAlg (F.br N)) ≤ 248 := by
  refine (finrank_derived_le_dimSum M F N).trans (admissible_bound ⟨(content M F N).nodup, ?_⟩
    (hKC.classified N))
  intro τ hτ
  exact ((mem_content M F N τ).1 hτ).1

/-- The Killing–Cartan input implies the narrowed single-type exclusion `ExcludesType M F (16, 14)`
through `admissible_bound` (`dimSum ≤ 248 < 255 = dimT (16, 14)`). -/
theorem KillingCartanInput.toExcludesType {M : S3RecordModel G X}
    {F : CompactClosure M.toRecordModel g} (hKC : KillingCartanInput M F) :
    ExcludesType M F (16, 14) := by
  refine excludesType_of_dimSum_le M F (16, 14) (Or.inl rfl) fun N => ?_
  have h248 : dimSum (content M F N).val ≤ 248 :=
    admissible_bound ⟨(content M F N).nodup, fun τ hτ => ((mem_content M F N τ).1 hτ).1⟩
      (hKC.classified N)
  have h255 : dimT (16, 14) = 255 := by decide
  omega

/-- **The S³ closure no-go (narrowed input).** No compact closure family exists on the S³ record
model if every derived algebra `[g_N, g_N]` excludes a `G`-equivariant embedding of the single
record type `(16, 14)` (spin `(8, 7)`). -/
theorem s3_no_compact_closure' (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (hE : ExcludesType M F (16, 14)) : False := by
  have := M.finite_type (16, 14)
  have hne : M.type (16, 14) ≠ ⊥ := by
    intro h
    have hfr := M.finrank_type (16, 14) (Or.inl rfl)
    rw [h, finrank_bot] at hfr
    have : dimT (16, 14) = 255 := by decide
    omega
  exact no_closure_of_excludes F (16, 14) hne hE.excludes

/-- **The S³ closure no-go** (record domain 3D). Corollary of `s3_no_compact_closure'` under the
Killing–Cartan named input: there is no sequence of finite-dimensional compact-type Lie algebras
`g_N` with surjective `SO(4)`-equivariant maps from the divergence-free fields of S³ (abstracted as
an `S3RecordModel`), consistent on every Lie word and `L²`-convergent. -/
theorem s3_no_compact_closure (M : S3RecordModel G X) (F : CompactClosure M.toRecordModel g)
    (hKC : KillingCartanInput M F) : False :=
  s3_no_compact_closure' M F hKC.toExcludesType

/-- Strict weakness at the content level: even the intermediate cap `dimSum C ≤ 254` (which implies
`ExcludesType M F (16, 14)` via `excludesType_of_dimSum_le`) is strictly weaker than
`ClassicalOrExceptional`, witnessed by the single admissible type `(4, 2)` of dimension `15`. -/
theorem dimSum_le_254_strictly_weaker :
    ∃ C : Multiset (ℕ × ℕ), Admissible3 C ∧ dimSum C ≤ 254 ∧ ¬ ClassicalOrExceptional C := by
  refine ⟨{(4, 2)}, by decide, by decide, ?_⟩
  have hA : Admissible3 ({(4, 2)} : Multiset (ℕ × ℕ)) := by decide
  have hdim : dimSum ({(4, 2)} : Multiset (ℕ × ℕ)) = 15 := by decide
  rintro (⟨V, hV⟩ | ⟨V, hV⟩ | ⟨V, hV⟩ | hE)
  · have h3 := su_bound V (hV ▸ hA)
    rw [← hV, hdim] at h3
    omega
  · rcases so_shape V (hV ▸ hA) with rfl | ⟨τ, hτ, rfl⟩
    · simp [alt2V] at hV
    · have hne : ∀ τ ∈ soList, dimSum (alt2V [τ]) ≠ 15 := by decide
      exact hne τ hτ (by rw [← hV, hdim])
  · rcases sp_shape V (hV ▸ hA) with rfl | ⟨τ, hτ, rfl⟩
    · simp [sym2V] at hV
    · have hne : ∀ τ ∈ spList, dimSum (sym2V [τ]) ≠ 15 := by decide
      exact hne τ hτ (by rw [← hV, hdim])
  · rw [hdim] at hE
    revert hE
    decide

end S3

end Unification.S3Closure

/-! ### Audit -/
#print axioms Unification.S3Closure.mem_centreOf
#print axioms Unification.S3Closure.derivedAlg_orthogonal
#print axioms Unification.S3Closure.projD_mem
#print axioms Unification.S3Closure.projD_eq_self
#print axioms Unification.S3Closure.sub_projD_mem_centre
#print axioms Unification.S3Closure.bracket_eq_zero_of_projD_eq_zero
#print axioms Unification.S3Closure.projD_comm_aut
#print axioms Unification.S3Closure.act_mul_inv
#print axioms Unification.S3Closure.projD_p_equivariant
#print axioms Unification.S3Closure.eventually_projD_ne_zero
#print axioms Unification.S3Closure.schur_injective
#print axioms Unification.S3Closure.schur_embed_derived
#print axioms Unification.S3Closure.finrank_type_le_derived
#print axioms Unification.S3Closure.no_closure_of_excludes
#print axioms Unification.S3Closure.no_closure_of_bounded
#print axioms Unification.S3Closure.mem_content
#print axioms Unification.S3Closure.finrank_finset_sup_le
#print axioms Unification.S3Closure.finrank_derived_le_dimSum
#print axioms Unification.S3Closure.excludesTypeIn_of_finrank_derived_lt
#print axioms Unification.S3Closure.excludesTypeIn_zero_bracket
#print axioms Unification.S3Closure.excludesType_of_dimSum_le
#print axioms Unification.S3Closure.finrank_derived_le_248
#print axioms Unification.S3Closure.KillingCartanInput.toExcludesType
#print axioms Unification.S3Closure.s3_no_compact_closure'
#print axioms Unification.S3Closure.s3_no_compact_closure
#print axioms Unification.S3Closure.dimSum_le_254_strictly_weaker
