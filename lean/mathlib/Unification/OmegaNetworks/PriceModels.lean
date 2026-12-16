-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceContact

/-! # Spectral spaces and wire models under extension of the field -/

namespace Unification.OmegaNetworks.Compression.Routing
open Spectral

variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
variable {Y : Type*} [MetricSpace Y]

variable (K Y) in
def SpectralSpace : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → Y),
    ∃ P : Tensor K S → ℝ, (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
      ∀ D : ℝ, 0 < D → (∀ a b, dist (x a) (x b) ≤ D) → Realized x P D

variable (K) in
def Represents [Fintype T] [DecidableEq T] (P : Tensor K T → ℝ) (x : T → Y) : Prop :=
  (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (z : S → T) (D : ℝ),
      0 < D → (∀ a b, dist (x (z a)) (x (z b)) ≤ D) →
        Realized (x ∘ z) (P ∘ Tensor.place z) D

end Unification.OmegaNetworks.Compression.Routing

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor
open scoped NNReal

variable {K L S : Type} [Field K] [Field L] [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem extend_field_real [Nonempty S] [Algebra K L] (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  have h (A : Tensor K S) : 0 ≤ f A := by simpa using hf (zero_le A)
  let g : Tensor K S →+* ℝ≥0 :=
    { toFun := fun A => ⟨f A, h A⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  obtain ⟨p, hp, he⟩ := extend_field L g hf
  exact ⟨NNReal.toRealHom.comp p, hp, fun A => congrArg NNReal.toReal (he A)⟩

end Unification.OmegaNetworks.Compression.Spectral.Tensor

namespace Unification.OmegaNetworks.Compression.Routing
open Spectral Set

variable {K S Y : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

theorem WireModels.extend_field [PseudoMetricSpace Y] (h : WireModels K Y)
    (L : Type) [Field L] [Algebra K L] : WireModels L Y := by
  intro B _ _ _ z D hp hb
  obtain ⟨P, h | ⟨d, hd, f, hf, rfl⟩, he⟩ := h B z D hp hb
  · rw [h] at he
    exact ⟨0, Or.inl rfl, he⟩
  · obtain ⟨g, hg, eg⟩ := Tensor.extend_field_real (L := L) f hf
    refine ⟨Tensor.values d g, .inr ⟨d, hd, g, hg, rfl⟩, fun i j => ?_⟩
    rw [← he i j, Tensor.values, Tensor.values, ← eg, Tensor.map_wire]

variable [MetricSpace Y]

theorem SpectralSpace.wireModels (h : SpectralSpace K Y) : WireModels K Y := by
  intro B _ _ _ x D hd hb
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨0, .inl rfl, fun i j => by rw [Subsingleton.elim i j, dist_self]; rfl⟩
  obtain ⟨P, _, hp⟩ := h B x
  have hz (i j : B) := (hb i j).trans (show D ≤ 2 * D by linarith)
  obtain ⟨Q, hQ, _, eq⟩ := (hp D hd hb).2 B x (fun i j => by cases i <;> cases j <;> exact hz _ _)
  have he (i j : B) : Q (Tensor.wire K (.inl i) (.inl j) 2) = dist (x i) (x j) := eq _ _
  exact ⟨Q ∘ Tensor.place Sum.inl,
    .inr (Tensor.ordinary_restrict hQ Sum.inl fun i j => (he i j).le.trans (hb i j)),
    fun i j => by rw [Function.comp_apply, Tensor.place_wire, he]⟩

private structure More (Y : Type) where
  U : Type
  [finiteSites : Fintype U]
  [eqSites : DecidableEq U]
  [inh : Nonempty U]
  z : U → Y

attribute [instance] More.finiteSites More.eqSites More.inh

private instance (s : More Y) : Nontrivial (S ⊕ s.U) :=
  ⟨.inl (Classical.arbitrary _), .inr (Classical.arbitrary _), by simp⟩

private def feasible (x : S → Y) (s : More Y) : Set (Tensor K S → ℝ) :=
  {P | ∃ D Q, Q ∈ Tensor.ordinary K (S ⊕ s.U) D ∧ (∀ A, Q (Tensor.pad s.U A) = P A) ∧
    ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j)}

private theorem feasible_bound (x : S → Y) (s : More Y) {P : Tensor K S → ℝ}
    (h : P ∈ feasible x s) (E : ℝ) (he : ∀ i j, dist (Sum.elim x s.z i) (Sum.elim x s.z j) ≤ E) :
    ∃ Q ∈ Tensor.ordinary K (S ⊕ s.U) (E * Fintype.card (S ⊕ s.U)),
      (∀ A, Q (Tensor.pad s.U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
  obtain ⟨_, Q, hQ, hp, hw⟩ := h
  refine ⟨Q, ?_, hp, hw⟩
  have h' := Tensor.ordinary_restrict hQ id fun i j => (hw i j).le.trans (he i j)
  simpa only [Function.comp_def, Tensor.place_id] using h'

omit [DecidableEq S] [Nonempty S] in
private theorem diameter_bound (z : S → Y) : ∃ D > 0, ∀ i j, dist (z i) (z j) ≤ D := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p : S × S => dist (z p.1) (z p.2))).bddAbove
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _),
    fun i j => (hD ⟨(i, j), rfl⟩).trans (le_max_left _ _)⟩

private theorem feasible_compact (x : S → Y) (s : More Y) : IsCompact (feasible (K := K) x s) := by
  let z := Sum.elim x s.z
  obtain ⟨D, _, hd⟩ := diameter_bound z
  let V := Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) ∩
    {Q | ∀ i j, Q (Tensor.wire K i j 2) = dist (z i) (z j)}
  have hc : IsCompact V := by
    apply (Tensor.compact_ordinary _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply _) continuous_const
  let p (Q : Tensor K (S ⊕ s.U) → ℝ) := Q ∘ Tensor.pad s.U
  have hp : feasible x s = p '' V := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, he, hw⟩ := feasible_bound x s h D hd
      exact ⟨Q, ⟨hQ, hw⟩, funext he⟩
    · rintro ⟨Q, ⟨hQ, hw⟩, rfl⟩
      exact ⟨_, Q, hQ, fun _ => rfl, hw⟩
  rw [hp]
  exact hc.image (continuous_pi fun _ => continuous_apply _)

private theorem feasible_mono (x : S → Y) (s t : More Y) (e : s.U → t.U)
    (he : ∀ i, t.z (e i) = s.z i) : feasible (K := K) x t ⊆ feasible x s := by
  rintro P ⟨_, Q, hQ, hp, hw⟩
  let f := Sum.map (id : S → S) e
  have hf (i) : Sum.elim x t.z (f i) = Sum.elim x s.z i := by
    cases i with
    | inl => rfl
    | inr => exact he _
  have H (i j) : Q (Tensor.wire K (f i) (f j) 2) = dist (Sum.elim x s.z i) (Sum.elim x s.z j) := by
    rw [hw, hf, hf]
  obtain ⟨D, _, hd⟩ := diameter_bound (Sum.elim x s.z)
  refine ⟨_, Q ∘ Tensor.place f, Tensor.ordinary_restrict hQ f (fun i j => (H i j).le.trans (hd i j)),
    fun A => ?_, fun i j => by rw [Function.comp_apply, Tensor.place_wire, H]⟩
  rw [Function.comp_apply, ← Tensor.place_inl, ← Tensor.place_comp,
    show f ∘ Sum.inl = Sum.inl from rfl, Tensor.place_inl, hp]

theorem WireModels.spectralSpace (h : WireModels K Y) : SpectralSpace K Y := by
  intro S _ _ _ x
  let V := feasible (K := K) x
  let _ : Nonempty (More Y) := ⟨⟨S, x⟩⟩
  have hc (s) := feasible_compact (K := K) x s
  have hn (s) : (V s).Nonempty := by
    obtain ⟨D, hd, hb⟩ := diameter_bound (Sum.elim x s.z)
    obtain ⟨Q, hQ, he⟩ := h _ _ D hd hb
    have ho : Q ∈ Tensor.ordinary K (S ⊕ s.U) (D * Fintype.card (S ⊕ s.U)) :=
      hQ.elim (fun e => e.symm ▸ Tensor.zero_ordinary (by positivity)) id
    exact ⟨Q ∘ Tensor.pad s.U, _, Q, ho, fun _ => rfl, he⟩
  have hd : Directed (· ⊇ ·) V := by
    intro s t
    let u : More Y := ⟨s.U ⊕ t.U, Sum.elim s.z t.z⟩
    exact ⟨u, feasible_mono x s u Sum.inl fun _ => rfl, feasible_mono x t u Sum.inr fun _ => rfl⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V hd hn hc (fun s => (hc s).isClosed)
  have hp (s) := Set.mem_iInter.mp hP s
  refine ⟨P, ?_, fun D _ hD => ⟨hD, ?_⟩⟩
  · obtain ⟨_, Q, _, e, w⟩ := hp ⟨S, x⟩
    intro a b
    rw [← e, ← Tensor.place_inl, Tensor.place_wire]
    exact w _ _
  · intro U _ _ _ z hz
    exact feasible_bound x ⟨U, z⟩ (hp _) _ hz

theorem SpectralSpace.extend_field (h : SpectralSpace K Y) (L : Type) [Field L] [Algebra K L] :
    SpectralSpace L Y :=
  (h.wireModels.extend_field L).spectralSpace

end Unification.OmegaNetworks.Compression.Routing
end
