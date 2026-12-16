-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSharp
import Unification.OmegaNetworks.PriceColoring
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Address length for plane motions

Choose the number of ordinary coordinates sufficiently large for any
prescribed reduction of the address length. Pad by fewer than a factor
of two. All motions on a given plane preserve the same partition.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open scoped Classical

private theorem sizes (q v w m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (hv : m * (2 + w) ≤ v + w) :
    ∃ K : ℕ, ∀ h : ℕ, ∃ r c : ℕ, 0 < c ∧
      2 ^ h ≤ q ^ ((v + w) * r) * c ∧ q ^ ((v + w) * r) * c < 2 ^ (h + 1) ∧
      q ^ ((2 + w) * r) * c ≤ 2 ^ (h / m + K) := by
  let b := q ^ (v + w)
  have hb : 1 < b := one_lt_pow₀ (by omega) (by nlinarith)
  refine ⟨1 + Nat.clog 2 b, fun h => ?_⟩
  let n := 2 ^ h
  have hn : 0 < n := by unfold n; positivity
  let r := Nat.log b n
  let a := b ^ r
  let c := (n - 1) / a + 1
  have ha : 0 < a := by unfold a; positivity
  have heq : q ^ ((v + w) * r) = a := pow_mul _ _ _
  have hlo : a ≤ n := Nat.pow_log_le_self b hn.ne'
  have hhi : n < a * b := by
    rw [show a * b = b ^ (r + 1) by rw [pow_succ]]
    exact Nat.lt_pow_succ_log_self hb n
  have hc : c ≤ b := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; omega)
  have hc' : n - 1 < a * c := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ha).mp (by unfold c; omega)
  have hc'' : a * c ≤ n - 1 + a := by
    unfold c
    rw [mul_add, mul_one, mul_comm a]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hsize : q ^ ((2 + w) * r) ≤ 2 ^ (h / m + 1) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne').mp
    rw [← pow_mul, ← pow_mul]
    calc
      q ^ ((2 + w) * r * m) = q ^ ((m * (2 + w)) * r) := by ring
      _ ≤ q ^ ((v + w) * r) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r hv)
      _ ≤ 2 ^ h := heq.le.trans hlo
      _ ≤ 2 ^ ((h / m + 1) * m) := Nat.pow_le_pow_right (by decide)
        ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le
  refine ⟨r, c, Nat.succ_pos _, ?_, ?_, ?_⟩
  · rw [heq]; change n ≤ _; omega
  · rw [heq, pow_succ]; change _ < n * 2; omega
  · rw [← Nat.add_assoc, pow_add]
    exact Nat.mul_le_mul hsize (hc.trans (Nat.le_pow_clog (by decide) b))

variable {k V W : Type} [Field k] [Fintype k]
  [AddCommGroup V] [Module k V] [Fintype V] [AddCommGroup W] [Module k W] [Fintype W]

private theorem card_labels (I R : ℕ → Type) [∀ j, Fintype (I j)] [∀ j, Fintype (R j)] (j : ℕ) :
    Fintype.card (Labels V I (Aux k W I R) j) =
      (Fintype.card k) ^ ((Module.finrank k V + Module.finrank k W) * Fintype.card (I j)) *
        Fintype.card (R j) := by
  have : Finite (W →ₗ[k] I j → k) :=
    Finite.of_injective (fun f : W →ₗ[k] I j → k => (f : W → I j → k)) DFunLike.coe_injective
  let : Fintype (W →ₗ[k] I j → k) := Fintype.ofFinite _
  rw [← Nat.card_eq_fintype_card]
  unfold Labels Aux
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun,
    Module.card_eq_pow_finrank (K := k) (V := V), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := k) (V := W →ₗ[k] I j → k),
    Module.finrank_linearMap, Module.finrank_pi, Nat.card_eq_fintype_card]
  ring

theorem address_sizes (m : ℕ) (hm : 0 < m)
    (hv : m * (2 + Module.finrank k W) ≤ Module.finrank k V + Module.finrank k W) :
    ∃ (I R : ℕ → Type) (_ : ∀ h, Fintype (I h)) (_ : ∀ h, Fintype (R h))
      (_ : ∀ h, Nonempty (R h)) (K : ℕ), ∀ h,
      2 ^ h ≤ Fintype.card (Labels V I (Aux k W I R) h) ∧
      Fintype.card (Labels V I (Aux k W I R) h) < 2 ^ (h + 1) ∧
      ∀ P : VPlane k V, Fintype.card (Labels P.1 I (Aux k W I R) h) ≤ 2 ^ (h / m + K) := by
  obtain ⟨K, hK⟩ := sizes (Fintype.card k) _ _ m Fintype.one_lt_card hm hv
  choose r c hc hl hu hd using hK
  refine ⟨fun h => Fin (r h), fun h => Fin (c h), inferInstance, inferInstance,
    fun h => ⟨⟨0, hc h⟩⟩, K, fun h => ?_⟩
  simp only [card_labels, Fintype.card_fin]
  exact ⟨hl h, hu h, fun P => by rw [P.2]; exact hd h⟩

omit [Fintype k] [Fintype V] in
/-- The second factor is the fixed capacity of a hop along this plane. -/
theorem plane_partition {J : Type} (I R : J → Type) (P : VPlane k V) :
    ∃ (D : Submodule k V) (f : ∀ j, Labels V I R j ≃ (I j → D) × Labels P.1 I R j),
      ∀ g ∈ motion I R P.1, ∀ j x, (f j (g j x)).1 = (f j x).1 := by
  obtain ⟨D, hD⟩ := P.1.exists_isCompl
  let e := (D.prodEquivOfIsCompl P.1 hD.symm).symm
  let f (j : J) : Labels V I R j ≃ (I j → D) × Labels P.1 I R j :=
    { toFun := fun x => (fun i => (e (x.1 i)).1, (fun i => (e (x.1 i)).2), x.2)
      invFun := fun y => (fun i => e.symm (y.1 i, y.2.1 i), y.2.2)
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  refine ⟨D, f, fun g hg j x => ?_⟩
  funext i
  change (e ((g j x).1 i)).1 = (e (x.1 i)).1
  have hz : (e ((g j x).1 i - x.1 i)).1 = 0 :=
    (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ hD.symm).mpr (hg j x i)
  simpa only [map_sub, Prod.fst_sub, sub_eq_zero] using hz

end Unification.OmegaNetworks.Compression.Routing
end

/-! # Choosing a single routing layout and test menu for all heights -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open scoped Classical
open Coloring

variable {F k V W L : Type} [Field F]

private theorem make_routes [Field k] [Fintype k] [AddCommGroup V] [Module k V] [Fintype V]
    [AddCommGroup W] [Module k W] [Fintype W] {c : ℕ} (hf : Factors F c)
    (hmod : HasModels F (flagPoint (K := k) (V := V)) Prod.fst Prod.fst
      (affineGraph (K := k) (V := W))) (hV : 2 ≤ Module.finrank k V) (hW : 4 < Module.finrank k W)
    (m : ℕ) (hm : 0 < m) (hd : m * (2 + Module.finrank k W) ≤ Module.finrank k V + Module.finrank k W) :
    Nonempty (Routes F m) := by
  obtain ⟨I, R, _, _, _, K, hK⟩ := address_sizes m hm hd
  let X := Labels V I (Aux k W I R)
  let x (h : ℕ) := Fintype.equivFin (X h)
  let e (h : ℕ) : X h ↪ B (h + 1) := (x h).toEmbedding.trans (Fin.castLEEmb (hK h).2.1.le)
  let b (h : ℕ) : B h ↪ X h := (Fin.castLEEmb (hK h).1).trans (x h).symm.toEmbedding
  have hi (h : ℕ) (i : B h) : (e h (b h i)).val = i.val := by simp [e, b]
  have : Nonempty (VPlane k V) := flat_nonempty hV
  have : Nonempty (VPoint k V) := flat_nonempty (le_trans (by decide) hV)
  let M := Coloring.system F e hf
  let G := M.planes I R
  have gen : iSup G = ⊤ := M.motion_generate I _ hV
  obtain ⟨params⟩ := Rigid.parameters gen (M.rigid I R hV hW) hmod (Coloring.target F e)⁻¹
  refine ⟨⟨X, fun h => ⟨(hK h).1, (hK h).2.1⟩, e, b, hi, VPlane k V, G, params, K, ?_⟩⟩
  intro g hg h
  obtain ⟨P, hp⟩ := Set.mem_iUnion.mp (params.hop hg)
  obtain ⟨D, f, he⟩ := plane_partition I (Aux k W I R) P
  refine ⟨_, _, inferInstance, inferInstance, f h, (hK h).2.2 P, ?_⟩
  intro σ i
  let t := Function.update (fun j => (1 : Equiv.Perm (X j))) h σ
  have hh := he _ (hp t) h i
  change (f h (g.val h (t h) i)).1 = (f h i).1 at hh
  simpa [t] using hh

/-- Degree seven supplies a field of size at least 128 even in
characteristic two. Degree five suffices for four independent
parameters in the affine pair argument. -/
theorem routes_of_shared_price [Finite F]
    (hs : Prices.SharedPrice (AlgebraicClosure F))
    (m : ℕ) (hm : 0 < m) : Nonempty (Routes F m) := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let k := FiniteField.Extension F p 7
  have : CharP k p := charP_of_injective_algebraMap' F p
  let W := FiniteField.Extension k p 5
  let V := Fin (7 * m) → k
  let L := AlgebraicClosure F
  let : Algebra k L := (IsAlgClosed.lift : k →ₐ[F] L).toRingHom.toAlgebra
  let : Algebra W L := (IsAlgClosed.lift : W →ₐ[k] L).toRingHom.toAlgebra
  let : Fintype k := Fintype.ofFinite k
  let : Fintype W := Fintype.ofFinite W
  have hq : 100 ≤ Fintype.card k := by
    rw [Fintype.card_eq_nat_card, show Nat.card k = Nat.card F ^ 7 from
      FiniteField.natCard_extension F p 7]
    exact le_trans (show 100 ≤ 2 ^ 7 by decide) (Nat.pow_le_pow_left Finite.one_lt_card _)
  have hw : Module.finrank k W = 5 := FiniteField.finrank_extension k p 5
  have hv : Module.finrank k V = 7 * m := by simp [V]
  exact make_routes (V := V) (W := W) (Coloring.factors F) (models_of_shared_price hs hq)
    (by omega) (by omega) m hm (by rw [hv, hw]; omega)

end Unification.OmegaNetworks.Compression.Routing
end
