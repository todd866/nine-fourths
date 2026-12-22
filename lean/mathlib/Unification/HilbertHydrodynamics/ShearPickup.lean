import Unification.HilbertHydrodynamics.ShearWork

/-!
# A calibrated cosine sensor

The force has amplitude one in the first component at the retained
wave (0,1,2) and its conjugate. Its power pairing on real fields is
twice the real part of that coefficient. This is a distributed Fourier
measurement, not a point sample or the position of a tracer.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PrimeOrbitStates OrbitSector
open scoped ComplexConjugate

def pickup (T : Truncation) := field T 0 (packet 0)

theorem pickup_positive (k : Wave) :
    positive (packet 0) k = if k = ray 2 then 1 else 0 := by
  by_cases hk : k ∈ Set.range ray
  · obtain ⟨n,rfl⟩ := hk
    simp [positive_at, packet_at, inj.eq_iff]
  · have hn : k ≠ ray 2 := fun e => hk ⟨2, e.symm⟩
    rw [positive_off _ hk, ite_eq_right hn]

theorem pickup_coeff (T : Truncation) (k : T.K) :
    pickup T k = ![(if k.val = ray 2 then 1 else 0) +
      (if k.val = -ray 2 then 1 else 0), 0, 0] := by
  simp [pickup, field, velocity, shear, signal, pickup_positive, neg_eq_iff_eq_neg,
    apply_ite (conj : ℂ → ℂ)]

theorem pickup_work (T : Truncation) (hl : ray 2 ∈ T.K) {u : ModeField T}
    (hr : IsReal T u) :
    work T (pickup T) u = 2 * (u ⟨ray 2, hl⟩ 0).re := by
  let i : T.K := ⟨ray 2, hl⟩
  have pair (k : T.K) :
      (cDot (vecConj (u k)) (pickup T k)).re =
      (if k = i then (u k 0).re else 0) +
      (if k = T.neg i then (u k 0).re else 0) := by
    rw [pickup_coeff]
    have a : k.val = ray 2 ↔ k = i := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have b : k.val = -ray 2 ↔ k = T.neg i := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [a, b]
    split_ifs <;> simp [cDot, vecConj, Fin.sum_univ_succ, mul_add]
  change ∑ k : T.K, (cDot (vecConj (u k)) (pickup T k)).re = _
  simp only [pair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hr i]
  change (u i 0).re + (conj (u i 0)).re = 2 * (u i 0).re
  rw [Complex.conj_re, two_mul]

theorem pickup_initial (T : Truncation) (hl : ray 2 ∈ T.K) (b a : ℝ) :
    work T (pickup T) (field T b (packet a)) = 2 := by
  rw [pickup_work T hl (real_field _ _ _)]
  simp [field, velocity, signal_at, packet_at]

theorem pickup_force (T : Truncation) (hc : carrier ∈ T.K) (hl : ray 2 ∈ T.K)
    (hh : ray 4 ∈ T.K) (ν b a : ℝ) :
    work T (pickup T) (rhs T ν (field T b (packet a))) = 2 * (-b * a - 5 * ν) := by
  have hr : IsReal T (rhs T ν (field T b (packet a))) := by
    let z : ↥(SolenoidalRealSpace T) :=
      ⟨field T b (packet a), solenoidal _ _ _, real_field _ _ _⟩
    exact (-navierSolenoidalBilin T z z + viscLin T ν z).2.2
  rw [pickup_work T hl hr, ← low_slope T hc hl hh]
  have h : field T b (packet a) ⟨ray 2, hl⟩ = ![1, 0, 0] := by
    have he : shear b (ray 2) = 0 := shear_off b (Or.inr (by decide))
    simp [field, velocity, signal_at, he, packet_at]
  unfold slope
  rw [h]
  simp [cDot, vecConj, Fin.sum_univ_succ]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.pickup_positive
#print axioms HilbertSpine.ShearSector.pickup_coeff
#print axioms HilbertSpine.ShearSector.pickup_work
#print axioms HilbertSpine.ShearSector.pickup_initial
#print axioms HilbertSpine.ShearSector.pickup_force
