import Unification.HilbertHydrodynamics.ResonantPorts

/-!
# Reversible propagation with a reflector at every depth

Pack the cavity and two streams into pairs of amplitudes incident on
the same vertex. Mix locally and unpack along the opposite directions.
Each new amplitude also acquires its destination's free phase.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering

structure Medium where
  u : ℕ → ℂ
  v : ℕ → ℂ
  h : ℕ → ℂ
  unitU : ∀ j, ‖u j‖ = 1
  unitV : ∀ j, ‖v j‖ = 1

abbrev Pair := ℂ × ℂ

def pack : Ports ≃ (ℕ → Pair) where
  toFun P j := (push P.cavity P.outgoing j, P.incoming j)
  invFun f := ⟨(f 0).1, fun j => (f j).2, fun j => (f (j+1)).1⟩
  left_inv _ := rfl
  right_inv f := by funext j; cases j <;> rfl

def flipPorts : Ports ≃ Ports where
  toFun := swap
  invFun := swap
  left_inv _ := rfl
  right_inv _ := rfl

def gate (z : ℂ) : Pair ≃ Pair where
  toFun := mix z
  invFun := mix (-z)
  left_inv := undo z
  right_inv p := by simpa using undo (-z) p

def phaseGate (u : ℂ) (h : ‖u‖ = 1) : ℂ ≃ ℂ :=
  Equiv.mulLeft₀ u (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))

def vertex (D : Medium) (z : ℂ) : ℕ → Pair ≃ Pair
  | 0 => (gate z).trans ((Equiv.refl ℂ).prodCongr (phaseGate (D.u 0) (D.unitU 0)))
  | j+1 => (gate (D.h j)).trans
      (((phaseGate (D.u (j+1)) (D.unitU (j+1))).prodCongr
        (phaseGate (D.v j) (D.unitV j))).trans (Equiv.prodComm ℂ ℂ))

def tick (D : Medium) (z : ℂ) : Ports ≃ Ports :=
  pack.trans ((Equiv.piCongrRight (vertex D z)).trans (pack.symm.trans flipPorts))

theorem boundary (D : Medium) (z : ℂ) (P : Ports) :
    (tick D z P).cavity = (mix z (P.cavity, P.incoming 0)).1 ∧
    (tick D z P).outgoing 0 = D.u 0 * (mix z (P.cavity, P.incoming 0)).2 :=
  ⟨rfl, rfl⟩

theorem interior (D : Medium) (z : ℂ) (P : Ports) (j : ℕ) :
    (tick D z P).outgoing (j+1) =
      D.u (j+1) * (mix (D.h j) (P.outgoing j, P.incoming (j+1))).1 ∧
    (tick D z P).incoming j =
      D.v j * (mix (D.h j) (P.outgoing j, P.incoming (j+1))).2 :=
  ⟨rfl, rfl⟩

def incident (P : Ports) (j : ℕ) :=
  ‖push P.cavity P.outgoing j‖ ^ 2 + ‖P.incoming j‖ ^ 2

theorem incident_finite (P : Ports) : Summable (incident P) ↔ Admissible P := by
  have tail : Summable (fun j => ‖push P.cavity P.outgoing j‖ ^ 2) ↔
      FiniteStream P.outgoing := (summable_nat_add_iff 1).symm
  constructor
  · intro h
    exact ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) h,
      tail.mp (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_right (sq_nonneg _)) h)⟩
  · intro h
    exact (tail.mpr h.2).add h.1

theorem incident_sum {P : Ports} (hp : Admissible P) :
    ∑' j, incident P j = mass P := by
  have ho : Summable (fun j => ‖push P.cavity P.outgoing j‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hp.2
  have hi : Summable (fun j => ‖P.incoming j‖ ^ 2) := hp.1
  unfold incident mass
  rw [ho.tsum_add hi, ho.tsum_eq_zero_add]
  simp only [push]
  ring

theorem vertex_balance (D : Medium) (z : ℂ) (P : Ports) :
    incident (swap (tick D z P)) = incident P := by
  funext j
  cases j with
  | zero =>
    have b := boundary D z P
    simp only [incident, swap, push, b.1, b.2, norm_mul, D.unitU, one_mul]
    exact balance z (P.cavity, P.incoming 0)
  | succ j =>
    have h := interior D z P j
    simp only [incident, swap, push, h.1, h.2, norm_mul, D.unitV, D.unitU, one_mul]
    rw [add_comm]
    exact balance (D.h j) (P.outgoing j, P.incoming (j+1))

theorem tick_finite (D : Medium) (z : ℂ) (P : Ports) :
    Admissible (tick D z P) ↔ Admissible P := by
  rw [← incident_finite P, ← vertex_balance D z P, incident_finite]
  exact and_comm

theorem tick_mass (D : Medium) (z : ℂ) {P : Ports} (hp : Admissible P) :
    mass (tick D z P) = mass P := by
  have ht := (tick_finite D z P).mpr hp
  have hs : Admissible (swap (tick D z P)) := ⟨ht.2, ht.1⟩
  rw [← incident_sum hp, ← vertex_balance D z P, incident_sum hs]
  simp only [mass, swap]
  ring

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.boundary
#print axioms HilbertSpine.Chain.interior
#print axioms HilbertSpine.Chain.incident_finite
#print axioms HilbertSpine.Chain.incident_sum
#print axioms HilbertSpine.Chain.vertex_balance
#print axioms HilbertSpine.Chain.tick_finite
#print axioms HilbertSpine.Chain.tick_mass
