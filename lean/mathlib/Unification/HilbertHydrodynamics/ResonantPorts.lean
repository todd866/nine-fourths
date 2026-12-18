import Unification.HilbertHydrodynamics.ScatteringLimit

/-!
# The two halves of a lossless channel

Both streams belong to the initial state. Each step removes the head
of the incoming stream and prepends one output to the outgoing stream.
Reversing a step consumes that very output.
-/

noncomputable section
namespace HilbertSpine.Scattering
open Filter Topology

@[ext] structure Ports where
  cavity : ℂ
  incoming : ℕ → ℂ
  outgoing : ℕ → ℂ

def push (q : ℂ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => q
  | n+1 => f n

def swap (P : Ports) : Ports := ⟨P.cavity, P.outgoing, P.incoming⟩

def advance (z : ℂ) (P : Ports) : Ports :=
  let pair := mix z (P.cavity, P.incoming 0)
  ⟨pair.1, fun n => P.incoming (n+1), push pair.2 P.outgoing⟩

theorem undo_step (z : ℂ) (P : Ports) :
    swap (advance (-z) (swap (advance z P))) = P := by
  have back := undo z (P.cavity, P.incoming 0)
  apply Ports.ext
  · exact congrArg Prod.fst back
  · funext n
    cases n with
    | zero => exact congrArg Prod.snd back
    | succ => rfl
  · rfl

def channel (z : ℂ) : Ports ≃ Ports where
  toFun := advance z
  invFun P := swap (advance (-z) (swap P))
  left_inv := undo_step z
  right_inv P := by
    have h := congrArg swap (undo_step (-z) (swap P))
    rw [neg_neg] at h
    exact h

def FiniteStream (f : ℕ → ℂ) := Summable (fun n => ‖f n‖ ^ 2)

def Admissible (P : Ports) := FiniteStream P.incoming ∧ FiniteStream P.outgoing

def mass (P : Ports) :=
  ‖P.cavity‖ ^ 2 + (∑' n, ‖P.incoming n‖ ^ 2) + ∑' n, ‖P.outgoing n‖ ^ 2

theorem conserved_ports (z : ℂ) {P : Ports} (h : Admissible P) :
    Admissible (advance z P) ∧ mass (advance z P) = mass P := by
  have hi : Summable (fun n => ‖P.incoming n‖ ^ 2) := h.1
  have ho : Summable (fun n => ‖(advance z P).outgoing n‖ ^ 2) :=
    (summable_nat_add_iff 1).mp h.2
  refine ⟨⟨(summable_nat_add_iff 1).mpr hi, ho⟩, ?_⟩
  unfold mass
  rw [hi.tsum_eq_zero_add, ho.tsum_eq_zero_add]
  simp only [advance, push]
  linarith [balance z (P.cavity, P.incoming 0)]

theorem incoming_at {z : ℕ → ℂ} {P : ℕ → Ports}
    (step : ∀ n, P (n+1) = advance (z n) (P n)) (n i : ℕ) :
    (P n).incoming i = (P 0).incoming (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [step]
    change (P n).incoming (i+1) = _
    rw [ih, show i + 1 + n = i + (n+1) by omega]

theorem stream_trace {z : ℕ → ℂ} {P : ℕ → Ports}
    (step : ∀ n, P (n+1) = advance (z n) (P n)) :
    Trace z (fun n => (P n).cavity) (P 0).incoming (fun n => (P (n+1)).outgoing 0) := by
  intro n
  have h := incoming_at step n 0
  rw [zero_add] at h
  dsimp only
  rw [step, ← h]
  rfl

theorem stream_escape {z : ℕ → ℂ} {P : ℕ → Ports}
    (step : ∀ n, P (n+1) = advance (z n) (P n))
    (hi : FiniteStream (P 0).incoming)
    (drive : ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, ∃ n ≥ N, b < ‖z n‖) :
    Tendsto (fun n => ‖(P n).cavity‖ ^ 2) atTop (𝓝 0) ∧
    HasSum (fun n => ‖(P (n+1)).outgoing 0‖ ^ 2)
      (‖(P 0).cavity‖ ^ 2 + ∑' n, ‖(P 0).incoming n‖ ^ 2) :=
  escape (stream_trace step) hi drive

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.undo_step
#print axioms HilbertSpine.Scattering.conserved_ports
#print axioms HilbertSpine.Scattering.incoming_at
#print axioms HilbertSpine.Scattering.stream_trace
#print axioms HilbertSpine.Scattering.stream_escape
