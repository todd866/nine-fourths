import Unification.HilbertHydrodynamics.ShearExistence

/-!
# Two-way coupling of a finite Galerkin fluid and an oscillator

A scalar readout drives the oscillator. Its velocity forces the fluid
along a fixed real solenoidal field. Local existence requires no relation
between the readout and the forcing field. An energy cancellation would
additionally require an appropriate pairing between them.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification.Triads Filter Set
open scoped Topology

def Coupled (T : Truncation) (ν g ω γ : ℝ) (e : ModeField T)
    (F : ModeField T →ₗ[ℝ] ℝ) (u : ℝ → ModeField T) (q p : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), IsIncomp T (u t) ∧ IsReal T (u t) ∧
    HasDerivAt u ((-navierQuad T (u t) (u t) + viscousTerm T ν (u t)) - (g * p t) • e) t ∧
    HasDerivAt q (p t) t ∧
    HasDerivAt p (g * F (u t) - ω^2 * q t - γ * p t) t

theorem coupled_exists (T : Truncation) (ν g ω γ : ℝ) (e : ModeField T)
    (F : ModeField T →ₗ[ℝ] ℝ) (he : IsIncomp T e) (her : IsReal T e)
    (x : ModeField T) (hi : IsIncomp T x) (hr : IsReal T x) (q0 p0 : ℝ) :
    ∃ u q p, u 0 = x ∧ q 0 = q0 ∧ p 0 = p0 ∧ Coupled T ν g ω γ e F u q p := by
  let E := ↥(SolenoidalRealSpace T)
  let W := E × ℝ × ℝ
  let X := LinearMap.fst ℝ E (ℝ × ℝ)
  let Q := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ E (ℝ × ℝ))
  let P := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ E (ℝ × ℝ))
  let U := (SolenoidalRealSpace T).subtype.comp X
  let B : W →ₗ[ℝ] W →ₗ[ℝ] W :=
    ((navierSolenoidalBilin T).compl₁₂ X X).compr₂ (LinearMap.inl ℝ E (ℝ × ℝ))
  let force : E := ⟨e, he, her⟩
  let fluid := (viscLin T ν).comp X - (g • P).smulRight force
  let accel := g • (F.comp U) - ω^2 • Q - γ • P
  let L : W →ₗ[ℝ] W := fluid.prod (P.prod accel)
  let init : W := (⟨x, hi, hr⟩, q0, p0)
  obtain ⟨w, hw, hd⟩ := local_bilinear B L init
  refine ⟨fun t => U (w t), fun t => Q (w t), fun t => P (w t),
    congrArg U hw, congrArg Q hw, congrArg P hw, ?_⟩
  filter_upwards [hd] with t ht
  refine ⟨(w t).1.2.1, (w t).1.2.2, ?_, ?_, ?_⟩
  · rw [add_sub_assoc]
    exact U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht
  · have hq : HasDerivAt (fun s => Q (w s)) (-(0 : ℝ) + P (w t)) t :=
      Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht
    simpa only [neg_zero, zero_add] using hq
  · have hp : HasDerivAt (fun s => P (w s)) (-(0 : ℝ) + accel (w t)) t :=
      P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht
    rw [neg_zero, zero_add] at hp
    exact hp

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.coupled_exists
