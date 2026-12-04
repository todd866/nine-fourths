import Unification.Physlib.Lorentz
import Unification.Physlib.QuantumInfo
import Unification.Physlib.CanonicalEnsemble
import Unification.Physlib.ChoiKraus
import Unification.Physlib.NewtonianGravity
import Unification.Physlib.QuantumMechanics
import Unification.Physlib.Relativity
import Unification.Physlib.RelativeEntropy
import Physlib.ClassicalMechanics.OrbitalMechanics.VisViva
import Physlib.QuantumMechanics.Operators.Uncertainty
import Physlib.Relativity.LorentzGroup.Boosts.Basic
import Physlib.Relativity.Special.ProperTime
import Physlib.Thermodynamics.Temperature.Basic
import QuantumInfo.Entropy.VonNeumann

/-!
Bridges from the local ports to Physlib, using coordinate changes for
representations that differ.
-/

namespace Unification.Physlib

open Matrix

set_option backward.isDefEq.respectTransparency false in
theorem minkowskiMatrix_eq_upstream {d : ℕ} :
    minkowskiMatrix (d := d) = _root_.minkowskiMatrix := rfl

set_option backward.isDefEq.respectTransparency false in
theorem dual_eq_upstream {d : ℕ} (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    minkowskiMatrix.dual Λ = _root_.minkowskiMatrix.dual Λ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem LorentzGroup_eq_upstream (d : ℕ) :
    LorentzGroup d = _root_.LorentzGroup d := rfl

set_option backward.isDefEq.respectTransparency false in
theorem γ_eq_upstream (β : ℝ) : LorentzGroup.γ β = _root_.LorentzGroup.γ β := rfl

set_option backward.isDefEq.respectTransparency false in
theorem boostMatrix_eq_upstream {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    LorentzGroup.boostMatrix i β = (_root_.LorentzGroup.boost i β hβ).val := rfl

theorem boostMatrix_mem_upstream {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    LorentzGroup.boostMatrix i β ∈ _root_.LorentzGroup d := by
  rw [boostMatrix_eq_upstream i hβ]
  exact (_root_.LorentzGroup.boost i β hβ).property

theorem minkowskiProduct_eq_upstream {d : ℕ} (p q : _root_.Lorentz.Vector d) :
    minkowskiProduct (fun i => p i) (fun i => q i) =
      _root_.Lorentz.Vector.minkowskiProduct p q := by
  rw [minkowskiProduct_toCoord, _root_.Lorentz.Vector.minkowskiProduct_toCoord]

theorem Causality.properTime_eq_upstream {d : ℕ} (q p : _root_.SpaceTime d) :
    Causality.properTime (fun i => q i) (fun i => p i) = _root_.SpaceTime.properTime q p := by
  unfold Causality.properTime _root_.SpaceTime.properTime
  apply congrArg Real.sqrt
  have hsub : (fun i => (p - q) i) = (fun i => p i) - (fun i => q i) := by
    funext i
    rw [_root_.Lorentz.Vector.apply_sub, Pi.sub_apply]
  simpa only [hsub] using
    minkowskiProduct_eq_upstream (p - q) (p - q)

set_option backward.isDefEq.respectTransparency false in
theorem HermitianMat_eq_upstream (n : Type*) :
    HermitianMat n ℂ = _root_.HermitianMat n ℂ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem trace_eq_upstream {n : Type*} [Fintype n] (A : HermitianMat n ℂ) :
    HermitianMat.trace A =
      _root_.HermitianMat.trace (cast (HermitianMat_eq_upstream n) A) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem Prob_eq_upstream : Prob = _root_.Prob := rfl

set_option backward.isDefEq.respectTransparency false in
theorem ProbDistribution_eq_upstream {α : Type*} [Fintype α] :
    ProbDistribution α = _root_.ProbDistribution α := rfl

set_option backward.isDefEq.respectTransparency false in
theorem H₁_eq_upstream (p : Prob) : H₁ p = _root_.H₁ (cast Prob_eq_upstream p) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem Hₛ_eq_upstream {α : Type*} [Fintype α] (p : ProbDistribution α) :
    Hₛ p = _root_.Hₛ (cast ProbDistribution_eq_upstream p) := rfl

/-- Our trace-one condition is upstream's: the trace functions agree on the cast. -/
theorem MState.upstream_tr {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    _root_.HermitianMat.trace (cast (HermitianMat_eq_upstream d) ρ.M) = 1 := by
  rw [← trace_eq_upstream]
  exact ρ.tr

theorem MState.upstream_nonneg {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    0 ≤ cast (HermitianMat_eq_upstream d) ρ.M := ρ.nonneg

/-- A ported mixed state is an upstream mixed state, with the same Hermitian matrix. -/
noncomputable def MState.toUpstream {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) : _root_.MState d where
  M := cast (HermitianMat_eq_upstream d) ρ.M
  nonneg := ρ.upstream_nonneg
  tr := ρ.upstream_tr

set_option backward.isDefEq.respectTransparency false in
theorem MState.toUpstream_mat {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (ρ.toUpstream).m = ρ.m := by
  have h : cast (HermitianMat_eq_upstream d) ρ.M = ρ.M := eq_of_heq (cast_heq _ _)
  simp only [toUpstream, m, _root_.MState.m, HermitianMat.mat, _root_.HermitianMat.mat, h]

theorem MState.exp_val_complex_eq_upstream {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (T : Matrix d d ℂ) :
    ρ.exp_val_ℂ T = ρ.toUpstream.exp_val_ℂ T := by
  rw [exp_val_ℂ, _root_.MState.exp_val_ℂ, toUpstream_mat]

set_option backward.isDefEq.respectTransparency false in
theorem MState.spectrum_eq_upstream {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    cast ProbDistribution_eq_upstream ρ.spectrum = ρ.toUpstream.spectrum := rfl

theorem Sᵥₙ_eq_upstream {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    Sᵥₙ ρ = _root_.Sᵥₙ ρ.toUpstream := by
  rw [Sᵥₙ, Hₛ_eq_upstream, MState.spectrum_eq_upstream, _root_.Sᵥₙ]

set_option backward.isDefEq.respectTransparency false in
theorem MState.traceLeft_eq_upstream {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (ρ : MState (A × B)) :
    ρ.traceLeft.toUpstream = ρ.toUpstream.traceLeft := rfl

set_option backward.isDefEq.respectTransparency false in
theorem MState.traceRight_eq_upstream {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (ρ : MState (A × B)) :
    ρ.traceRight.toUpstream = ρ.toUpstream.traceRight := rfl

theorem qConditionalEnt_eq_upstream {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (ρ : MState (A × B)) :
    qConditionalEnt ρ = _root_.qConditionalEnt ρ.toUpstream := by
  simp only [qConditionalEnt, _root_.qConditionalEnt, Sᵥₙ_eq_upstream,
    MState.traceLeft_eq_upstream]

theorem qMutualInfo_eq_upstream {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (ρ : MState (A × B)) :
    qMutualInfo ρ = _root_.qMutualInfo ρ.toUpstream := by
  simp only [qMutualInfo, _root_.qMutualInfo, Sᵥₙ_eq_upstream,
    MState.traceLeft_eq_upstream, MState.traceRight_eq_upstream]

namespace MatrixMap

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq A] in
theorem tracePreserving_iff_upstream (M : MatrixMap A B ℂ) :
    IsTracePreserving M ↔ _root_.MatrixMap.IsTracePreserving M := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
theorem completelyPositive_iff_upstream (M : MatrixMap A B ℂ) :
    IsCompletelyPositive M ↔ _root_.MatrixMap.IsCompletelyPositive M := Iff.rfl

end MatrixMap

noncomputable def CPTPMap.toUpstream {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Λ : CPTPMap A B) : _root_.CPTPMap A B ℂ where
  toLinearMap := Λ.map
  TP := (MatrixMap.tracePreserving_iff_upstream Λ.map).mp Λ.TP
  cp := (MatrixMap.completelyPositive_iff_upstream Λ.map).mp Λ.cp

theorem CPTPMap.toUpstream_map {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Λ : CPTPMap A B) : Λ.toUpstream.map = Λ.map := rfl

set_option backward.isDefEq.respectTransparency false in
theorem CPTPMap.apply_eq_upstream {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Λ : CPTPMap A B) (ρ : MState A) :
    (Λ.apply ρ).toUpstream = Λ.toUpstream ρ.toUpstream := rfl

set_option backward.isDefEq.respectTransparency false in
theorem CPTPMap.ofUnitary_eq_upstream {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) :
    (ofUnitary U).toUpstream = _root_.CPTPMap.ofUnitary U := by
  apply _root_.CPTPMap.ext
  rfl

theorem CPTPMap.isUnitary_upstream {A : Type*} [Fintype A] [DecidableEq A]
    (Λ : CPTPMap A A) (h : Λ.IsUnitary) : Λ.toUpstream.IsUnitary := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, ofUnitary_eq_upstream U⟩

/-- The Choi matrix uses input-output indices locally and output-input indices upstream. -/
theorem choiMatrix_eq_upstream {A B : Type*} [DecidableEq A] (M : MatrixMap A B ℂ) :
    choiMatrix M =
      (_root_.MatrixMap.choi_matrix M).submatrix Prod.swap Prod.swap := rfl

namespace QuantumOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isSymmetric_iff_upstream (T : H →ₗ.[ℂ] H) :
    IsSymmetric T ↔ LinearPMap.IsSymmetric T := Iff.rfl

theorem isEigenvector_iff_upstream (T : H →ₗ.[ℂ] H) (ψ : T.domain) (μ : ℂ) :
    IsEigenvector T ψ μ ↔ LinearPMap.IsEigenvector T ψ μ := Iff.rfl

theorem expectedValue_eq_upstream (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    expectedValue T ψ = LinearPMap.expectedValue T ψ := rfl

theorem centered_eq_upstream (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    centered T ψ = LinearPMap.centered T ψ := rfl

theorem variance_eq_upstream (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    variance T ψ = LinearPMap.variance T ψ := rfl

theorem covariance_eq_upstream (A B : H →ₗ.[ℂ] H) (ψ : A.domain)
    (hψB : (ψ : H) ∈ B.domain) :
    covariance A B ψ hψB = LinearPMap.covariance A B ψ hψB := rfl

theorem centeredCommutatorExpectation_eq_upstream (A B : H →ₗ.[ℂ] H) (ψ : A.domain)
    (hψB : (ψ : H) ∈ B.domain) :
    centeredCommutatorExpectation A B ψ hψB =
      LinearPMap.centeredCommutatorExpectation A B ψ hψB := rfl

theorem rawCommutatorExpectation_eq_upstream (A B : H →ₗ.[ℂ] H) (ψ : A.domain)
    (hψB : (ψ : H) ∈ B.domain) (hBA : A ψ ∈ B.domain) (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) :
    rawCommutatorExpectation A B ψ hψB hBA hAB =
      LinearPMap.rawCommutatorExpectation A B ψ hψB hBA hAB := rfl

end QuantumOperators

def BoltzmannConstant.toUpstream (kB : BoltzmannConstant) : _root_.BoltzmannConstant :=
  ⟨kB.val, kB.pos⟩

namespace Temperature

def toUpstream (T : Temperature) : _root_.Temperature := ⟨T.val⟩

theorem toReal_eq_upstream (T : Temperature) : T.toReal = T.toUpstream.toReal := rfl

theorem β_eq_upstream (kB : BoltzmannConstant) (T : Temperature) :
    β kB T = _root_.Temperature.β kB.toUpstream T.toUpstream := rfl

theorem ofβ_eq_upstream (kB : BoltzmannConstant) (b : NNReal) :
    (ofβ kB b).toUpstream = _root_.Temperature.ofβ kB.toUpstream b := rfl

end Temperature

namespace VisViva

/-- The two vis-viva structures carry the same real-valued parameters. -/
def toUpstream (sys : VisViva) : ClassicalMechanics.VisViva := ⟨sys.G, sys.M, sys.m⟩

def ConfigurationSpace.toUpstream (cfg : ConfigurationSpace) :
    ClassicalMechanics.VisViva.ConfigurationSpace := ⟨cfg.r⟩

theorem speedCircular_eq_upstream (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.speedCircular cfg = sys.toUpstream.speedCircular cfg.toUpstream := rfl

theorem periodTwoBody_eq_upstream (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.periodTwoBody cfg = sys.toUpstream.periodTwoBody cfg.toUpstream := rfl

theorem reflexRadius_eq_upstream (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.reflexRadius cfg = sys.toUpstream.reflexRadius cfg.toUpstream := rfl

theorem reflexSpeed_eq_upstream (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.reflexSpeed cfg = sys.toUpstream.reflexSpeed cfg.toUpstream := rfl

theorem specificOrbitalEnergy_eq_upstream (sys : VisViva) (cfg : ConfigurationSpace) (v : ℝ) :
    sys.specificOrbitalEnergy cfg v =
      sys.toUpstream.specificOrbitalEnergy cfg.toUpstream v := rfl

theorem speedEscape_eq_upstream (sys : VisViva) (cfg : ConfigurationSpace) :
    sys.speedEscape cfg = sys.toUpstream.speedEscape cfg.toUpstream := rfl

end VisViva

end Unification.Physlib
