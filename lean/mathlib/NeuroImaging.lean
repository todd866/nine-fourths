import NeuroImaging.Ontology
import NeuroImaging.Spin
import NeuroImaging.Bloch
import NeuroImaging.Echo
import NeuroImaging.KSpace
import NeuroImaging.Sequences
import NeuroImaging.Axioms
import NeuroImaging.Bio
import NeuroImaging.Radiology

/-!
# NeuroImaging

Machine-checked MR physics, biological physics, and neuroradiology methods for neuroimaging written
in the repository's whole–record ontology, reusing `Whole` and `Unification` definitions for
quantum states, CPTP dephasing channels, carry-forward vs. restoring threshold cuts, finite
registration, Landauer heat floors, and Fourier grids.

* **MR physics core:** `Ontology`, `Spin`, `Bloch`, `Echo`, `KSpace`, `Sequences`, `Axioms`.
* **Biological physics (`NeuroImaging.Bio`):** `Membrane`, `Cable`, `Diffusion`, `Haemodynamics`,
  `Susceptibility`, `NeurovascularCoupling`, `Astrocyte`, `Audit`.
* **Neuroradiology methods (`NeuroImaging.Radiology`):** `Contrasts`, `Gadolinium`, `Perfusion`,
  `DWI`, `SWI_QSM`, `MRS`, `fMRI`, `Safety`, `Artifacts`, `Audit`.
-/
