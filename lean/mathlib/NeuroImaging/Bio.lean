import NeuroImaging.Bio.Membrane
import NeuroImaging.Bio.Cable
import NeuroImaging.Bio.Diffusion
import NeuroImaging.Bio.Haemodynamics
import NeuroImaging.Bio.Susceptibility
import NeuroImaging.Bio.NeurovascularCoupling
import NeuroImaging.Bio.Astrocyte
import NeuroImaging.Bio.Audit

/-!
# NeuroImaging.Bio: Biological Physics for Neuroimaging

Root module for the biological physics subtree (`NeuroImaging.Bio.*`):
excitable membranes, passive branching cables (Rall's 3/2 law), molecular and restricted
diffusion, cerebral haemodynamics, haemoglobin magnetic susceptibility and static dephasing,
neurovascular coupling (Balloon–Windkessel, Obata BOLD, double-gamma HRF), and gap-junction
astrocytic syncytia (weighted graph Laplacian and Li–Rinzel `IP₃/Ca²⁺`).
-/
