import NeuroImaging.Radiology.Contrasts
import NeuroImaging.Radiology.Gadolinium
import NeuroImaging.Radiology.Perfusion
import NeuroImaging.Radiology.DWI
import NeuroImaging.Radiology.SWI_QSM
import NeuroImaging.Radiology.MRS
import NeuroImaging.Radiology.fMRI
import NeuroImaging.Radiology.Safety
import NeuroImaging.Radiology.Artifacts
import NeuroImaging.Radiology.Audit

/-!
# NeuroImaging.Radiology: Neuroradiology Methods in the Whole–Record Ontology

Root module for the neuroradiology methods subtree (`NeuroImaging.Radiology.*`), built directly on
top of the MR physics core (`NeuroImaging.*`) and biological physics (`NeuroImaging.Bio.*`):
* `Contrasts`: clinical brain sequences (`T₁w`, `T₂w`, `PD`, `FLAIR`, `STIR`, `DIR`), 3 T brain
  tissue table, and optimal two-tissue `T₂` contrast `TE`.
* `Gadolinium`: relaxivity, spoiled GRE enhancement and turnover, Tofts BBB permeability model.
* `Perfusion`: DSC indicator dilution, Central Volume Theorem, truncated SVD deconvolution, and
  Alsop et al. (2015) pCASL quantification.
* `DWI`: Stejskal–Tanner attenuation from the Gaussian propagator, ADC, DTI eigenvalues/MD/FA,
  kurtosis non-mono-exponentiality, and tractography.
* `SWI_QSM`: GRE phase, SWI negative-phase mask, QSM dipole kernel, magic-angle zero cone, and
  inversion non-uniqueness.
* `MRS`: chemical shift in ppm, `J`-coupling, LCModel identifiability, and CHESS water suppression.
* `fMRI`: BOLD `TE_opt = T₂*`, multi-echo `S₀`/`R₂*` separation, multiband `g`-factor, structured
  physiological variation, task GLM normal equations, Pearson correlation, participation ratio,
  split-half cvPCA unbiasedness, and phase-randomised surrogates.
* `Safety`: quasi-static `B₀² α² D` SAR scaling, IEC 60601-2-33 PNS `dB/dt` limits, and acoustic
  Lorentz forces.
* `Artifacts`: chemical shift displacement, EPI susceptibility distortion, Gibbs ringing ~9%
  overshoot, and motion k-space inconsistency.
* `Audit`: exact rational golden vectors and central foundation audit.
-/
