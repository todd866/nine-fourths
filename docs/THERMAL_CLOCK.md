# Temperature, state counting and a beat clock

A free quantum rotor gives the Gaussian gap record a thermodynamic interpretation. Its canonical partition function is the Jacobi theta function. The same Hamiltonian predicts a real-time beat in the equilibrium angular correlation. At the self-dual temperature \(T_*\) the first full revival of its magnitude occurs at \(\tau=\hbar/(k_BT_*)\). A genuine equilibrium system with three rotor inertias passes the same temperature-inversion and mean-energy tests, yet its first full revival occurs at \(512\tau\).

These results require a compact angle with a specified kinetic energy. A separate state-counting result starts with an unknown signed spectrum and recovers the integer ladder from reciprocity, absolute integer multiplicities and a unique ground state. An interacting pair of rotors shows what can go wrong when hidden modes are traced out.

## A thermal partition and a physical tick

Let a compact angle have period \(2\pi\), no applied flux, and moment of inertia \(I\). Single-valued wavefunctions give angular momentum \(n\hbar\) for \(n\in\mathbb Z\). Write \(\epsilon=\hbar^2/(2I)\), \(\beta=1/(k_BT)\), and \(t=\beta\epsilon/\pi\). The Hamiltonian and its partition function are

\[
 H|n\rangle=\epsilon n^2|n\rangle,\qquad
 Z(t)=\sum_{n\in\mathbb Z} e^{-\pi t n^2}.
\]

Independent states rotating in opposite directions each enter the trace. Viewed as closed paths in imaginary time \(\beta\hbar\), paths winding \(w\) times have classical action divided by \(\hbar\) equal to \(2\pi^2 Iw^2/(\beta\hbar^2)\). The fluctuation determinant supplies \(t^{-1/2}\). Equivalently, Gaussian Poisson summation gives \(Z(t)=t^{-1/2}Z(1/t)\). Thus the two descriptions of one equilibrium trace fix the reciprocal scale \(\beta_*=\pi/\epsilon\). The Mellin transform of \((Z-1)/2\) then gives completed Riemann zeta for \(\operatorname{Re}s>1\) as in the preceding oscillator proof. Here \(s\) indexes a transform over temperatures. A model with \(\log |n|\) as its Hamiltonian has a different physical meaning for \(s\). [Bietenholz et al., equations 5–7 and the winding path integral](https://arxiv.org/abs/hep-lat/9704015) · [Preceding gap-to-zeta proof](OSCILLATOR_WEIL.md)

The operator \(V=e^{i\theta}\) increases \(n\) by one. Prepare the Gibbs state, and compare \(V\) at times separated by \(u\). For the ideal Hamiltonian evolution,

\[
 C_\beta(u)=\langle V^\dagger(u)V(0)\rangle_\beta
 =\frac1{Z}\sum_{n\in\mathbb Z}e^{-\beta\epsilon n^2}
    e^{-i(2n+1)\epsilon u/\hbar}.
\]

These are real-time transition frequencies, derived by subtracting adjacent energies. At every finite positive temperature every term has positive weight. The normalized sum has unit magnitude exactly when all phases coincide. The \(n=0,1\) phase difference forces \(u\) to be a multiple of \(\tau=\pi\hbar/\epsilon\), and all other phases coincide there. At \(\tau\) the complex amplitude is \(-1\); at \(2\tau\) it is \(+1\). Removing \(I\) from the thermal and real-time scales gives \(k_BT_*\tau=\hbar\). This equality uses the independently defined temperature of reciprocal symmetry. The rotor period stays fixed when the preparation temperature changes; the beat contrast changes. At zero temperature only one transition is occupied and its magnitude cannot mark a beat.

This is an equilibrium two-time measurement. The ideal recurrence uses coherent Hamiltonian evolution during the observation. A continuing dephasing bath can preserve exactly the same Gibbs populations and attenuate the beat. For example, the additional generator \(-\gamma[Q,[Q,\rho]]\) with \(Q|n\rangle=n|n\rangle\) multiplies \(C_\beta(u)\) by \(e^{-\gamma u}\) for \(u\ge0\). A physical device that stores a tick must also specify how its memory changes. The energy scale \(\hbar/\tau\) here measures \(k_BT_*\); heat dissipated in writing a record requires a separate model.

## Equilibrium control at the same temperature

Give an alternative Hamiltonian three sets of rotor sectors. Their energy multipliers are \(1/256,1,256\), with respectively \(1,10,16\) sectors. At the same \(\beta\), the **absolute** partition function is
\[
 Z_c^{\rm abs}(t)=Z(t/256)+10Z(t)+16Z(256t).
\]
It has 27 ground states. Dividing by 27 preserves its energy and heat capacity but removes \(k_B\log27\) from the entropy. In the canonical ensemble sector probabilities are proportional to the degeneracy *times the sector partition function*. Simply averaging three normalized Gibbs correlators with fixed trial probabilities would describe another experiment.

The normalized trace has the same reciprocal law and the same Mellin pole residues as the single rotor. Its Mellin multiplier is \([16^s+10+16^{1-s}]/27\), whose zeros have real parts \(1/4\) and \(3/4\). Differentiating the temperature-inversion identity at \(t=1\) gives \(\beta_* U=1/4\) for either Hamiltonian, with the ground energy set to zero. A different calorimetric measurement, \(C_V/k_B=\beta^2\operatorname{Var}(H)\), distinguishes them at that same temperature.

| Measurement at \(T_*\) | Single rotor | Three sets of rotors |
|---|---:|---:|
| \(\beta_* U\) | \(1/4\) | \(1/4\) |
| \(C_V/k_B\) | 0.72365849 | 0.41671176 |
| Angular correlation magnitude at \(\tau\) | 1 | 0.48852278 |
| First return to unit magnitude | \(\tau\) | \(512\tau\) |

The last row uses the shift \(V\) separately in each sector and measures the magnitude of the thermal complex correlation after summing over sectors. The slow sector alone requires a multiple of \(256\tau\). At the first such time its phases are \(-1\) while the other sectors give \(+1\). At the next all three agree. Equilibrium and reciprocity are therefore compatible with inequivalent beat records and with off-line zeros of the transformed response. [Thermal and real-time interval checks](../check/verify_thermal_rotor.py) · [Formal rephasing result](../lean/mathlib/Unification/ThermalRotorTick.lean)

## Absolute thermal counts can replace an assumed gap

Consider a system with a resolved dimensionless signed charge \(q\), excitation energy \(\epsilon q^2\), and a **full counting trace** over the states at each \(q\). Suppose charge reversal is symmetric, each occupied signed charge has a positive integer multiplicity, and exactly one state has \(q=0\). Suppose the Gaussian trace is finite at every positive temperature and obeys exact reciprocity in calibrated units. No gap size or list of allowed charges is supplied. Then the signed counting measure is exactly \(\sum_{n\in\mathbb Z}\delta_n\).

1. Let \(\mu\) be the even counting measure. Reciprocity and the ground limit imply \(Z(t)\sim t^{-1/2}\) at small \(t\). Since \(\mu([-R,R])\le e^\pi Z(R^{-2})\), the measure is tempered. In the \(e^{-2\pi ixy}\) Fourier convention, reciprocity says \(\mu\) and its Fourier transform agree on every centered Gaussian. Gaussian width derivatives give the even Hermite span, dense in the even Schwartz functions. Hence \(\widehat\mu=\mu\).
2. The atom function \(c(x)=\mu(\{x\})\) is positive definite. One proof convolves \(\mu\) with smooth, compactly supported autocorrelations of height one that shrink to zero. Their Fourier transforms are nonnegative, so the resulting finite Gram matrices are positive semidefinite. Taking the limit at each entry gives the Gram matrices of \(c\). In particular \(|c(x)|\le c(0)=1\), and integer counts imply \(c(x)\in\{0,1\}\).
3. In a Gram realization with unit vectors indexed by translations, an inner product of one gives zero squared distance between the vector for \(x\) and the vector for 0. Consequently \(c(x)=1\) implies \(c(y+x)=c(y)\) for all \(y\). The occupied charges form an additive subgroup. Unit masses and a finite heat trace imply local finiteness. The subgroup is nontrivial by reciprocity, hence it is \(a\mathbb Z\) for some \(a>0\).
4. Poisson summation for \(a\mathbb Z\) gives high-temperature coefficient \(1/a\) in \(\lim_{t\downarrow0}\sqrt{t}\, Z(t)\). The reciprocal law and single ground state give coefficient one, fixing \(a=1\).

This argument applies established facts about Fourier eigenmeasures and positive-definite measures. Lean checks the implications from the positive Gram matrices of the signed counts and the reciprocal partition to the unit lattice. The passage from the continuum Fourier transform to those Gram matrices is the analytical argument in steps 1–2. The rotor realizes the reciprocity premise with an explicit kinetic action. A generic equilibrium system does not acquire that premise from detailed balance. [Gaussian tests for Fourier self-duality](https://doi.org/10.1007/s00220-025-05313-6) · [Strungaru, Lemma 3.3, on positive-definite atom functions](https://doi.org/10.4153/S0008439523000164) · [Formal algebraic rigidity](../lean/mathlib/Unification/ThermalTraceRigidity.lean)

**Why a calorimeter alone is insufficient.** The function \(Z(4t)+[Z(t/4)-Z(t)]/2\) is also exactly reciprocal and is a genuine scalar partition function. It has a unique ground, two states at the square of each positive even integer and one at the square of each positive odd half-integer (in the same scaled energy units). Symmetric splitting of the latter levels would give half a state per direction. Its first charge magnitude is \(1/2\). This control breaks the inference from ordinary energy degeneracies to a unit charge ladder; independent signed counts are essential to that inference under these hypotheses. Its extra Mellin zeros are on the critical line. The 27-sector control tests the different claim about off-line zeros. [Exact finite Fourier calculation](../check/verify_signed_thermal_trace.py)

## When two rotating phases share one record

For two identical rotors with coupling \(J[1-\cos(\theta_1-\theta_2)]\), write \(\Phi=(\theta_1+\theta_2)/2\) and \(\delta=\theta_1-\theta_2\). In a state with total angular momentum \(m\hbar\), the collective kinetic energy is \(\hbar^2m^2/(4I)\). Winding one original angle once shifts \(\Phi\) by \(\pi\) and \(\delta\) by \(2\pi\). The relative wavefunction must be periodic for even \(m\), antiperiodic for odd \(m\). The two boundary conditions give different thermal traces \(Z_P\) and \(Z_A\) of \(-(\hbar^2/I)\partial_\delta^2+J(1-\cos\delta)\). Hence
\[
 e^{\beta\hbar^2/(4I)}\,\frac{\Pr(m=1)}{\Pr(m=0)}
 =\frac{Z_A}{Z_P}=e^{-\beta\Delta F},\qquad
 \Delta F=-k_BT\log(Z_A/Z_P).
\]
In the winding representation \(Z_P-Z_A\) is twice the sum of the positive odd-winding contributions. Each remains positive for finite \(\beta>0,\ J\ge0\), since \(0\le V\le2J\) and the path weight is at least \(e^{-2\beta J}\) times its free value. Thus the relative sector leaves a nonzero free-energy penalty on the odd collective record at every finite coupling. For example, at \(\beta\hbar^2/I=12\) the ratio is 0.099573 with no coupling, 0.690852 at \(J=\hbar^2/I\), and 0.99999755 at \(J=12\hbar^2/I\). The last penalty is about \(2.45\times10^{-6}k_BT\). Increasing the coupling raises the angular potential barrier while reducing this free-energy splitting in the computed cases. Inferring a real-time phase-slip rate or memory lifetime would require a dynamical measurement. [Two-rotor sector bounds](../check/verify_locked_rotors.py)

**A collective tick survives the hidden interaction.** Take \(N\ge1\) identical rotors with the same inertia \(I\) and any regular potential depending only on angle differences. The globally defined shift \(W=\exp(i\sum_j\theta_j)\) raises every angular momentum by \(\hbar\). It commutes with the potential. On a sector of total momentum \(m\hbar\), direct conjugation gives \(W^\dagger H W-H=\epsilon(2m+N)\). The Hamiltonian preserves each such sector by rotation symmetry. Hence the thermal correlator of \(W\) sums the phases \(\exp[-i(2m+N)\epsilon u/\hbar]\), each weighted by its actual thermal sector probability. At \(\tau=\pi\hbar/\epsilon\) all phases agree, whatever the sector weights. If all integer total momenta are occupied, this is the first full magnitude revival. It holds even at zero coupling, so the time of the peak alone cannot identify internal phase locking.

For two rotors the same probe makes the hidden free energy visible *between* ticks. At half the interval its signed correlation is \(C(\tau/2)=P_{\rm odd}-P_{\rm even}\). The ratio \(P_{\rm odd}/P_{\rm even}=r(J)\,r(0)\), with \(r(J)=Z_A/Z_P\), follows by summing the collective kinetic weights separately over odd and even \(m\). Thus \(r(J)=[1+C(\tau/2)]/[r(0)(1-C(\tau/2))]\). At the temperature above the half-tick signal moves from \(-0.98037\) when \(J=0\) to \(-0.81889\) when \(J=12\hbar^2/I\). The full-tick signal equals one in both cases. In principle a single phase observable can give both the beat interval and the free-energy difference that changes its shape.

The same spectrum gives a thermometer. The positive line \(\omega_m=(\hbar/I)(m+1)\) and its negative partner come from \(m\) and \(-m-2\), which have the same relative-sector trace. Their measured weight ratio is \(P(-m-2)/P(m)=e^{-\beta\hbar\omega_m}\), independent of \(J\). Opposite-frequency intensities therefore determine \(\beta\), which fixes \(r(0)\) for the half-tick measurement. The collective boost and the periodic dependence of internal energies on total angular momentum have precedents in ring physics. [Bloch, *Superfluidity in a Ring*](https://doi.org/10.1103/PhysRevA.7.2187)

There is also an arithmetic consequence of the measured weights. At a *fixed* preparation temperature strip off the known collective kinetic Boltzmann factor and normalize the even weight to one. The positive integer labels then generate \([r+(1-r)2^{-s}]\zeta(s)\). At \(J=\hbar^2/(2I)\) in the same calculation, \(r=0.35630857\ldots\). The extra factor puts a row of zeros at \(\operatorname{Re}s=\log_2[(1-r)/r]\approx0.85324\). The collective tick remains exact. This is a postprocessed Dirichlet series from one thermal preparation. The parity factor generally breaks the completed reflection law; the reciprocal three-rate control above tests that stronger condition.

Finite thermal suppression and exact exclusion have distinct consequences for the spine. If two accessible sets of states have free energies \(F_{\rm sub}\) and \(F_{\rm rest}\), the equilibrium probability of the subgap set is at most \(\eta\) exactly when \(F_{\rm sub}-F_{\rm rest}\ge k_BT\log[(1-\eta)/\eta]\). Exact absence at positive temperature needs an empty sector, a vanishing coupling to the detector, or a singular limit. The interacting example gives an operational meaning to approximate locking through the measured free-energy penalty. A high-dimensional bulk would still need a mechanism selecting a compact collective coordinate and protecting its readout when other modes exchange energy. A physics derivation of positivity of the complete Weil form remains open.

**Replay.** From the authoring checkout run the three scripts below. The thermal rotor check uses Python 3 with mpmath. The signed-trace and two-rotor checks use the standard library.

~~~sh
python3 -B checks/verify_thermal_rotor.py
python3 -B checks/verify_signed_thermal_trace.py
python3 -B checks/verify_locked_rotors.py
~~~
