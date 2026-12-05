# What a planar oscillator contributes to the Riemann explicit formula

The [thermal rotor and collective beat](THERMAL_CLOCK.md) realize the reciprocal parameter as a physical temperature and distinguish an exact timing recurrence from thermodynamic changes in the registered sector weights.

A detector at the center of a planar harmonic trap sees equally weighted gaps above the ground state. Weighting each gap frequency by a Gaussian gives the Jacobi theta signal. Its Mellin transform reproduces the completed Riemann zeta function, including the gamma factor and pole terms, without using a table of primes or zeros. The filter and the choice of ground reference are part of the measurement. A finite disk breaks the exact reciprocal law. A positive mixture of three clock rates preserves that law and both residues while adding zeros on the lines \(\operatorname{Re}s=1/4,3/4\). These two controls distinguish the construction of the completion from a physical reason its zeros must be on the critical line.

## The route from an oscillator to the completion

Use dimensionless oscillator units. The unshifted planar Hamiltonian is \(H_0=(-\Delta+|x|^2)/2\). At the origin its heat kernel is
\(\pi K(t;0,0)=e^{-t}/(1-e^{-2t})\). The point detector therefore sees the absolute energies \(1,3,5,\ldots\) with identical weights. The other states in a degenerate energy shell are invisible to this record. Taking differences from the ground energy gives \(2j\) for \(j\ge1\). The shifted relaxation generator used below gives exactly the same gaps. A nonzero point preparation is generalized. At finite radius the expressions are ordinary Hilbert-space matrix elements.

**The measured object.** Let \(P_{\rm e}\) discard the ground state, let \(J=(H_0-1)/2\), and use the spatially averaged disk \(w_R\) defined below. Divide the detector return by its squared ground overlap. The squared-gap response at resolution \(t>0\) is
\[
 T_R(t)=\frac{\langle w_R,P_{\rm e}\exp(-\pi t J^2)w_R\rangle}
                    {|\langle\phi_0,w_R\rangle|^2},
 \qquad T_0(t)=\sum_{j=1}^{\infty}e^{-\pi t j^2}.
\]
One implementation of the spectral filter averages the phase-sensitive unitary gap return \(\exp(-ivJ)\) over a centered Gaussian in \(v\) of variance \(2\pi t\). Equivalently one can resolve transition lines and apply the stated filter. This fixes the square and its calibration operationally. The ideal point limit follows by the heat kernel or the radial weights below; for example, the uniform Laguerre bound \(|e^{-x/2}L_j(x)|\le1\) gives dominated convergence at fixed \(t>0\). This bound also follows from Cauchy–Schwarz applied to the overlap of the \(j\)th normalized Hermite function with its translate by \(\sqrt{2x}\). The limit requires increasing detector bandwidth.

Put \(\Theta(t)=1+2T_0(t)\). The \(1\) is the ground reference and the \(2\) counts the two signs in the even extension of the gap record. Poisson summation for the Gaussian gives
\(\Theta(t)=t^{-1/2}\Theta(1/t)\). For \(\operatorname{Re}s>1\), integrate the measured positive-gap signal with \(t^{s/2-1}\) to obtain
\[
 \Lambda(s)=\int_0^\infty T_0(t)t^{s/2-1}dt
       =\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]
Splitting the integral at one and applying reciprocity gives the continuation
\[
 \Lambda(s)=\frac1{s-1}-\frac1s
 +\int_1^\infty T_0(t)
       \big(t^{s/2-1}+t^{(1-s)/2-1}\big)\,dt .
\]
This identity exhibits reflection \(s\leftrightarrow1-s\) and the pole residues directly. The theta-to-zeta argument is classical. The contribution here is the detector specification and the controls on its resolution and rate calibration. Under ordinary unitary evolution its line frequencies are the oscillator gaps. The zeros of \(\Lambda\) are zeros of a transformed response. [Jacobi and Mellin derivation, MIT lecture 16](https://math.mit.edu/classes/18.785/2015fa/LectureNotes16.pdf) · [Origin visibility and ground-gap classification](../lean/mathlib/Unification/WeilScaleLadder.lean) · [Theta identities and finite-mass obstruction](../lean/mathlib/Unification/WeilGapTheta.lean)

**Finite detector test.** Write \(r=R^2\) and \(B_j=\big[r^{-1}\int_0^r e^{-x/2}L_j(x)\,dx\big]^2\). The eigenfunctions and Parseval give \(\sum B_j=1/r\), with \(B_0>0\). The weights in \(T_R\) are \(B_j/B_0\). Thus \(\Theta_R(t)=1+2T_R(t)\) stays bounded as \(t\downarrow0\), while exact reciprocity and \(\Theta_R(t)\ge1\) would imply \(\Theta_R(t)\ge t^{-1/2}\). This obstruction applies to every finite-norm detector with finite total weight and nonzero ground reference. At fixed resolution the size of the discrepancy is measurable:

| Disk radius \(R\) | \(\Theta_R(2)-\Theta_R(1/2)/\sqrt2\), rounded |
|---:|---:|
| \(1/2\) | 0.06779802 |
| \(1/4\) | 0.01808089 |
| \(1/8\) | 0.00459322 |
| Point limit | 0 exactly |

The interval calculation includes the unmeasured tail. These finite detectors use a rank-one preparation and receiver with profile \(w_R\). Multiplication of a wavefunction by a disk mask would be a different experiment. [Finite-aperture theta check](../check/verify_gap_theta.py)

**A control that keeps the symmetry.** Run the same ideal trap and vary only the squared-gap filter time across trials, with probabilities \(1/27,10/27,16/27\). The response
\[
 \Theta_c(t)=\big[\Theta(t/256)+10\Theta(t)+16\Theta(256t)\big]/27
\]
has a positive spectral measure. It has the same reciprocal law and the same limiting constant at infinity. Its positive-gap Mellin transform multiplies \(\Lambda(s)\) by
\[
 M(s)=\frac{16^s+10+16^{1-s}}{27},\qquad
 M(0)=M(1)=1,\quad M(1-s)=M(s).
\]
Writing \(z=16^s\), the zero equation is \((z+2)(z+8)=0\). Hence this positive rate mixture introduces two full rows of zeros at real parts \(1/4\) and \(3/4\), without changing either pole residue. This realizes the project's earlier 27-state algebra as a randomized readout of the same underlying oscillator. No zero-location hypothesis enters. The pure and mixed records give a test any proposed physical proof of positivity must pass. [Arithmetic and rate-mixture checks](../check/verify_parity_detector.py) · [Earlier independent Weil-sign control](TIME_RECORD_WEIGHTS.md)

**A test for one clock across all trials.** There is a scale-independent way to exclude *every* nontrivial positive mixture of rescaled copies of this ideal gap record. Let \(r>0\) multiply the gap frequencies, let \(\mu\) be its probability law, and suppose the lowest frequency in its support is \(r_*=\operatorname{ess\,inf} r>0\). The trial-averaged signal is \(\Theta_\mu(t)=\int\Theta(r^2t)\,d\mu(r)\). Its two ends measure different properties:
\[
 L=\lim_{t\downarrow0}\sqrt t\,\Theta_\mu(t)=\int r^{-1}d\mu(r),
 \qquad
 r_*^2=-\lim_{t\to\infty}\frac{\log[(\Theta_\mu(t)-1)/2]}{\pi t}.
\]
For the first limit use Jacobi reciprocity pointwise and the Gaussian sum bound \(\Theta(r^2t)\le1+1/(r\sqrt t)\). For the second, the sum over positive integers is bounded above by \(e^{-\pi t r_*^2}/(1-e^{-3\pi t r_*^2})\). Each interval \([r_*,r_*+\varepsilon]\) carries positive probability and supplies a matching lower exponential rate.

It follows that \(r_*L\le1\). Equality holds exactly for a single clock rate, since
\[
 1-r_*L=\int(1-r_*/r)\,d\mu(r).
\]
More quantitatively, the fraction with rates at least \(c r_*\) is at most \((1-r_*L)/(1-1/c)\) for \(c>1\). One calibrated trap gives product 1 at *any* fixed rate. The three-rate control gives \(L=1,\ r_*=1/16\), hence product \(1/16\), although it passes the full reciprocal identity. This turns a missing physical premise into a measurable condition within the stated mixture family. Other ways of changing a spectrum remain possible, and finite measurement windows require error estimates to infer the two limits. [Formal finite-mixture theorem](../lean/mathlib/Unification/WeilRatePurity.lean)

**Independent readout of the absolute energy labels.** A point source at the center is even under inversion. A first Cartesian derivative there is odd. From the mixed derivative of Mehler's kernel,
\[
 \pi K(t;0,0)=\sum_{j\ge0}e^{-(2j+1)t},\qquad
 \pi\partial_{x_1}\partial_{y_1}K(t;0,0)=\frac1{2\sinh^2t}
       =\sum_{k\ge1}2k\,e^{-2kt}.
\]
The derivative detects exactly the missing even energies. Weight its input and output by \(H_0^{-1/2}\), or integrate the raw derivative heat signal from \(t\) to infinity. Each visible even shell then has unit weight. The single generalized detector \(b=\sqrt\pi(\delta+H_0^{-1/2}\partial_1\delta)\) has zero cross response by parity and measures \(\langle b,e^{-tH_0}b\rangle=1/(e^t-1)\). This gives one unit of *measured weight* in each degenerate shell. The shell of energy \(n\) still contains \(n\) states, and the full microscopic trace of \(H_0^{-s}\) is \(\zeta(s-1)\) on \(\operatorname{Re}s>2\). Within the filters \(H_0^{-\alpha}\), flat even weights require \(1-2\alpha=0\). The point-only ground-gap construction above needs no derivative port. [Cartesian parity check](../check/verify_parity_detector.py) · [Formal detector algebra](../lean/mathlib/Unification/WeilParityDetector.lean)

## One detector, two measurements

Use oscillator units and put \(H_0=(-\Delta+|x|^2)/2\) on the plane. A disk of radius \(R\) and area \(A=\pi R^2\) has unit-mass profile \(w_R={\bf1}_{B_R}/A\) and unit-norm profile \(v_R=\sqrt A\,w_R\). These two normalizations refer to the same aperture. The first gives a spatial average for a local drive and receiver. The second gives the amplitude overlap between preparations.

| Measurement | Observable | What fixes its scale |
|---|---|---|
| Local relaxation | Static response minus the real part of the response to a periodic drive, using the same aperture to drive and measure | The relaxation generator \(H=H_0-1/2\), frequency calibration and readout gain |
| Shell comparison | Integral of the geometric mean of the two position densities (Hellinger affinity) | Classical microcanonical preparation at energies \(E\) and \(nE\) |
| Primitive scale record | Logarithmic derivative of the generating series of these overlaps | All expansive uniform gains preserving the unshifted energy ladder, counted once per gain |

Here \(u\) is a dimensionless relaxation time in the first experiment. In the second experiment \(u=\log(E'/E)\) is a logarithmic energy ratio. Comparing their responses uses these calibrations. A clock that generates the identification through its own motion would be additional physics.

### A local readout of the real gamma factor

Drive the linear relaxation equation \(\partial_t X=-HX+w_R f(t)\), and read out \(\langle w_R,X\rangle\). For a sinusoidal drive at angular frequency \(\xi\), multiply the static-minus-in-phase response by \(2\pi\). In the point limit Mehler's formula gives

\[
 k(u)=\pi e^{-uH}(0,0)=\frac{e^{-u/2}}{1-e^{-2u}}
       =\sum_{j\ge0}e^{-a_j u},\qquad a_j=2j+\tfrac12 .
\]

For \(R\downarrow0\) the individual static point responses diverge. Subtract them with a common cutoff. The difference is finite:

\[
 D_0(\xi)=2\int_0^\infty (1-\cos(\xi u))k(u)\,du
 =\sum_{j\ge0}\frac{2\xi^2}{a_j(a_j^2+\xi^2)}
 =\operatorname{Re}\psi\!\left(\tfrac14+i\tfrac{\xi}{2}\right)-\psi(\tfrac14).
\]

The last equality follows from the partial-fraction expansion of the digamma function. Each mode is a driven first-order relaxation with squared transfer magnitude \(|i\xi/(a_j+i\xi)|^2\) and weight \(2/a_j\). The constant \(\psi(1/4)-\log\pi\) comes from the arithmetic completion. Adding it gives the signed real-place multiplier, which can be negative. A normalized finite-vector return cannot give this unbounded point response. Its realization here uses a singular measurement limit. The dynamics in the displayed experiment are dissipative. A closed oscillator evolving as \(\exp(-itH_0)\) has a different response. [Mehler formula, Lemma 12.11](https://math.berkeley.edu/~fengt/282C.pdf#page=42) · [Digamma series, DLMF 5.7.6](https://dlmf.nist.gov/5.7.E6) · [Guinand–Weil formula, Lemma 2.2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2023/files_CTF-2023/05-Carneiro-Milinovich.pdf#page=7)

**What the measured response identifies.** Consider the stable quadratic traps \(H=(-\Delta+\sum_j\omega_j^2 x_j^2)/2-c\), with positive frequencies, point drive and receiver at \(q\), and a positive gain \(A_0\). Equality with \(D_0\) at all real frequencies fixes the dimension, trap frequencies, position, shift and gain in calibrated units. To see this, write the gain convention as \(2A_0\int(1-\cos(\xi u))K_u(q,q)\,du\). Finite response at a nonzero frequency requires \(d<6\) because \(K_u(q,q)\sim(2\pi u)^{-d/2}\). Stability supplies exponential decay at infinity. Twice differentiating gives the cosine transform of \(2A_0u^2K_u(q,q)\), an integrable function. Fourier uniqueness therefore identifies the heat kernel times its gain.

In the logarithm of Mehler's formula the leading term is \(-\tfrac d2\log(2\pi u)\). The linear coefficient is \(c-\sum_j\omega_j^2q_j^2/2\). The coefficients of \(u^2,u^3,u^4\) are respectively \(-\sum_j\omega_j^2/12,\;\sum_j\omega_j^4q_j^2/24,\;\sum_j\omega_j^4/360\). Comparing with
\(\log k(u)=-\log(2u)+u/2-u^2/6+u^4/180+O(u^6)\)
gives \(d=2,\ A_0=\pi,\ q=0,\ c=1/2\) and \(\sum\omega_j^2=\sum\omega_j^4=2\). Thus \(\sum(\omega_j^2-1)^2=0\), so both frequencies equal one. Fourier uniqueness uses the full response. It gives no stability estimate for fitting frequencies from a short, noisy record. [Formal parameter identification](../lean/mathlib/Unification/WeilTrapRigidity.lean)

The point-detector restriction matters. For example, the *trace over all even states* of an unshifted one-dimensional oscillator has the same heat trace \(\sum e^{-(2j+1/2)u}\). Its odd states have rates \(2j+3/2\) and give the centered digamma at \(3/4\), as in the gamma factor for odd Dirichlet characters. Other physical realizations exist. Central Green functions and digamma expressions for the two-dimensional harmonic oscillator also have an established literature. [Fassari and colleagues](https://doi.org/10.1088/1402-4896/ab0589) · [Even and odd completed L-functions](https://kskedlaya.org/ant/chap-funceq2.html) · [Connes and Consani on the archimedean place](https://arxiv.org/abs/2006.13771)

### The same aperture from the classical trap

For the classical shell \(E=(|p|^2+|x|^2)/2\), integrating the Liouville measure over the two momentum coordinates gives \(2\pi\,{\bf1}_{|x|<\sqrt{2E}}\) up to an immaterial boundary value. Its normalized position density is exactly \(w_{\sqrt{2E}}\). Hence the overlap of the square roots of the position densities is

\[
 a(n)=\int\sqrt{\rho_E(x)\rho_{nE}(x)}\,dx
      =\frac{\operatorname{area}(B_{\sqrt{2E}})}
             {\sqrt{\operatorname{area}(B_{\sqrt{2E}})\operatorname{area}(B_{\sqrt{2nE}})}}
      =n^{-1/2},\qquad n\ge1 .
\]

This identity holds at every \(R>0\). A classical energy shell supplies the hard aperture. Changing the ensemble while keeping the same trap changes the answer. Two canonical ensembles whose temperatures are in ratio \(n\) have Gaussian position densities and affinity \(2\sqrt n/(1+n)\).

There is a second, independent dimension test within the isotropic harmonic family. In dimension \(d\) the shell position density on its support is proportional to \(E^{-d/2}(1-|x|^2/(2E))^{d/2-1}\). Substituting \(x=\sqrt{2E}\,y\) gives the fidelity at large \(n\) as \(c_d n^{-d/4}(1+o(1))\), with \(0<c_d<\infty\). Indeed the remaining numerator integral tends to \(\int_{B_1}(1-|y|^2)^{(d-2)/4}dy\) by dominated convergence. The denominator is fixed by normalization. Thus the exponent \(1/2\) selects two dimensions within this family and this energy-ratio convention. Neither identification determines the dimension of physical spacetime.

### Where the primes enter

The unshifted *quantum* trap has energies \(j+k+1\), \(j,k\ge0\). Its distinct energy labels are \(1,2,\ldots\). Impose the operational rule that an expansive gain \(s\ge1\) must multiply **every** energy into another allowed energy. Applying the rule to the ground state forces \(s\) to be an integer. Every positive integer works. Composition is multiplication, so the indecomposable gains greater than one are precisely the primes. The use of the energy measured from the classical minimum fixes the energy origin for this rule. The static offset in the relaxation readout is a separate calibration.

An explicit controlled operation exists on the quantum ladder. Label the \(n\) states in the shell of energy \(n\) by \(0\le j<n\). The maps \(V_{m,r}|n,j\rangle=|mn,mj+r\rangle\) for \(0\le r<m\) are isometries with orthogonal ranges for fixed \(m\). Uniformly mixing their channels sends the uniform state of shell \(n\) to the uniform state of shell \(mn\). Composition uses the residue \(ms+r\) for successive choices \(s\) at gain \(k\), then \(r\) at gain \(m\). This specifies an external energy-changing operation. A spatial dilation that multiplies lengths by \(\sqrt m\) sends the ground-state mean energy to \((m+m^{-1})/2\), by scaling its equal kinetic and potential terms reciprocally. For \(m>1\) it cannot itself implement the exact spectral gain \(m\). [Formal gain action](../lean/mathlib/Unification/WeilScaleLadder.lean)

Count one return per admissible scale and set \(Z_a(s)=\sum_{n\ge1}a(n)n^{-s}\). Define the connected weights \(b(n)\) by
\[
 a(n)\log n=\sum_{d\mid n}b(d)a(n/d).
\]
The microcanonical overlap is completely multiplicative, so \(Z_a(s)=\zeta(s+1/2)\) for \(\operatorname{Re}s>1/2\) and \(b(p^k)=(\log p)p^{-k/2}\), with zero weight away from prime powers. This also follows directly by dividing the recursion by \(a(n)\) and using \(\sum_{d\mid n}\Lambda(d)=\log n\). No evaluation of an Euler product on its boundary is needed. The probe autocorrelation has compact support, so only finitely many delays enter the calculation.

The first integer with *two distinct prime factors* gives a short diagnostic. For any of the overlaps above,
\[
 b(6)=[a(6)-a(2)a(3)]\log6 .
\]
The planar microcanonical preparation predicts exactly zero at \(\log 6\). The canonical preparation predicts \(-\sqrt6\log6/21=-0.208995\ldots\). This compares two preparation rules on the same trap with precisely the same energy ratios. It tests how arithmetic weights arise from the record. An experiment would need no zero locations to make this comparison. [Dilation and connected-weight checker](../check/verify_dilation_prime_response.py)

The choice to count each distinct gain once matters. Counting every quantum state in a shell would introduce its multiplicity \(n\) and change the series. The global gain rule, the preparation, and the use of a logarithmic scale coordinate are physical assumptions in this shell comparison. Conventional quantum-graph constructions also recover prime repetitions and address the overall sign. [Kuipers, Hummel and Richter](https://doi.org/10.1103/PhysRevLett.112.070406)

## How much survives a finite detector?

The real-place drive has a controlled error at finite radius, even though exact theta reciprocity requires infinite bandwidth. With \(X,Y\) independent and uniform in the disk, Mehler's kernel divided by the central kernel is \(e^{-Q}\), where
\[
 Q=\tfrac12\coth u(|X|^2+|Y|^2)-X\cdot Y/\sinh u,\qquad
 Q\ge0,\qquad {\mathbb E}Q=\tfrac12R^2\coth u .
\]
Using \(1-e^{-Q}\le Q\) and \(1-\cos(\xi u)\le\xi^2u^2/2\) gives
\[
0\le D_0(\xi)-D_R(\xi)\le C R^2\xi^2,\qquad
C=\tfrac12\int_0^\infty u^2 k(u)\coth u\,du
=\sum_{j\ge0}\frac{2j+1}{(2j+1/2)^3}\in(8.3408,8.3409).
\]
The integrand is bounded at zero and decays at infinity. Scaling \(X,Y\) by \(R\) and applying dominated convergence shows that the ratio tends to \(C\) as both \(R\) and \(|\xi|\) decrease to zero through positive values. This makes \(C\) sharp. Keeping only radial modes \(j<N\) costs at most an additional \(2\xi^2/(R^2a_N^3)\) by Parseval for \(w_R\). The real-place error for a waveform \(f\) is bounded by the sum of these two coefficients times \(\|f'\|_2^2\), by Plancherel. [Finite-disk verification](../check/verify_disk_limit.py) · [Formal modal response and truncation](../lean/mathlib/Unification/WeilOscillatorResponse.lean)

We replayed the previously specified difference of two unit-height triangular pulses of half-width \(1/5\), separated by \(2\log16\). On this pulse \(\|f'\|_2^2=20\). The following numbers use the ordinary or dressed arithmetic coefficients, both poles, the real-place constant, and the dressed conductor when applicable. Only the oscillator measurement of the varying real-place term changes between rows. The sign is a property of that *combined* calculation.

| Real-place measurement | Ordinary full form | 27-state full form |
|---|---:|---:|
| Point limit, 256 modes with tail enclosed | \(0.0858944\) to \(0.0859329\) | \(-1.5776588\) to \(-1.5776204\) |
| Disk \(R=1/64\), first three modes only | \(-0.028406\), rounded | Negative |
| Same disk, first four modes only | \(+0.006065\), rounded | \(-1.657488\), rounded |

The three-to-four change shows why the detector's bandwidth must be stated when drawing conclusions from a finite calculation. Four is the first consecutive cutoff to recover the opposite signs for this particular detector and waveform. The uniform estimate at \(R=1/64,\ N=128\) bounds the full-form error on the pulse by 0.053654 in either model. [Pulse and independent digamma checks](../check/verify_oscillator_response.py) · [Finite-device enclosure](../check/verify_disk_limit.py)

## What remains for the physics explanation of RH

The gap experiment constructs the completed function from a specified preparation and filter. The three-rate experiment constructs a completion with the same reflection and pole residues and with off-line zeros. The two-end clock test distinguishes those systems without looking at their zeros. What is still missing is an inequality from the *single-rate dynamics* that makes the complete ordinary Weil form nonnegative for every admissible waveform. In particular, a proposed physical quadratic form must recover the signed prime delays, the contact term and the poles on the very same input, including pulses on which those terms nearly cancel. The Gaussian averaging of a gap return and positivity of its heat spectrum alone do not supply that inequality. The earlier short-pulse obstruction also excludes a fixed finite-vector response. [Weil's criterion in Bombieri's exposition](https://www.bdim.eu/item?fmt=pdf&id=RLIN_2000_9_11_3_183_0) · [Fixed-vector obstruction](TIME_RECORD_WEIGHTS.md)

**Replay.** From the authoring repository, use Python 3 with mpmath installed. The parity checker also runs with the standard library alone. The pinned Lean version is 4.36.0. The formal modules cover the indicated algebra, spectral counting, rigidity, mixture bounds and theta statements. The PDE, integral transforms and continuum bounds are analytical derivations in this document.

~~~sh
python3 -B checks/verify_gap_theta.py
python3 -B checks/verify_parity_detector.py
python3 -B checks/verify_dilation_prime_response.py
python3 -B checks/verify_oscillator_response.py
python3 -B checks/verify_disk_limit.py --probe
~~~
