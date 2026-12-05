# What the centered fluid Laplacian says about primes

The Euler–Zeitlin model evolves a vorticity matrix by the commutator of its stream function and vorticity. The stream function comes from inverting the spatial Laplacian up to a scalar. This gives us a particular operator to measure before choosing any arithmetic statistic.

## A shear spectrum that reads out the primes

On the odd square torus of size $2K+1$, the centered Laplacian has Fourier eigenvalue $a^2+b^2$, with $-K\le a,b\le K$. These are dimensionless squared wavenumbers, with the fundamental axial wavenumber set to one. On the shear sector $b=0$, removing the constant leaves two modes of each magnitude $1,\ldots,K$. Lean constructs these eigenvectors, including the change back to vorticity matrices. Half the spectral trace in this sector is therefore

$$
D_K(s)=\tfrac12\operatorname{Tr}_{\mathrm{shear},0^{\perp}}(\Delta^{-s/2})
=\sum_{m=1}^K m^{-s}.
$$

Lean proves convergence to the Riemann zeta function for $\Re s>1$. The factor of two counts opposite directions. The inverse power expresses the trace in terms of wavenumber. The Fourier phase $e^{-it\log m}$ arises on varying the imaginary part of $s$. Actual Euler time is a different variable. A diagonal shear stream function gives a stationary flow in this model. [Spectral theorem and stationarity](../lean/mathlib/Unification/ShearSpectralZeta.lean)

Let $A_K(n)$ be half the measured multiplicity of wavenumber $n$. With $K\ge1$, the first coefficient is one. Matching coefficients in $-D'_K=D_K B_K$ determines the formal Dirichlet coefficients of $B_K$ from the counts alone.

$$
b_K(n)=A_K(n)\log n-
\sum_{d\mid n,\ d<n} b_K(d)A_K(n/d).
$$

Through $n=K$, Lean proves that $b_K(n)=\log p$ for $n=p^j, j\ge1$, and zero for every other positive integer. For example, 8 contributes $\log 2$ and 6 contributes zero when both are resolved. At $K=5$ the recurrence instead gives $b_5(6)=-\log 6$, which demonstrates why the cutoff matters. Summing the resolved coefficients gives Chebyshev's $\psi(x)$ exactly when $\lfloor x\rfloor\le K$ and $x\ge0$. This recovery is unconditional. The RH–Schoenfeld companion additionally supplies an accuracy guarantee against $x$, with its explicit logarithmic factor and the same bandwidth constraint. [Finite readout](../lean/mathlib/Unification/ShearPrimeRecord.lean) · [Closed RH companion](../lean/mathlib/Bridges/RH/Bound.lean) · [Independent Schoenfeld proof verification](https://math.mit.edu/~drew/shortgrh/#schoenfeld)

## The same spectrum in a wave ring

A wave moving at speed one on a ring of circumference $2\pi$ has complex Fourier modes $u_m(x,t)=e^{im(x-t)}$. Their real and imaginary parts give real traveling waves. Each mode satisfies the wave equation and all integer harmonics return after one circuit. The absolute frequency of harmonic $m$, in fundamental units, is $|m|$. Its signed-frequency sum, divided by two, therefore agrees with the shear trace at every cutoff. The wave and the stationary shear have the same arithmetic readout and different physical time evolution. [Wave equation, period and trace equality](../lean/mathlib/Unification/PeriodicWaveComparison.lean) · [Periodic wave boundary conditions](https://ocw.mit.edu/courses/6-730-physics-for-solid-state-applications-spring-2003/9d9c810dbeecefef530e788777cbb5f9_lecture_4d.pdf#page=22)

## What changes when the geometry changes

For $0\le n\le K^2$, Lean proves that the dimension of the full Laplacian eigenspace at $n$ equals the number of ordered, signed integer solutions of $a^2+b^2=n$. Thus a prime shell in band is present exactly when the prime is 2 or is 1 modulo 4. Changing the transverse squared wavenumber to $2b^2$ preserves every axial eigenvalue but exchanges two concrete predictions. The square admits 5 and excludes 3. The rectangular symbol admits 3 at $(1,1)$ and excludes every integer that is 5 modulo 8. [Eigenspace theorem and geometry control](../lean/mathlib/Unification/TorusArithmeticShells.lean)

The classical infinite square-lattice trace over both directions is $\sum' (a^2+b^2)^{-s}=4\zeta(s)L(s,\chi_{-4})$ for $\Re s>1$. The prime record recovered above uses the stated axial projection. The full trace includes the Dirichlet beta factor. [Travěnec and Šamaj, equations 1, 3 and 4](https://arxiv.org/html/1909.07112v2)

## An observable in the evolving flow

For Laplacian eigenmodes $A,B$ with nonzero eigenvalues $u,v$, the nonlinear field on their sum equals $(u^{-1}-v^{-1})[A,B]$. Equal input shells cancel. On the $5\times5$ centered torus the complex modes $(1,0)$ and $(0,2)$ produce a previously absent $(1,2)$ coefficient with derivative $\tfrac34(1-\zeta_5^{-2})$, where $\zeta_5$ is the primitive fifth root used in the Fourier transform. Lean obtains the derivative from the equation of motion. [Complex Fourier amplitude theorem](../lean/mathlib/Unification/TorusShellTransfer.lean)

For a test on physical vorticities choose $W=X-X^*$ with $X=T_{1,0}+T_{2,1}$, where $T_{a,b}=D^a S^b$ are unit-amplitude Fourier matrices. Lean proves on the $7\times7$ torus that initially empty modes $(3,1)$ and $(-1,-1)$ have equal nonzero amplitude rates. Along any differentiable trajectory through that state obeying the fluid equation, the ratio of their per-mode enstrophies tends to one. The shell-2 to shell-10 kinetic energy ratio tends to five. [Matched transfer and short-time energy theorem](../lean/mathlib/Unification/TorusMatchedTransfer.lean)

On the $11\times11$ torus a direct evaluation of the real-form matrix equation gives the same initial vorticity-amplitude magnitude, $\tfrac45|1-e^{-2\pi i/11}|\simeq0.45077209$, in two empty modes. One lies on prime shell 2 and the other on composite shell 10. Both start growing immediately. The normalization matters here. Per-mode enstrophy is $|\widehat W|^2/2$ and kinetic energy divides that quantity by the squared wavenumber $\lambda$. Both energy derivatives at the initial instant are zero. Integrating the full matrix equation gives energy ratios of 5.01914 at $t=0.2$ and 5.00030 at $t=0.025$. At the latter time, halving the integration step changed every matrix entry by less than $4\times10^{-13}$. [Reproducible matrix experiment](../check/verify_torus_arithmetic.py)

A test of physical prime clocks would fix a time-domain observable, such as the vorticity at a specified point, and predict two spectral peaks with frequency ratio $\log 3/\log 2$ before inspecting the time series. This ratio cannot be the ratio of two integer ring harmonics, since $3^n=2^m$ is impossible for positive integers $m,n$. The geometry and the ordinary fluid couplings already explain the short-time energy ratio above. An additional temporal prediction would need to specify the initial data, the time window and how the peaks change with the domain.


The physical-time comparison now includes a frozen vorticity-sensor test and an independent electrical mechanism for logarithmic phase rates. [Physical prime clocks](PHYSICAL_PRIME_CLOCKS.md)

## Replay

Run `lake build Unification` in `ontology/formal-mathlib`, `lake build` in its `Bridges/RH/bound` subdirectory, and `python3 checks/verify_torus_arithmetic.py` from the authoring repository root. The checker uses the Python standard library.
