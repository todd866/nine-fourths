# Work fluctuations in a bit latch

A Landauer floor is a statement about average cost. In a complete erasure cycle
with no net change in stored energy, the mean work supplied equals the mean heat
released to the bath. An individual write can fall below that average floor.
For a finite-depth latch, the switching work can also change the bit's stored
energy, so heat and work require separate accounting.

The Lean model starts in Gibbs equilibrium on a finite state space. Each step applies a
detailed-balance kernel, then switches the energy. The reverse protocol starts
in the final Gibbs law and undoes the switch before applying the kernel.
The Crooks ratio is $P_F(\omega)/P_R(\tilde\omega)=e^{(W-\Delta F)/k_BT}$
on reverse-supported paths. Jarzynski's equality gives
$\langle e^{-W/k_BT}\rangle_F=Z_\tau/Z_0=e^{-\Delta F/k_BT}$, with the partition
ratios telescoping. Jensen's inequality gives $\langle W\rangle_F\ge\Delta F$.
[Lean formalization](../lean/mathlib/Unification/WriteFluctuation.lean)

Raising one level of a flat bit by $\Delta$ gives the mean-work bound
$-k_BT\ln[(1+e^{-\Delta/k_BT})/2]$, which tends to $k_BT\ln 2$. This is the same
scale as the ideal uniform-bit erasure heat in `Landauer.landauer_bit_erasure`.
The initial Gibbs law is uniform, and the final equilibrium Gibbs law
approaches a point mass as the latch deepens.
[Landauer.lean](../lean/mathlib/Unification/Landauer.lean)

During an instantaneous latch, the bit stays in its initial state.
The trajectory on the level left at zero
does zero work with probability $1/2$. The mean work is $\Delta/2$, which
reaches the ideal erasure cost at $\Delta=2k_BT\ln 2$.

- C. Jarzynski, [Phys. Rev. Lett. **78**, 2690 (1997)](https://doi.org/10.1103/PhysRevLett.78.2690). % VERIFY
- G. E. Crooks, [J. Stat. Phys. **90**, 1481 (1998)](https://doi.org/10.1023/A:1023208217925). % VERIFY
