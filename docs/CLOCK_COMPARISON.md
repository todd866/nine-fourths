# Comparing pulse histories

[Winding and finite clock resolution](WINDING_GRAIN.md) derives an integer divisibility test from the measured change in a periodic phase record and works it through for a cubic oscillator signal.

A registration clock counts completed pulses. To compare two clocks, we can compare the events at which those pulses were emitted, or we can count the pulses that arrive at a receiver. The first comparison uses the geometry of the worldlines. The second also depends on how the signals travel. The Lean proofs are in [Unification.ClockComparison](../lean/mathlib/Unification/ClockComparison.lean).

## A moving light clock

Two parallel mirrors are separated by a distance \(L\). In their rest frame light travels \(2L\) in one round trip, so the proper period is \(2L/c\). In a frame where the mirrors move sideways at speed \(v\), perpendicular to the line joining them, a leg of duration \(h\) covers a transverse distance \(L\) and a sideways distance \(vh\). The light travels at the same speed \(c\), so the right triangle gives \((ch)^2=L^2+(vh)^2\). Solving for the positive duration of each leg gives the round-trip coordinate time \(\Delta t=\Delta\tau/\sqrt{1-v^2/c^2}\). Einstein used round trips of light and the constancy of its speed to compare clocks in his 1905 paper. The transverse mirror construction applies those principles. [A. Einstein, “Zur Elektrodynamik bewegter Körper,” Annalen der Physik 322 (1905), 891–921.](https://doi.org/10.1002/andp.19053221004)

The same factor applies to every ideal clock travelling on that straight timelike worldline. For any two ticks, the Minkowski interval gives \(\Delta\tau^2=\Delta t^2-\lVert\Delta\mathbf{x}\rVert^2/c^2\). Uniform motion gives \(\lVert\Delta\mathbf{x}\rVert=v\Delta t\), so \(\Delta\tau=\Delta t/\gamma\), where \(\gamma=1/\sqrt{1-v^2/c^2}\). The calculation uses the tick events and their separation. The same conversion holds for ticks supplied by light, an atomic transition or any other ideal comoving process.

## Pulses at a distant receiver

For an emitter in uniform longitudinal motion relative to a stationary receiver, let \(\beta=v/c\) be signed, with \(\beta>0\) for recession and \(|\beta|<1\). A pulse emitted at coordinate time \(t\) and distance \(x\) arrives at \(t+x/c\). Between emissions the distance changes by \(v\Delta t\), so the received period is \((1+\beta)\Delta t\). Dividing by the emitted proper period gives \(\gamma(1+\beta)\). Taking the inverse gives the frequency ratio \(\sqrt{(1-\beta)/(1+\beta)}\). Changing the sign gives the reciprocal for approach. Recession shifts the frequency down and approach shifts it up, while \(\gamma\) depends only on speed.

A radar comparison uses the midpoint of the station's sending and receiving times for each reflection event. Those times are \(t-x/c\) and \(t+x/c\). Between two reflections, the two corresponding period ratios are \(\gamma(1-\beta)\) and \(\gamma(1+\beta)\). Their arithmetic mean is \(\gamma\).

## An infalling clock

The Schwarzschild calculation follows radial free fall from rest at a finite radius outside the horizon. The infaller crosses at a finite proper time and has a positive interval of proper time between crossing and reaching the singularity. The corresponding distinction in a collapse model goes back to Oppenheimer and Snyder, who found finite collapse time for an observer comoving with the stellar matter. [J. R. Oppenheimer and H. Snyder, “On Continued Gravitational Contraction,” Physical Review 56 (1939), 455–459.](https://doi.org/10.1103/PhysRev.56.455)

In ingoing Eddington–Finkelstein coordinates the outgoing radial light equation is \(dr/du=(1-r_s/r)/2\), with \(u\) measured in length units. At the horizon an outgoing radial ray stays at the horizon. Inside, the outgoing radial branch moves to smaller radius. The proof uses a conserved quantity whose sign is the sign of \(r-r_s\), so an outgoing radial pulse emitted at or inside the horizon cannot reach a station outside it.

A receiver stationed beyond the release radius gets the pulses emitted strictly before crossing. A fixed positive proper period allows only finitely many of them. The local clock continues across the horizon, and scheduled pulses before the singularity still occur. A period shorter than the proper time remaining after crossing guarantees at least one such pulse.

For emission events approaching the horizon from outside, the arrival time at the station tends to positive infinity. Both the infaller's Schwarzschild emission time and the outward light travel delay diverge. The delay is the difference of the tortoise coordinates divided by \(c\). This limit concerns possible emission events arbitrarily close to crossing. A fixed-period train has only finitely many exterior pulses, each with finite arrival time.

In general relativity the event horizon is a causal boundary. For the Schwarzschild model above, the Lean theorems show that outgoing radial null rays reaching the exterior start outside the horizon and that the infaller's proper time continues through crossing. Ian Todd's reading of the horizon as “gravity's measurement” is a separate hypothesis of this programme.
