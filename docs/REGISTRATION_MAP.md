# Registration, oscillators and gravity

[Moving sources](#what-can-a-moving-source-supply) give a two-level work threshold. The [horizon budget](#how-much-energy-can-a-rotating-horizon-supply) distinguishes small and finite transfers. [Exact resonance](#can-one-receiver-keep-drawing-from-successive-levels) determines when the two-level exchange can occur. A [three-cell relay](#can-a-storage-cell-capture-the-entire-available-energy) stores the recoverable energy. [Retaining the outputs](#can-we-retain-every-outgoing-auxiliary) separates local dephasing from joint reversibility.

Start with two questions. **What information survives a reversible change?** A record can lose distinctions that remain in auxiliary memory. **When does the lost information predict curvature?** The library gives two conditional answers.

1. The horizon argument connects a quantum history to Einstein’s equation under the stated geometric assumptions. [The registration equality test](#when-does-registered-information-equal-the-entropy-gain) gives conditions for tight accounting and identifies the corrections when it fails. For pure inputs, [branch overlaps](#can-interacting-histories-saturate-registration) give an exact test from the initial cut even with interacting gates. [Mixed preparations](#how-much-capacity-does-a-mixed-preparation-occupy) add a constraint from initial rank. [Thermal inputs](#can-a-thermal-input-saturate-a-growing-horizon) force a strict gap for positive area growth from the initial cut. [Energy return](#can-an-energy-cycle-hide-an-earlier-entropy-gain) constrains every intervening cut. [Gate contributions](#which-gates-supply-the-energy) extend the balance to arbitrary inputs. [Detailed balance](#what-can-transition-rates-determine) fixes scaled gaps on a connected network. [Reversible contacts](#do-reversible-contacts-determine-the-quantum-channel-from-its-rates) can give identical rates and different coherences. [Repeated contacts](#when-does-the-interaction-itself-produce-dephasing) yield dephasing for Gibbs populations, even with [repeated gaps](#can-repeated-gaps-support-persistent-coherence). [Finite retention](#can-a-finite-retained-auxiliary-reproduce-fresh-contacts-forever) forces recurrence.
   - [Two energy couplings](#which-distinctions-does-the-energy-spectrum-select) determine a measurement partition. [A finite schedule](#when-is-a-finite-number-of-contacts-enough) gives exact dephasing with balanced inputs. [The contact entropy argument](#what-does-the-entropy-of-finite-contacts-predict-at-a-horizon) covers the limit with biased inputs.
   - The entropy gain equals [the sum of generated mutual informations](#where-does-the-entropy-of-the-finite-schedule-go) and [the final mutual information with a prepared register](#do-the-correlations-survive-to-the-end-of-the-interval). [The reuse test](#can-one-two-level-auxiliary-replace-the-fresh-inputs) checks reversibility.
   - [Partial register access](#what-can-an-observer-recover-after-losing-the-earlier-register) gives a local maximum entropy interpretation. [One consistent history](#can-one-alternative-history-realize-the-local-entropy-maximum) can attain it only if later cuts generate no additional entropy. [Classical records alone](#what-does-the-complete-classical-record-determine) can leave the gain undetermined, even with [arbitrary later gates](#can-later-interactions-recover-the-first-entropy-gain).
2. The thermal array argument starts with a mode distribution and a conformal chart. Matching a weak entropy response fixes a differential equation. A controller can change that equation, with a corresponding stress correction. The [information scan](#what-can-the-information-scan-determine) recovers the spatial response and tests whether the exchange model can realize a changing history. The [current construction](#can-currents-generate-the-probe-scale) starts from a trajectory without supplying its conformal profile. The [axis calibration](#can-the-probes-identify-the-light-cone) replaces the initial null scan with individual channels and pair sums.

[ContactField.supply_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L301) connects the reversible contact model to the array test. It uses the incoming probe correlations to fix a phase law and the last outgoing probe to prepare the quantum state.

[ContactField.correlation_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L586) gives a second route through a finite unitary gate. It expresses the area test directly in terms of correlations created between the driven probe and two fresh auxiliary words.

[ContactField.sign_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L842) fixes the gate in advance. Exact dephasing then selects a frequency-to-scale ratio for each integer word length.

[ContactField.feedback_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L1099) uses a reversible feedback rule that converges from any detuning to those selected ratios.

[Contact geometry](#which-arrays-fit-a-conformal-chart) tests the combined response of those modes and constructs a compatible stress tensor in a restricted chart.

**The missing connection** is one dynamics that supplies the averaging law, the thermal spectrum and the horizon geometry together. Deriving an area law with given geometry does not construct that geometry. In particular, the driven transition has a negative area target somewhere. A positive entropy contribution alone cannot restore the original match there.

The [ontology](ONTOLOGY.md) gives the physical interpretation. The [input register](BRIDGES.md) lists assumptions of the wider programme. The [entry audit](../survey/SPINE_ENTRY_AUDIT.md) covers the seven-clause theorem. [SpineCompact](../checks/SpineCompact.lean) reduces the inputs for an existence construction by choosing witnesses. [SpineInvariant](../checks/SpineInvariant.lean) also uses the record recovery work. These are separate checks. The results below have not all been integrated into the [entry theorem](../lean/mathlib/Unification/Spine.lean).

### One horizon for the orbit and the channel budget

[SpineOrbit.assemble](../checks/SpineOrbit.lean#L175) uses a point of the same measured field that supports the bounded orbit. It constructs the local horizon before imposing balance. Its return type after all remaining inputs is the original SpinePremises. Lean checks the count of 75 inputs including 37 propositions, the same count as completeOrbit. This construction trades independent data for a family of quantum readings and compatibility conditions. It restricts the models covered. Counting arguments alone misses those changes.

Write S for entropy produced by the averaged phase orbit in nats, B for ln(2) times the lost bits, and F for crossing flux divided by the measurer's bath energy kT. The reading supplies the emitters, the identification of their lost heat with crossing flux and a quantum realization of the cut. For each null direction,

    S ≤ B ≤ F.

So S ≥ n ln(2) suffices to fund n channels. The crossing flux can be positive even when the cut exports zero heat into its own bath. The construction does not use memory heat as the crossing flux.

On a measured region in dimension at least three, assuming S equals the local entropy density times area change, the field equation is equivalent to S = B = F everywhere on the null cone. Conversely, imposing those two equalities makes the field equation equivalent to the entropy–area law. Reversible emitters and tight cut accounting suffice for the equalities. Neither direction constructs the geometry or selects the frequencies.

The pointer test charges the cycle and the label reset separately against the same budget. At an exactly filled budget a retained copy permits the extra reset, while a weak nonzero drive can rule it out without that copy. The test leaves the copy in memory and does not identify the probe with the source of the field.

### Can the phase average arise from motion?

A pointer moves around a finite ring. Each basis state controls its displacement. On a given step, states that move the pointer the same distance stay coherent. Distinct displacements lose their mutual coherence in the reduced system. This reproduces an average over the phases of the pointer’s fundamental Fourier mode. No random observation time is required. With one uninterrupted ring, continuing for a full cycle restores every coherence. The first history construction uses fresh pointers. The next construction changes the displacements to reuse one ring.

For a concrete example take a ring of six positions and velocities one and four. They give distinct displacements after one step and the same displacement after two. The observation depth determines which distinctions survive.

A blank pointer reveals the displacement. A uniform pointer reveals nothing locally, even though the reduced system undergoes the same change. To price this difference, suppose a separate classical displacement record must be erased while retaining the final pointer. Let N be the ring size, μ the initial pointer law and Q the reset budget. The minimum over exact implementations of

    Q / (kT) + log N − H(μ)

equals the Shannon entropy of the displacement. The entropy deficit measures the initial order supplied with the pointer. The theorem does not derive its physical preparation cost. The horizon comparison uses a sum of separate budgets and assumes the entropy–area law.

The construction derives an effective average given the translation and the inaccessible pointer. Encoding a supplied partition as velocities still leaves the origin of those velocities open.

### Reusing one register

Take two steps with two and three distinct sector labels. On a six-position ring the first step adds zero or one and the second adds zero, two or four. No later choice can cancel the first distinction. Arbitrary unitary mixing on the system is allowed between writes. Adding internal degrees of freedom within a sector does not change the required number of positions.

The same scheme works for any prescribed finite history. Each step multiplies the required capacity by the number of distinct labels used at that step. This is minimal among schedules protecting all combinations of labels. A restricted input or a requirement to reproduce just one marginal could need less space.

Starting from a uniform register, its reduced state remains exactly uniform. The system’s entropy increase equals the increase in mutual information between the system and register. This quantity is nondecreasing through the protected steps. The schedule, initial product state and available register capacity are supplied. The result gives no permanent arrow, and a uniform register alone cannot serve as a readable log.

For a supplied horizon reading the same finite construction runs through both endpoints of the stretch. When both gaps close, Einstein balance is equivalent to the increase in mutual information equalling entropy density times area change on every null pencil. The register size can vary by pencil. The original quantum and emitter data are still needed.

### Reading the ring and paying for reuse

Start the same register at position zero. At each protected step the probability of reading an address equals the quantum probability of the corresponding outcome sequence. The proof follows the unnormalized quantum branch at that position, including the unitary mixing between writes. It applies to the diagonal reading of the final register. It does not require the entire joint state to be classical.

In the six-position example, a final reading of five decodes to one followed by two, since 5 = 1 + 2 × 2. A uniformly initialized ring instead gives the same reduced system history with a uniform final reading. The next comparison uses those two preparations separately.

    Uniform ring correlation growth
      ≤ blank ring readout entropy growth
      ≤ lost registrations in nats
      ≤ crossing flux divided by kT.

A classical process matching the blank ring’s readings attains zero exported heat on each protected write. Clearing the completed address while retaining a copy of the earlier address has a minimum heat of kT times the readout entropy growth. The process assumes tight second-law endpoints. Storage, making a copy and preparing a blank are separate resources.

[Orbit.assembleRead](../checks/SpineOrbit.lean#L1521) uses the readable entropy increment for the channel budget. It returns the same spine type with 75 inputs including 37 propositions. Its field test assumes the minimum endpoint reset heat equals crossing flux. A sufficient condition is reversible emitters and an existing horizon memory that decodes earlier outcomes. The new ring process supplies a decoder for itself. Identifying that process with an independently supplied horizon memory still requires a proof.

### Building the horizon memory from the history

[Orbit.realize](../checks/SpineOrbit.lean#L1707) takes a schedule of quantum histories, one for each direction, and uses the ring as the horizon memory itself. Write g(k) for the increase in Shannon entropy of the outcome sequence over the selected steps. The thermal emitter runs for g(k) / ln 2 ticks. Matching the crossing flux to temperature times g(k) is an explicit input. In these units Boltzmann’s constant is one.

The two endpoint entropy allowances must differ by η times the signed area change. To fit both actual readings the smallest starting allowance is the initial reading entropy plus max(0, g(k) − η ΔA(k)). This allowance can differ from the physical register’s log cardinality. Both endpoints fill their allowances exactly when the area law holds. [Orbit.assembleSchedule](../checks/SpineOrbit.lean#L1888) uses the matched schedules and this saturation test in the compact spine. It retains 75 inputs including 37 propositions.

**Can any schedule work?** For a local balanced realization the answer is no. One symmetric matrix A must give g(k) = kᵀAk for every null direction. This is also sufficient at a point. Choose units with temperature, pencil weight, boost and entropy density equal to one, and choose A for both stress and Ricci. A field still requires a compatible metric and conservation laws. If the null vectors are unnormalized, g(ak) = a²g(k) for positive a. No fixed finite register can handle all scales of a direction with positive growth.

**Can the reading itself predict geometry?** A [fitted schedule](../checks/SpineOrbit.lean#L1770) exists for any nonnegative null flux. It chooses the outcome entropy after the flux is given. For example, with identity stress and Ricci equal to a times the identity, the same positive-flux history fits every a, while the balance test selects a = 1. This separates fitting the record from predicting curvature. The open task is to generate the schedule independently and derive a compatible field.

### What does a weak drive add to the reset cost?

Compare two runs on the same prepared population, one rotated and one idle. Both write a single label to a blank ring. Each run has a [least reset budget](../checks/SpineOrbit.lean#L2038). The idle probe already carries uncertainty. At increasing contact depth the [absolute budget per squared drive diverges](../checks/SpineOrbit.lean#L2053), even for a direction that excites no mode.

Subtract the idle budget at each depth before dividing by squared drive. The [array limit](../checks/SpineOrbit.lean#L2084) gives a quadratic form fixed by the oscillator rows and frequencies. This difference compares two experiments. It gives no discount on the cost of clearing either record and does not provide an exact finite schedule for assembleSchedule.

[The field test](../checks/SpineOrbit.lean#L2114) compares this limit with kT times the horizon entropy change. Matching the excitation response in one responsive direction per point calibrates the bath. The test still needs the horizon geometry, the identification of the bath scale with horizon temperature and the excitation flux in every null direction.

### How many directions must agree?

[Orbit.finite_field](../checks/SpineOrbit.lean#L2202) uses the [finite fan](../lean/mathlib/Unification/LedgerFromRecords.lean#L375) for both tests. In four dimensions take the six rays with spatial part ±eᵢ and time component 1, plus the six ordered pairs with spatial part 3eᵢ + 4eⱼ and time component 5 for distinct spatial indices. These twelve directions suffice at each point. Each test still uses an exact weak-drive limit. The calibration direction can be chosen separately.

A multiple of the metric contributes zero on every null ray. The flux and area tests therefore leave one scalar undetermined in each tensor comparison. [Orbit.tensor_unique](../checks/SpineOrbit.lean#L2237) shows what an independently known non-null contraction would add. The null horizon laws do not supply that datum.

### Must the controller settle before the experiment?

[Orbit.running_field](../checks/SpineOrbit.lean#L2414) allows a finite number of feedback steps for each nonzero drive. The resulting frequency sets both the energy per excitation and the odds used to prepare the contact word. As the drive tends to zero, feedback steps and contact depth can grow at unrelated rates. Both responses converge to the forms selected by the sign rule.

The key is [Orbit.moving_ground](../checks/SpineOrbit.lean#L2272). Two nearby fixed odds bound the ground probability at every depth, so the fixed-odds convergence theorem controls the moving experiment. Each word still uses one bias throughout. This proof concerns measured labels and excess reset budgets. It does not assert that a finite feedback iterate already gives exact dephasing in the sign gate. The rule, word lengths, scales and drive rows remain inputs.

### Does the sign gate itself create enough correlation?

[Orbit.gate_field](../checks/SpineOrbit.lean#L2619) uses the same finite unitary interaction for the excitation flux and the mutual information between probe and reservoir. The [finite feedback rule](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L961) reaches an exact dephasing channel only if it starts at the target. [Orbit.sign_flux_exact](../checks/SpineOrbit.lean#L2591) shows that the energy readout remains exact even off target.

Write g for the full dephasing entropy gain, I for the mutual information created and r for the remaining coherence multiplier. [Orbit.sign_gap](../checks/SpineOrbit.lean#L2520) gives 0 ≤ g − I ≤ |r| g for each mode. Dividing by squared drive preserves the bound away from zero. The scaled gain has a finite limit and the multiplier tends to zero, so the scaled gap vanishes without a rate assumption. At finite depth the two quantities can still differ. The field comparison uses limiting data and retains the geometric and calibration inputs above.

### Can the gate data select a conformal metric?

[Orbit.chart_field](../checks/SpineOrbit.lean#L2781) assumes a four-dimensional conformally flat chart with a time-dependent profile normalized at zero. At the origin, the twelve fan readings of scaled mutual information must equal p times the squared time component for one positive p. A further timelike probe must have zero scaled excitation response. Along the time axis one null direction must satisfy the area relation at every time. These are exact limiting observations.

With unbounded future registration on an affine clock, the profile is f(t) = at with a = √(p / (2ηc)). The source obtained by trace reversal obeys fluid continuity and Einstein’s equation with Λ = 0. [Orbit.chart_source](../checks/SpineOrbit.lean#L2756) separately identifies this choice by varying the metric with the full symmetric energy response held fixed. This choice of variation and the future orientation are inputs. [Orbit.triad_tests](../checks/SpineOrbit.lean#L2803) verifies the tests for a spatial triad with arbitrary starting detunings.

### Can one calibration replace the area time series?

The proposed FrameFlow law uses the inverse conformal scale as a single wave multiplying a fixed spatial projector. Its derivative is the sum of currents from the oscillator rows. The wave drives each current through its row and the limiting energy weight. [Orbit.reverse_frame](../checks/SpineOrbit.lean#L2842) proves time reversal symmetry. [Orbit.triad_flow](../checks/SpineOrbit.lean#L2959) constructs a nonzero solution. Spatial isotropy enters through the common wave and projector.

[Orbit.frame_shape](../checks/SpineOrbit.lean#L2880) derives the response shape and the profile equation together. With positive response, [Orbit.one_area](../checks/SpineOrbit.lean#L2983) reduces the area series to one exact limit at the normalized origin. Equivalently, the gain g must satisfy 2ηcgT = 1 for the array temperature T. This fixes a product of scales. The current law alone does not determine it.

[Orbit.flow_field](../checks/SpineOrbit.lean#L2923) then uses the future clock condition to select expansion. The result still assumes the four-dimensional conformal chart and the trace-reversal prescription. Feedback converges in the measurement experiment. The differential equation uses the limiting coefficients throughout.

### What would the currents tell us about the clock?

For one spatial column, let K be the sum of squared currents divided by their individual energy weights. Let w be the inverse scale factor. [Orbit.current_change](../checks/SpineOrbit.lean#L3013) gives K(t) − K(0) = g(w(t)² − w(0)²). This is an indefinite conserved difference. K is a model observable. No identification with heat exported to a bath is assumed.

[Orbit.current_clock](../checks/SpineOrbit.lean#L3087) shows that K falls below some fixed ceiling arbitrarily late exactly when an endless future affine registrar exists. The choice of future is still an input. On that branch K(0) − K(t) tends to g. [Orbit.current_criterion](../checks/SpineOrbit.lean#L3133) combines clock selection and area matching into a single limit with target 1/(2ηcT).

[Orbit.arbitrary_drawdown](../checks/SpineOrbit.lean#L3164) explains why the target needs independent evidence. The same three oscillator rows and controller rule support every positive value of the drop by varying the gain. Conservation and clock selection alone leave that scale free.

### Can the initial state pick the clock direction?

[Orbit.minimal_clock](../checks/SpineOrbit.lean#L3272) compares the initial weighted squared current K in any one spatial column with the gain g. In the active three-mode model K ≤ g. Exactly one direction supports an endless affine registrar if K = g. Neither direction does if K < g. At equality the signed projection of the current selects the direction. A negative projection selects increasing coordinate time. Reversal flips the projection and leaves K unchanged.

[Orbit.initial_field](../checks/SpineOrbit.lean#L3291) uses that initial condition and the gain calibration to reconstruct the expanding solution in the selected orientation. [Orbit.symmetric_no_clock](../checks/SpineOrbit.lean#L3325) gives a solution of the same calibrated triad law with zero initial current and the full area series. No endless registrar exists in either direction there. The model still needs an explanation of initial saturation. The clock test concerns the capacity for indefinite registration and does not establish a microscopic breaking of time reversal.

### Can a long record establish saturation?

[Orbit.persistent_deficit](../checks/SpineOrbit.lean#L3354) gives a constant deficit Δ = g w(t)² − K(t) = g − K(0), with w the inverse scale factor. A trajectory with positive deficit cannot reach saturation under this flow. For N completed writes at service rate r, [Orbit.writes_bound](../checks/SpineOrbit.lean#L3462) gives N T p Δ < 2 a r, where T is the array temperature, p is the response power and a is the characteristic rate. At fixed parameters, more writes tighten the upper bound.

[Orbit.long_finite](../checks/SpineOrbit.lean#L3425) constructs a solution for each requested N with the same calibrated triad and unit service rate. Translate the symmetric profile so its turning point occurs at N and normalize the origin. The area series holds and the clock completes at least N writes by then, despite positive deficit at every time. The initial currents depend on N. The result concerns a lower bound on the count. It makes no claim that the full timing records coincide.

### Does the field equation force an endless clock?

[Orbit.deficit_field](../checks/SpineOrbit.lean#L3591) applies to general normalized three-mode frame profiles. Fix the source by the prescribed metric variation of the full energy response. The field equation then holds exactly when the gain is calibrated and Λ = −3 T p Δ. Here T is the array temperature, p is the oscillator response power and Δ is the initial saturation deficit. [Orbit.term_clock](../checks/SpineOrbit.lean#L3620) gives Λ = 0 precisely when one orientation supports indefinite registration.

[Orbit.finite_field_window](../checks/SpineOrbit.lean#L3641) shows why the distinction matters. For each N, a calibrated solution with neither endless clock completes at least N writes by time N with unit service rate. Its cosmological term satisfies Λ < 0 and N times its absolute value is less than 6a. The array and gain stay fixed while the initial state and Λ vary.

The sign conclusion depends on the source prescription. [Orbit.metric_shift](../checks/SpineOrbit.lean#L3635) shows that adding z times the metric to the source shifts Λ by the gravitational coupling times z. Null flux measurements alone cannot fix that offset.

### How much current can the same geometry hide?

[Orbit.hidden_dimension](../checks/SpineOrbit.lean#L3738) gives three visible spatial combinations per column and n − 3 independent invisible ones for an active n-mode array. The spatial dimension is fixed by the model. The number of internal modes can grow. [Orbit.current_split](../checks/SpineOrbit.lean#L3674) shows that the invisible offsets stay constant under this coupling. They can store initial distinctions, but the flow alone cannot update them.

Let H be the weighted squared load of that offset. [Orbit.load_split](../checks/SpineOrbit.lean#L3704) separates the total load as K(t) = H + w′(t)²/(T p). For more than three modes [Orbit.arbitrary_hidden](../checks/SpineOrbit.lean#L3841) realizes every H ≥ 0 at fixed design and profile. There is no upper bound on the total load from geometry alone.

[Orbit.projected_clock](../checks/SpineOrbit.lean#L3796) and [Orbit.projected_field](../checks/SpineOrbit.lean#L3805) extend the three-mode tests using K(0) − H in place of K(0). The signed projection still selects the clock direction. The calibrated cosmological term becomes −3 T p [g − (K(0) − H)] for the prescribed source.

### Can invisible currents move?

[Orbit.hidden_oscillator](../checks/SpineOrbit.lean#L3992) constructs a moving solution for every active frame array with more than three modes. Rotate the invisible offsets between spatial columns 1 and 2 at the frequency of a chosen oscillator. [Orbit.turn_undo](../checks/SpineOrbit.lean#L3877) reverses the operation by negating the angle. The combined hidden load stays constant. The full load in the two columns also includes the changing profile contribution.

[Orbit.stationary_iff](../checks/SpineOrbit.lean#L3974) shows why this requires a new interaction. The original law forces the offsets to remain stationary. [Orbit.spin_law](../checks/SpineOrbit.lean#L3951) adds the quarter-turn of the offsets times the angular velocity. The model supplies the choice of rotation. It gives no independent energy budget for the controller.

[Orbit.rotating_field](../checks/SpineOrbit.lean#L4024) proves that the visible clock and gravitational criteria are unchanged. This motion alone cannot close a positive visible saturation gap. A change to that gap would require an interaction reaching the visible currents.

### Can stored current become visible?

[Orbit.boundary_exchange](../checks/SpineOrbit.lean#L4131) compares two normalized initial states for the same array with more than three modes. One has spatial current entirely in the hidden subspace. The other supports an endless clock. A weighted reflection maps the first state to the second. Its normal is chosen from both states. [Orbit.switch_laws](../checks/SpineOrbit.lean#L4105) proves reversibility and preservation of each column’s weighted load. These properties give no controller heat budget.

[Orbit.switch_obstruction](../checks/SpineOrbit.lean#L4208) rules out one common cosmological term for these two histories under the prescribed gate source. If the source on each branch may include a constant metric multiple, [Orbit.offset_required](../checks/SpineOrbit.lean#L4228) gives the exact condition for a common term. For the symmetric and expanding pair, the offsets z and w must satisfy α(z − w) = 3a², where α is the gravitational coupling. A physical interaction would still have to produce that change and join the histories.

### What happens during a continuous exchange?

Consider a proposed scalar extension with inverse scale w, velocity v = w′ and an additional amplitude h. The equations are v′ = a²w − 2awh and h′ = 2awv. [Orbit.exchange_conserved](../checks/SpineOrbit.lean#L4268) fixes v² + h² − a²w². [Orbit.exchange_field](../checks/SpineOrbit.lean#L4349) and [Orbit.exchange_area](../checks/SpineOrbit.lean#L4439) use the same stress correction for Einstein’s equation and the sign-gate area comparison. The array construction below realizes h under a modified current law.

[Orbit.bounce_law](../checks/SpineOrbit.lean#L4309) gives w = 1/cosh(at) and h = aw². The profile admits indefinite registration in both orientations. With the calibrated rate the cosmological term is zero. At the turn the correction has negative density and the [area target is negative](../checks/SpineOrbit.lean#L4417). Positive gate correlations alone cannot supply that target. The symmetric solution does not implement a single directed switch between the two earlier histories.

### Can the oscillator currents carry the exchange amplitude?

[Orbit.lift_law](../checks/SpineOrbit.lean#L4547) constructs currents for every scalar solution. The ordinary frame reading misses the extra direction. A second measurement, a weighted projection onto that direction, recovers h. In reverse, [Orbit.array_reduction](../checks/SpineOrbit.lean#L4563) derives the scalar equations from the proposed array dynamics. This leaves room for other invisible currents.

[Orbit.array_field](../checks/SpineOrbit.lean#L4601) uses that same h in both the field equation and the area discrepancy. [Orbit.array_bounce](../checks/SpineOrbit.lean#L4617) shows why the change in dynamics matters. The original flow excludes these currents. The construction still needs a physical explanation for the modified law and for the negative correction at the turn.

### Can initial conditions select just one endless clock or avoid the correction?

For global solutions of this exchange law with a nonzero rate, neither outcome is possible. [Orbit.exchange_offset](../checks/SpineOrbit.lean#L4638) fixes h − aw². Combining it with the conserved balance bounds w², so the affine clock rate 1/w² has a positive lower bound. [Orbit.array_clocks](../checks/SpineOrbit.lean#L4682) gives endless registration in both orientations. This test leaves open whether memory or a boundary condition selects a direction.

If w″ were strictly positive everywhere, its slope would strictly increase. Boundedness forces the slope at zero to be negative in both orientations, a contradiction. [Orbit.exchange_turn](../checks/SpineOrbit.lean#L4709) therefore gives a point with w″ ≤ 0. It need not be a bounce. At that event [Orbit.exchange_deficit](../checks/SpineOrbit.lean#L4720) forces a negative correction density in this frame. [Orbit.array_gap](../checks/SpineOrbit.lean#L4738) shows that even the calibrated gate misses the uncorrected area law there. The sign concerns the additional term alone, leaving the total energy density undecided.

### What can one changing gate record determine?

Use the weak-drive limit L on one conformal ray with known positive array power P. [Orbit.history_iff](../checks/SpineOrbit.lean#L4769) gives w = √(L/P). Write D = w″/w. Under the exchange law D = a² − 2ah and h − aw² is constant. Thus [Orbit.history_square](../checks/SpineOrbit.lean#L4794) recovers a² = P(D(s) − D(t))/(2(L(t) − L(s))) whenever the levels differ. This needs the local curvature of the exact limiting curve at both points. Two isolated readings are insufficient.

For positive a, h = (a² − D)/(2a). For a supplied positive area scale c, [Orbit.history_calibration](../checks/SpineOrbit.lean#L4810) fixes η = P/(2ca²). [Orbit.history_prediction](../checks/SpineOrbit.lean#L4907) uses these reconstructions and the inferred cosmological term in the corrected field equation. This identifies parameters within the proposed dynamics. The conformal probing rule, spatial response and dynamics remain inputs. The six-reading method below treats errors in the recovered scale under a vanishing slope-error assumption.

[Orbit.history_reverse](../checks/SpineOrbit.lean#L4849) preserves the inferred squared rate and reverses the signed slope at mirrored points. A record with an assigned order therefore distinguishes motion where the slope is nonzero, while the rate alone cannot choose the order. [Orbit.history_static](../checks/SpineOrbit.lean#L4871) exhibits one constant history shared by every exchange rate.

### Can a finite set of readings recover the field parameters?

Take three times s, t, z with distinct squared inverse scales q = w². Sample each time and again after the same short interval d. Divide the gate signal by known power and take the square root to estimate w. Estimate v with a forward difference. For each adjacent pair form the slope M of v² against q. [Orbit.energy_slope](../checks/SpineOrbit.lean#L4934) and [Orbit.three_levels](../checks/SpineOrbit.lean#L4943) give a² = (M(s,t) − M(t,z))/(q(z) − q(s)) for exact velocities. The same data recover h(s), the cosmological term and the calibration at fixed positive c.

[Orbit.finite_gate](../checks/SpineOrbit.lean#L5089) proves simultaneous accuracy to any positive tolerance. First choose sufficiently small nonzero spacing. For each such spacing take the common drive sufficiently close to zero with feedback length and contact depth increasing. The six readings are gate statistics, each of which can require many interactions. The theorem supplies no numerical cutoff or experimental sample budget. Additive errors after the square root must vanish, and their change within each pair divided by d must also vanish. Fixed independent noise is outside this guarantee.

### Does the observed curve force the proposed dynamics?

Let W be the normalized square root of the limiting gate signal and q = W². Fit a positive rate a, an offset b and a balance K from three distinct levels and their slopes. Then test the entire history against

    (W′)² = K − b² + (a² − 2ab) q − a² q².

[Orbit.gate_criterion](../checks/SpineOrbit.lean#L5273) proves that the test passes exactly when some array with the proposed exchange law realizes this profile, given the spatial response and a normalized hidden direction. The three points determine the coefficients. Agreement elsewhere is a separate prediction. The result establishes compatibility with this array model and leaves the microscopic realization open.

Differentiation first gives the acceleration error multiplied by velocity. At rest that product alone tells us nothing. [Orbit.curve_flat](../checks/SpineOrbit.lean#L5166) shows that wherever the error is nonzero its derivative vanishes. The squared error therefore has zero derivative everywhere. Motion at even one point forces it to vanish globally. [Orbit.curve_converse](../checks/SpineOrbit.lean#L5186) uses this argument without assuming isolated turning points.

[Orbit.gate_prediction](../checks/SpineOrbit.lean#L5297) derives the corrected field equation with cosmological term 3K from the fitted curve, with the conformal probe, spatial response and positive area scale still supplied. [Orbit.frame_excluded](../checks/SpineOrbit.lean#L5309) proves that the original positive-gain flow cannot pass on a changing global profile. Finite parameter estimates alone cannot verify the full curve.

### What can the information scan determine?

First scan the reference null directions and one timelike direction. The null readings must agree with a common positive power P times the squared time component. The timelike reading must vanish. [Orbit.scan_shape](../checks/SpineOrbit.lean#L5332) shows that together they fix the spatial response. For a design with n modes the remaining dimension per column is n − 3. [Orbit.scan_criterion](../checks/SpineOrbit.lean#L5380) combines this count with the full curve test. A positive-rate exchange realization exists exactly when the test passes and n exceeds three. The scan does not count the modes or select one invisible direction.

Now follow a single conformally scaled ray with limiting information L. [Orbit.scan_energy](../checks/SpineOrbit.lean#L5413) predicts the energy response in every direction from L, temperature and the spatial quadratic form, even before testing the curve. [Orbit.scan_source](../checks/SpineOrbit.lean#L5424) identifies the stress tensor for the adopted metric variation. Its normalization depends on the area scale, which cancels against the calibrated coupling in [Orbit.scan_coupling](../checks/SpineOrbit.lean#L5443).

For a changing history that passes the curve test, [Orbit.scan_field](../checks/SpineOrbit.lean#L5471) recovers f = −log √(L/P) and expresses both source terms and the cosmological term through the measured curve. This is reconstruction inside the assumed conformal chart. The probe already uses its scale. The [current construction](#can-currents-generate-the-probe-scale) below derives the scaling under a spatial transport rule. General horizon geometry remains open.

### Can currents generate the probe scale?

Start with the array currents, a chosen normalized hidden direction and positive exchange rate a. Denote the hidden projection by H and the first visible diagonal current by V. Fix the scale at label zero to one. The proposed current equations use W = √(1 + (H − H(0))/a) and require the radicand to stay positive. [Orbit.current_dynamics](../checks/SpineOrbit.lean#L5535) gives W′ = V. [Orbit.current_smooth](../checks/SpineOrbit.lean#L5556) and [Orbit.current_iff](../checks/SpineOrbit.lean#L5635) give the unique normalized profile f = −log W. This is an equivalent formulation of the normalized exchange model. It still assumes the current law and initial spatial alignment.

Drive the spatial components of a ray by applying the visible current matrix to its initial vector k. Require the transported vector to stay null with the same time orientation. [Orbit.transport_iff](../checks/SpineOrbit.lean#L5668) proves that the unique result is Wk. The null cone and its time orientation are inputs. The result cannot choose an arrow of time.

[Orbit.current_spine](../checks/SpineOrbit.lean#L5708) uses one reference information scan and that current trajectory to predict the limiting information along the reference ray, the energy along every transported null ray, and the corrected field equation. The cosmological term is 3(V(0)² + H(0)² − a²). The construction supplies a conformal scale within a fixed four-dimensional causal structure. The axis calibration below recovers the cone within this four-channel model. Deriving the transport rule and channel structure from microscopic interactions remains open.

### Can the probes identify the light cone?

Test the four individual channels and their six distinct pair sums. Require zero response on the designated reference axis, a common positive information response P on each other axis, and additivity on each pair. [Orbit.axis_shape](../checks/SpineOrbit.lean#L5772) recovers the quadratic response by polarization. The calibration does not require previously labelled light rays.

Call a nonzero vector k matched when its limiting gate information equals P times the square of its reference component. [Orbit.match_cone](../checks/SpineOrbit.lean#L5828) identifies precisely the Minkowski null directions. [Orbit.match_metric](../checks/SpineOrbit.lean#L5842) fixes a symmetric form vanishing on them up to a scalar. The choice of four channels, the reference axis and the comparison rule enter this argument.

Along a matched path the reference component cannot cross zero continuously. [Orbit.matched_path_iff](../checks/SpineOrbit.lean#L5895) combines this with the spatial current rule to fix the path from its initial vector. It preserves either initial sign and does not select a thermodynamic arrow.

For the transported reference ray let L be its limiting information. Impose −g₀₀ L = P to fix the remaining scale. [Orbit.readings_metric](../checks/SpineOrbit.lean#L5922) then identifies the unique fitted coordinate metric. [Orbit.measured_spine](../checks/SpineOrbit.lean#L5947) connects it to the same chart used for the energy predictions and the corrected field equation. The normalization is a separate choice. General horizon geometry and a microscopic origin for the current dynamics remain open.

### Can an energy reading fix the clock and metric scale?

Carry a nonzero matched vector along the reference coordinate line (t,0,0,0). This is a vector transported along that line, not a trajectory along the light ray itself. [Orbit.reference_scale](../checks/SpineOrbit.lean#L6011) computes parallel transport from the metric connection. [Orbit.reference_unique](../checks/SpineOrbit.lean#L6129) shows that one such path fixes the time-dependent conformal profile up to an additive constant. That constant multiplies the metric by a fixed positive factor.

Let E(t) be the weak-drive gate energy on the transported vector. For a trial conformal profile, [Orbit.clock_flux_iff](../checks/SpineOrbit.lean#L6059) equates parallel transport with constancy of the product of E(t) and the affine clock rate. Multiplying the entire metric by a constant leaves this test unchanged.

Set the clock origin to zero and require C′(t) E(t) = E(0). [Orbit.flux_unique](../checks/SpineOrbit.lean#L6096) proves that the only differentiable clock satisfying this calibration is the normalized affine clock. [Orbit.flux_spine](../checks/SpineOrbit.lean#L6159) gives the same answer for every matched path. Identifying −g₀₀ with that clock rate recovers the metric in the corrected field equation. This is a clock interpretation of the earlier normalization. The product condition and reference units still require physical justification.

### Can integer gate counts reproduce the affine clock rate?

At drive b, price each identical gate copy by its expected excitation change b² E(t,b), where E is the scaled gate energy response at label t. For a common positive budget Q, take the largest affordable integer N(t,b). [Orbit.batch_affordable](../checks/SpineOrbit.lean#L6192) and [Orbit.batch_remainder](../checks/SpineOrbit.lean#L6202) show that the unused budget is smaller than one gate cost for sufficiently weak drive.

[Orbit.ratio_clock](../checks/SpineOrbit.lean#L6313) shows that N(t,b)/N(0,b) approaches the derivative of the normalized affine clock for each fixed t. The numerical budget cancels. [Orbit.batch_growth](../checks/SpineOrbit.lean#L6355) ensures the denominator eventually becomes positive and also exposes the resource cost. Each batch is finite, while the required counts grow without bound in the limit.

[Orbit.packing_spine](../checks/SpineOrbit.lean#L6332) connects this count ratio to the corrected field profile. When Q equals the initial limiting energy response, the sum of the individual gate information readings tends to the initial limiting information response at every label. This sum need not equal the joint information in a correlated batch. The model assumes additive expected costs and maximal use of a shared budget. It does not account for preparation, feedback or erasure work, or prove that a physical registrar follows this rule.

### Does the count clock survive memory reset?

The contact address has a nonzero undriven price. [Orbit.address_split](../checks/SpineOrbit.lean#L6409) separates the full sum of reset thresholds into that baseline at the same controller settings and a drive-dependent increment. These are two different budgets. Treating a contact reset as an extra charge assumes that it is billed separately from the gate excitation.

- **Incremental reset.** If the baseline is already covered, the increment changes the common coefficient of the weak response. [Orbit.extra_clock](../checks/SpineOrbit.lean#L6491) proves that the coefficient cancels in the count ratio at fixed bath temperature.
- **Full reset per copy.** If every copy pays for independently clearing all contact addresses, its cost tends to a positive constant R. For m ≥ 1 and mR < Q < (m+1)R, [Orbit.reset_comparison](../checks/SpineOrbit.lean#L6512) gives exactly m affordable copies at both labels for sufficiently weak drive. The ratio becomes one. Below R no copy eventually fits. At exact multiples the plateau proof does not apply. [Orbit.full_information](../checks/SpineOrbit.lean#L6473) still gives zero limiting summed gate information for every fixed positive Q.

These results concern expected excitation and the model’s address thresholds. They do not establish which clearing protocol a physical implementation uses, or how it funds the baseline.

### Can keeping a copy remove the baseline cost?

[Orbit.pointer_observed](../checks/SpineOrbit.lean#L6543) identifies the distribution of the actual finite gate pointer with the observed contact distribution. For a deterministic record Y of a pointer X, immediate clearing costs kT times H(X) − H(Y), with the difference taken before multiplication. Clearing Y later without other side information costs kT times H(Y). [Orbit.finite_clearance](../checks/SpineOrbit.lean#L6623) gives the exact combined threshold for the array. [Orbit.copy_ledger](../checks/SpineOrbit.lean#L6611) puts the entire charge on the retained copy.

[Orbit.retained_clock](../checks/SpineOrbit.lean#L6721) applies this accounting to the growing batches used to estimate the affine rate. If the immediate budget stays bounded, then at sufficiently weak drive each mode’s side record must distinguish both binary pointer values. The sum of the deferred reset thresholds grows without bound. This is a future clearing cost under the chosen protocol. It does not imply that heat has already been exported.

The result assumes separate clearing with the same deterministic encoding for every copy of a mode at each drive. The joint analysis below treats independent and fully shared copies. Coherent reversal remains a separate question.

### Can a joint encoder avoid the deferred cost?

Let the encoder see every mode and copy. Its finite output alphabet may grow as drive b weakens. [Orbit.joint_threshold](../checks/SpineOrbit.lean#L6815) gives the exact combined price for erasing the batch given the code and then clearing the code alone. This price is kT times the joint entropy.

For independent mode pointers and independent repetitions, [Orbit.joint_clock](../checks/SpineOrbit.lean#L6923) gives a quantitative result at the reference excitation budget. Write R for the positive single-array reset baseline, C′(t) for the normalized affine rate and D for the deferred clearing threshold. If immediate clearing stays within a fixed budget, then

    b² D → C′(t) R.

The logarithm of the number of available code symbols must grow without bound. This applies to deterministic encoders of the whole batch. It does not require separate encoders or individual resets.

[Orbit.copy_marginals](../checks/SpineOrbit.lean#L6783) compares these batches with repetitions of one shared draw. Every single-copy distribution agrees, yet the shared batch has a joint clearing threshold tending to R. This comparison concerns classical record distributions. The reversible operation below preserves additive visible expectations. The reservoir model below also accounts for energy transfers on each input.

### Where do the distinctions go when all visible copies agree?

Start with m + 1 independent classical draws. Keep the first visible and exchange the other entries with m blank auxiliary slots, relabelling the blank and the first value in each exchange. [Orbit.share_involution](../checks/SpineOrbit.lean#L6960) proves that the same operation recovers the original data. [Orbit.share_law](../checks/SpineOrbit.lean#L6988) gives the shared distribution on visible outputs. [Orbit.share_energy](../checks/SpineOrbit.lean#L6997) preserves the expectation of any sum of single-copy observables. This leaves the auxiliary energy, interaction work and physical gate implementation unspecified.

For any injective realization with fixed initial auxiliary data, [Orbit.hidden_entropy](../checks/SpineOrbit.lean#L7013) gives exactly m H(X) of entropy in the auxiliary conditioned on the visible batch. [Orbit.sharing_clock](../checks/SpineOrbit.lean#L7075) shows that even with the visible copies available, clearing those hidden slots costs an amount whose product with squared drive tends to the affine clock rate times the single-array reset baseline. Undoing the operation instead restores the independent records.

[Orbit.sharing_balance](../checks/SpineOrbit.lean#L7109) also permits initial correlations. Restoring the auxiliary distribution while keeping the shared visible output requires spending m H(X) of mutual information. [Orbit.fresh_obstruction](../checks/SpineOrbit.lean#L7130) rules this out for an initially independent auxiliary when H(X) is positive and m ≥ 1.

### What happens when the sharing operation conserves energy?

[Orbit.share_unitary](../checks/SpineOrbit.lean#L7309) implements sharing with a finite reservoir. Its levels are the distinct energy differences relative to a ready level. The permutation conserves total energy on every basis input and applying it twice restores the full state. The specified system energy may include auxiliary slots. The model leaves preparation of the ready level and implementation of the permutation open.

[Orbit.battery_pinching](../checks/SpineOrbit.lean#L7237) computes the reduced quantum channel. Ignoring the reservoir removes the matrix entries between branches with different energy transfers and retains those with the same transfer. [Orbit.battery_entropy](../checks/SpineOrbit.lean#L7270) identifies exactly when this increases von Neumann entropy. Classical diagonal inputs have no such coherence to lose. [Orbit.battery_average](../checks/SpineOrbit.lean#L7293) recovers the same channel by averaging periodic phases if their equality classes coincide with the transfers. The [finite construction](#do-the-energy-transfers-determine-the-phase-average) below removes the common-period requirement.

For m + 1 identically priced copies with energy range ΔE and energy-degenerate auxiliary slots, [Orbit.reservoir_span](../checks/SpineOrbit.lean#L7340) and [Orbit.charge_span](../checks/SpineOrbit.lean#L7350) give a sharp span of 2m ΔE. Both transfer extremes occur among the allowed inputs. [Orbit.clock_span](../checks/SpineOrbit.lean#L7372) shows that with a fixed positive gap this capacity diverges in the reference clock limit, even though expected visible energy is unchanged. Capacity measures the range of possible transfers, not the energy dissipated.

### Do the energy transfers determine the phase average?

For an involution F on a finite basis with diagonal energy E, set D(i) = E(F(i)) − E(i). [Orbit.transfer_echo](../checks/SpineOrbit.lean#L7428) obtains the phases of D from forward and reverse energy rotations interleaved with F. In units with ħ = 1, each distinct positive gap g between values of D supplies one time π/g. At that step average the current matrix with its phase-rotated image, giving both equal weight.

[Orbit.gap_average](../checks/SpineOrbit.lean#L7499) proves that the resulting matrix after the system permutation is exactly the one obtained by ignoring the initially sharp reservoir. No common period is required. Every unequal-transfer entry cancels at its own step. Equal-transfer entries survive all steps.

[Orbit.transfer_readout](../checks/SpineOrbit.lean#L7549) gives a second characterization. Any additive readout invariant under all these transfer rotations and faithful on their common fixed matrices must give the same answer. [Orbit.transfer_spine](../checks/SpineOrbit.lean#L7570) connects both results to the energy-conserving unitary and von Neumann entropy increase. The construction determines phase frequencies from the given energies and permutation. It does not derive the energies themselves, or show that a physical observer implements the binary mixture.

### Can a battery reading identify entropy growth?

[Orbit.transfer_marginal](../checks/SpineOrbit.lean#L7600) identifies the battery record with the energy transferred by the reversible step. [Orbit.transfer_system](../checks/SpineOrbit.lean#L7637) shows exactly which distinctions the system loses when we ignore the battery. Two inputs with equal transfers retain their mutual coherence.

[Orbit.transfer_budget](../checks/SpineOrbit.lean#L7644) gives **0 ≤ ΔS ≤ H(transfer) ≤ Q/(kT) + H(retained)**. The last inequality assumes the record can be cleared with heat budget Q while keeping a function of its value. Q prices that separate operation. It is distinct from the energy exchanged in the step.

[Orbit.transfer_contrast](../checks/SpineOrbit.lean#L7680) shows why the incoming state matters. When each input has a distinct transfer, a coherent square-root state gains the full record entropy. Its already dephased counterpart gains zero. Both give the same reduced system state and the same reduced battery state. Even reading both marginals leaves the entropy change undetermined.

### Can the same ladder supply the flux and the entropy?

Reflect rung i into rung n − 1 − i and store the energy difference in the battery. Write D for the mean initial rung minus the mean reflected rung. [Orbit.ladder_heat](../checks/SpineOrbit.lean#L7729) gives a mean battery gain of **gap × D**. [Orbit.ladder_read](../checks/SpineOrbit.lean#L7758) recovers the finite phase average from that interaction. With amplitudes √p the reduced system gains H(p) in entropy.

[Orbit.ladder_field](../checks/SpineOrbit.lean#L7790) assumes that the mean battery gain is the horizon crossing flux and that the system gain matches the area law. Under the existing spacetime hypotheses the field equation then asks for **gap × D = T H(p)** on every null pencil. [Orbit.ladder_spacing](../checks/SpineOrbit.lean#L7781) fixes the spacing for a given p with D > 0. If p itself depends on the spacing this remains an implicit equation.

[Orbit.passive_obstruction](../checks/SpineOrbit.lean#L7833) rules out a simple source for this flux. If populations never increase with energy, reflection leaves the battery with nonpositive mean gain. Positive temperature and positive population entropy require a positive gain. An active preparation must therefore explain the energy supply for this model. The geometry and the two identifications remain inputs.

### What does a retained record change on the next pass?

Let Z be the first charge transfer and K a function of Z copied outside the reversal. Ignoring the copy gives pinching by K. [Orbit.return_joint](../checks/SpineOrbit.lean#L7848) shows that running the interaction backward returns the battery to zero charge. The system loses precisely the matrix entries linking different K values. The return also gives back the energy obtained on the outward stroke.

For an initial state with amplitudes √p, [Orbit.retained_entropy](../checks/SpineOrbit.lean#L7859) gives residual system entropy H(K). [Orbit.reuse_budget](../checks/SpineOrbit.lean#L7893) makes the next gain **H(Z) − H(K)**. Multiplying this by kT gives the threshold for clearing Z given K in the conditional clearing model. A full record leaves zero new gain. A constant label allows the entire first gain again.

[Orbit.reuse_shortfall](../checks/SpineOrbit.lean#L7933) compares outward strokes of the reflected ladder. Both reduced outputs repeat exactly. If the first mean transfer equals kT times the first gain, the second mean transfer exceeds kT times the new gain by **kT H(K)**. The record changes the balance even though both output marginals agree. This calculation assumes a surviving copy. It does not explain the origin of the first record or provide a continuing energy supply.

### Where does the surviving record come from?

[Orbit.write_basis](../checks/SpineOrbit.lean#L7983) computes the energy transfer, swaps a blank pointer value with the chosen transfer label, then reverses the energy transfer. The pointer records a basis label. It does not copy an arbitrary quantum state. [Orbit.write_unitary](../checks/SpineOrbit.lean#L7991) proves energy conservation for a pointer with equal energy levels and exact recovery when the whole operation is repeated.

[Orbit.written_pointer](../checks/SpineOrbit.lean#L8041) gives the pointer distribution. [Orbit.written_return](../checks/SpineOrbit.lean#L8026) derives the partial loss of coherence used in the next-pass calculation by ignoring the pointer. [Orbit.write_obstruction](../checks/SpineOrbit.lean#L8064) shows why access matters. A coherent preparation and its already dephased counterpart give the same remaining joint state when the label has positive entropy. Even a decoder with access to the battery cannot recover every input without the pointer.

[Orbit.written_budget](../checks/SpineOrbit.lean#L8089) ties the write to the subsequent clearing threshold. This construction requires an initially blank pointer. It explains loss of recoverability for a specified observer. A mechanism keeping the record inaccessible over many cycles and a preferred direction of time remain open.

### Does a long-lived record select a direction of time?

A binary label controls a pointer. One value leaves the pointer still and the other moves it one site per step. On an N-site ring, [Orbit.ring_trace](../checks/SpineOrbit.lean#L8161) gives exact recurrence at multiples of N. [Orbit.ring_window](../checks/SpineOrbit.lean#L8177) shows that the same finite phase average matches all reduced readings on an integer line through step N − 1. A longer ring can postpone the first return beyond any prescribed observation window.

On the line, [Orbit.line_trace](../checks/SpineOrbit.lean#L8132) sums over pointer sites. For each matrix entry at most one site contributes. [Orbit.line_history](../checks/SpineOrbit.lean#L8212) exhibits distinct preparations with identical reduced states at **every nonzero integer step**, including both signs. The inverse translation recovers the original global matrix. The history here consists of passive reduced snapshots. It excludes the starting slice, interventions and access to the pointer.

[Orbit.line_budget](../checks/SpineOrbit.lean#L8192) uses a bit of the energy transfer as the label. The residual entropy and the subsequent conditional clearing threshold are the same in both directions. The blank site singles out an origin. Persistent local loss alone supplies no preferred sign in this model. The step index counts reversible translations, with no new entropy increment after the first separation.

### Can correlations distinguish the two directions?

Start with m independent source values of entropy H each, encoded as square-root amplitudes, and a blank record. [Orbit.head_group](../checks/SpineOrbit.lean#L8261) gives a reversible head motion. [Orbit.head_local](../checks/SpineOrbit.lean#L8268) shows that a unit step can change only the slot it crosses. On one side the head couples to a different source value at each crossing. On the other it couples repeatedly to the same value.

[Orbit.head_direction](../checks/SpineOrbit.lean#L8333) matches the distribution at each individual slot. [Orbit.head_growth](../checks/SpineOrbit.lean#L8373) gives the reduced source entropy at every distance t from 1 through m. It is **tH on the independent side and H on the repeated side**. The first records agree in entropy. At each subsequent crossing only the independent side gains another H. [Orbit.head_budget](../checks/SpineOrbit.lean#L8309) links that difference to the cost of clearing the source given the recorded word.

[Orbit.head_mirror](../checks/SpineOrbit.lean#L8325) reverses the profile by interchanging the two coupling functions. The direction is supplied by which source values the head accesses. The calculation does not derive this asymmetry from a symmetric initial condition. Each extra increment uses another independent value and a blank slot.

### Can a stored bit reinforce a direction?

[Orbit.switch_group](../checks/SpineOrbit.lean#L8428) gives a single reversible rule. [Orbit.switch_record](../checks/SpineOrbit.lean#L8449) writes a source bit into a blank control on departure from the origin. [Orbit.switch_memory](../checks/SpineOrbit.lean#L8438) shows that later steps away from the origin use the stored bit even if the source bit is changed. The control selects which way the head encounters fresh values and which way it repeats one value.

With the control included in the observed word, [Orbit.switch_split](../checks/SpineOrbit.lean#L8492) accounts for both branches and the entropy of the control itself. Let p and q be the probabilities of true and false, and H the entropy of one independent data value. [Orbit.switch_arrow](../checks/SpineOrbit.lean#L8513) gives **S(+t) − S(−t) = (p − q)(t − 1)H** for 1 ≤ t ≤ m. The first step has no difference. For positive H and t > 1, [Orbit.switch_balance](../checks/SpineOrbit.lean#L8524) proves that the difference vanishes exactly for equally weighted branches.

[Orbit.switch_clear](../checks/SpineOrbit.lean#L8536) prices clearing the source while retaining the whole record. [Orbit.switch_price](../checks/SpineOrbit.lean#L8546) gives the difference between the two thresholds. The model amplifies an initial bias over a finite supply of independent values. It supplies the routing program and the selector distribution. It does not derive a universal direction from an unbiased preparation.

### Can an oscillator supply the stored control?

[Orbit.oscillator_arrow](../checks/SpineOrbit.lean#L8651) uses the rotated probe’s outcome distribution for the selector. For excited population r before rotation and angle x, the signed difference is **(2r − 1) cos(2x) (t − 1) H**. Wiring the excited outcome to the other branch reverses the sign. Equal initial populations give zero difference for every angle. This connects the models through a probability distribution. The [quantum controller](#can-the-oscillator-write-the-controller-record-without-sampling) realizes the record directly for each chosen displacement.

[Orbit.price_population](../checks/SpineOrbit.lean#L8566) recovers the excited probability from the reverse minus forward clearing thresholds at two steps. Divide that difference by kT H, add one and halve. This requires known positive H and the model’s minimum clearing budgets. Arbitrary measured heat expenditures need not be tight.

[Orbit.scan_exact](../checks/SpineOrbit.lean#L8606) compares that reading with the zero-drive reading at the same feedback and contact depth. Weighting the population changes by known oscillator energies recovers the array flux. Applying binary entropy before differencing recovers the excess clearing cost. [Orbit.switch_field](../checks/SpineOrbit.lean#L8617) uses these quantities in the existing conditional equivalence with Einstein’s equation. The temperature, calibration and crossing-flux tests still have to hold on the supplied geometry.

## How do the three projects connect?

The [external catalog](registration_refs.jsonl) pins each comparison to a theorem and a repository revision. Use `--refs` to search by project, theorem, relation or description. The local theorem in each result is a starting point for `--route`. External rows live in the separate SQLite table `crossref`. Neither shortest paths nor common dependencies traverse them.

- **Downstream** means the [42 spine map](https://github.com/todd866/42/blob/b935e72f547ebffb4fa56013d4b60e7a95c64a75/docs/SPINE_MAP.md) reports a theorem use at its pinned Nine-fourths release. The entropy rate bounds reuse Landauer results. The local link opens the corresponding name in this snapshot. The newer controller proofs have no such downstream claim.
- **Comparison** identifies a shared question. For example, 42 compares a deterministic cycle with an independent source. The controller here compares repeated and independent values. Both examples distinguish single-site statistics from joint behaviour. Deep Thought's phase echo returns a position while the finite pointer returns a reduced matrix. A comparison supplies no Lean dependency.

A normal build reads the catalog offline. For source checks, point the builder at a directory containing clones named after the projects with the pinned Git objects available. This checks declaration lines and namespaces. Downstream rows also check the package revision, the named use in the source and the generated spine map. These checks do not compile external proofs.

```sh
python3 tools/registration_map.py --build .lake/registration.jsonl --sources "$HOME/Projects"
python3 tools/registration_map.py --refs downstream
python3 tools/registration_map.py --refs deep-thought
python3 tools/registration_map.py --refs head_direction
```

An optional `--extra PATH` on the build command adds a local JSONL catalog of the same format. Supply it again on rebuild. Keep databases containing unpublished references local.

### Can the oscillator write the controller record without sampling?

[Orbit.gate_record_entropy](../checks/SpineOrbit.lean#L8721) feeds the entire feedback output into a controlled unitary write together with an independent data word. The oscillator auxiliaries are still present. Only after the write do we trace out the source. [Orbit.controller_entropy](../checks/SpineOrbit.lean#L8698) gives the same record entropy as the calculation using a sampled control bit. This statement concerns the record marginal. The full joint states need not agree.

[Orbit.gate_population](../checks/SpineOrbit.lean#L8733) uses the entropy difference between the +2 and −2 output records. With positive data entropy this recovers the excited population. [Orbit.quantum_readings](../checks/SpineOrbit.lean#L8757) restores both array responses, and [Orbit.controller_field](../checks/SpineOrbit.lean#L8764) carries them through the conditional field test.

This realizes the probability connection above by a finite circuit for each requested displacement. The circuit writes the final label directly. It does not show that one autonomous Hamiltonian generates the head motion, prepares fresh data and blank memory or produces the assumed horizon geometry.

### Can one fixed unitary give both controller readings?

[Orbit.tick_next](../checks/SpineOrbit.lean#L8820) uses a cyclic clock to undo the current label, write the next one and advance the clock in one permutation. The five clock positions encode displacements 0, +1, +2, −2 and −1. [Orbit.clock_joint](../checks/SpineOrbit.lean#L8890) gives the joint source and record state at every step. [Orbit.clock_reset](../checks/SpineOrbit.lean#L8899) returns the complete prepared state at step five if left undisturbed.

[Orbit.orbit_population](../checks/SpineOrbit.lean#L8922) uses the record entropies at steps two and three of the same evolution. These are state properties. Estimating both by measurements can require repeated preparations. [Orbit.orbit_field](../checks/SpineOrbit.lean#L8950) uses the resulting energy and entropy responses in the existing conditional equivalence with Einstein’s equation.

The clock and the label schedule are supplied. The permutation recomputes labels from the source. It need not implement the local head update between neighbouring slots. The negative displacement is a programmed setting. The circuit gives no preferred direction of time or autonomous preparation of the oscillator, clock and memory.

### Does the stored bit actually control the next write?

[Orbit.sweep_choice](../checks/SpineOrbit.lean#L9183) changes the control while holding the source and data fixed. At the second crossing one setting writes the second value and the other repeats the first. [Orbit.sweep_memory](../checks/SpineOrbit.lean#L9114) shows that changing the original selector source has no effect between nonzero positions. [Orbit.slide_slot](../checks/SpineOrbit.lean#L9015) confines changes in the data record to the slot being crossed.

One fixed permutation advances a head through positions 0, +1, +2, +1, 0, −1, −2, −1 and back to 0. [Orbit.sweep_joint](../checks/SpineOrbit.lean#L9101) recovers the joint controller state after discarding the clock. [Orbit.sweep_pair](../checks/SpineOrbit.lean#L9125) identifies the two entropy readings at ticks two and six. [Orbit.sweep_field](../checks/SpineOrbit.lean#L9160) transports the conditional field test to this implementation.

The program supplies the path and the coupling rule. Returning to the origin undoes the record and departure writes it again. [Orbit.sweep_reset](../checks/SpineOrbit.lean#L9108) proves exact recurrence after eight undisturbed ticks. This gives reversible control for a finite interval. It does not explain durable lock-in or the origin of a preferred direction.

### Can the field readings certify a complete reset?

No. Copy the first data value after tick one of the eight-step scan and leave the copy outside the controller. [Orbit.hidden_gain](../checks/SpineOrbit.lean#L9341) proves that **every later pointer marginal is unchanged**. At tick eight the clock and pointer are blank again, yet the reduced source, including the two data slots, has gained exactly H(data) in entropy. The undisturbed circuit instead restores the entire input.

[Orbit.retained_reset](../checks/SpineOrbit.lean#L9280) allows other copying times and coarser labels. Positive residual gain requires a nonzero coherence across two different copied labels. [Orbit.copied_population](../checks/SpineOrbit.lean#L9363) proves that the oscillator population estimate entering both field responses is unchanged. The two experiments therefore agree on these inputs to the field test while differing in microscopic recovery.

The copy is an additional unitary write into prepared memory. The entropy comparison excludes that memory. These marginal equalities do not assert identical joint histories under arbitrary further interventions or unavoidable loss when the copy is accessible.

### What measurement distinguishes the reset histories?

Test the data register at the end of the scan with the [projector onto its prepared state](../checks/SpineOrbit.lean#L9379). [Orbit.intact_data](../checks/SpineOrbit.lean#L9452) gives return probability one for the undisturbed scan. [Orbit.score_law](../checks/SpineOrbit.lean#L9446) gives the sum of squared probabilities of the first data value when it was copied at tick one. The ordinary pointer readings still agree.

Prepare each data value with square-root amplitudes from the same thermal word law used by the sign gate. [Orbit.score_dephasing](../checks/SpineOrbit.lean#L9476) then makes a return probability of one half equivalent to exact dephasing. [Orbit.score_frequency](../checks/SpineOrbit.lean#L9480) identifies the corresponding frequency ratio. The score depends on the matched data law. An unrelated preparation would not identify the gate frequency.

[Orbit.reset_test](../checks/SpineOrbit.lean#L9513) gives at least log 2 nats of additional reduced source entropy at half return. The projector acts on the data register, beyond the ordinary pointer. A single successful return is possible in either history. Estimating the probability requires repeated preparations.

### Can the gate select a frequency without a matched data register?

Compare the two word addresses in the sign gate’s own reservoir. [Orbit.tie_rate](../checks/SpineOrbit.lean#L9554) gives the probability of equality. [Orbit.tie_undisturbed](../checks/SpineOrbit.lean#L9537) shows that ignoring the comparison outcome leaves the joint gate state unchanged. This is a nonselective statement. Conditioning on a specific result can change the state.

[Orbit.tie_frequency](../checks/SpineOrbit.lean#L9573) identifies the selected frequency when the probability is one half. With an adjustable bias, begin with the interval [0,1] and test the midpoint. Keep the upper half when the tie probability exceeds one half and the lower half otherwise. [Orbit.band_certificate](../checks/SpineOrbit.lean#L9618) bounds the remaining **bias** interval by 2⁻ʲ after j exact comparisons. [Orbit.band_frequency](../checks/SpineOrbit.lean#L9650) gives convergence after conversion to frequency. No additional copy of the word distribution is needed for this comparison.

[Orbit.tie_interval](../checks/SpineOrbit.lean#L9671) handles a supplied error bound. An interval wholly above one half or with upper endpoint at most one half certifies the corresponding decision. An interval straddling one half may require more data. [Orbit.tie_gap](../checks/SpineOrbit.lean#L9656) also bounds the information gap from the same imbalance. [Orbit.band_field](../checks/SpineOrbit.lean#L9684) connects the limiting frequency to the field test. It assumes the array agrees with the limit and retains the temperature, geometry and flux hypotheses. This search uses adjustable preparations and an external comparison rule.

### What can a finite set of reservoir observations establish?

[Orbit.batch_decision](../checks/SpineOrbit.lean#L9878) takes m independent gate preparations at one trial bias. Count the fraction of ties. Above ½ + ε, increase the bias. Below ½ − ε, decrease it. In between, report a bias error of at most 64ε and a gap between quantum gain and gate mutual information of at most 4ε times the absolute gain.

[Orbit.tie_tail](../checks/SpineOrbit.lean#L9835) bounds the probability of an incorrect direction or invalid certificate by **1/(4mε²)** for this batch. The estimate is conservative. For ε = 0.001 and five million independent trials the bound is 5%, the bias tolerance is 0.064 and the gap tolerance is 0.4% of absolute gain. [Orbit.tie_distance](../checks/SpineOrbit.lean#L9761) explains why the bias estimate can be much coarser than the information estimate.

The failure bound concerns a single decision. Multiple adaptive decisions require accounting for the full sequence. Repeated reads of one unchanged reservoir do not supply independent trials. The bound concerns bias, and a frequency bound must account for the logarithmic conversion near zero.

### How much error accumulates during an adaptive search?

Start with the unit interval. At each midpoint use a fresh batch of m independent comparisons. Keep the upper half for a tie fraction above ½ + ε and the lower half below ½ − ε. Otherwise stop and report that midpoint. After j decisions at most, report the midpoint of the remaining interval.

[Orbit.search_certificate](../checks/SpineOrbit.lean#L10018) gives a bias radius of **max(64ε, 2⁻⁽ʲ⁺¹⁾)** with failure probability at most **j/(4mε²)** over the entire search. The proof follows the conditional batches through the tree, including early stops. [Orbit.adaptive_frequency](../checks/SpineOrbit.lean#L10045) converts the interval to frequency. A bias interval reaching zero gives only a lower frequency bound.

[Orbit.sampled_frequency](../checks/SpineOrbit.lean#L10087) proves convergence in probability for ε = 2⁻⁽ʲ⁺¹⁾ and m = (j+1)8⁽ʲ⁺¹⁾. This is a sufficient schedule with exponential cost. [Orbit.sampled_mode](../checks/SpineOrbit.lean#L10109) applies it to an exactly dephasing mode. This does not yet bound the downstream field error when many mode estimates and weak drives vary together.

### How do sampled oscillator frequencies affect the field test?

[Orbit.sampled_horizon](../checks/SpineOrbit.lean#L10390) lets the frequencies come from finite searches. At each spacetime point the test compares energy with horizon heat and quantum mutual information with the scaled area change. Under the horizon, temperature, calibration and energy assumptions, agreement in the sense below is equivalent to the field equation with one common cosmological constant.

For any fixed positive tolerance, [Orbit.joint_risk](../checks/SpineOrbit.lean#L10324) bounds the chance of missing either target anywhere in the finite set of directions by n × 2⁻⁽ʲ⁺¹⁾ once the drive is sufficiently weak. Here n counts modes and j counts search rounds. The proof allows correlated modes with the prescribed individual search laws. Search and contact depths must both diverge as the drive vanishes. Neither has to grow faster than the other.

[Orbit.sampled_unique](../checks/SpineOrbit.lean#L10360) rules out two different targets by finding an outcome close to both. The theorem takes a family of finite sampling distributions as input. It supplies neither an experimental drive threshold nor a mechanism that generates the horizon geometry.

### Where do the samples come from?

[Orbit.recorded_horizon](../checks/SpineOrbit.lean#L10537) constructs a finite record distribution for the preceding test. At each round, a batch of binary tie readings at the current midpoint determines which half to test next. An ambiguous reading stops the search. Unused rows contain false bits and the decoder ignores them. The decoder only needs the stored bits and the public search schedule.

[Orbit.replay_law](../checks/SpineOrbit.lean#L10481) verifies the entire output distribution, including early stops. [Orbit.record_samples](../checks/SpineOrbit.lean#L10528) combines independent tapes across modes. This construction uses the sign gate at zero drive during calibration, with fresh trials at each visited node. The later weak drive tests the inferred array. The protocol specifies how to prepare the trials and react to them. How one closed system supplies the fresh trials and pays for clearing its records remains open.

### How much memory does the calibration need to clear?

The horizon test uses the inferred frequencies. [Orbit.choices_recover](../checks/SpineOrbit.lean#L10672) shows that one upper, lower or stop symbol per mode per round suffices to reconstruct them from the public schedule. This compresses the result, while many distinct raw histories can give that same result.

[Orbit.record_floor](../checks/SpineOrbit.lean#L10600) counts only the first batch. For a mode with extra length k the initial tie probability is (5/9)^(k+2), strictly between zero and one. Let H be the sum of those binary entropies in nats. In j positive rounds the first batch contains m = (j+1)8^(j+1) trials per mode. Keeping the decision table for n modes saves at most nj log 3 nats. The clearing budget is therefore at least kT times (mH − nj log 3).

[Orbit.choices_reset](../checks/SpineOrbit.lean#L10678) proves divergence for any nonempty fixed array as the search depth grows. [Orbit.copy_defers](../checks/SpineOrbit.lean#L10690) shows the other extreme. A complete copy allows free conditional clearing, then clearing the copy without further side information costs the full tape entropy times kT.

This bound applies when the protocol materializes and clears the raw tapes. It does not bound every frequency estimator or a reversible implementation with access to the original source. Calibration costs are separate from the later horizon heat measurement.

### Can the controller restore its working memory?

Yes, if it keeps access to a prepared source. Allocate a binary tree for each mode, with an independent gate batch at each potential query. The root batch decides which subtree to read or whether to stop. [Orbit.visit_law](../checks/SpineOrbit.lean#L10833) recovers the full adaptive tape distribution, including early stops, without drawing more randomness during the run.

The controller writes the selected history to scratch, copies its decisions to the output, then undoes the scratch write. [Orbit.compute_reverse](../checks/SpineOrbit.lean#L10857) proves this permutation is its own inverse. [Orbit.compute_clean](../checks/SpineOrbit.lean#L10862) proves that the source and scratch return unchanged on ready inputs. [Orbit.controller_horizon](../checks/SpineOrbit.lean#L10910) uses the decisions alone to recover the estimates for the conditional horizon test.

There is a resource tradeoff. Each mode needs a batch at each of 2ʲ − 1 potential nodes for j rounds in this construction. [Orbit.source_floor](../checks/SpineOrbit.lean#L10902) locates at least the first batch entropy in the source. [Orbit.reuse_correlated](../checks/SpineOrbit.lean#L10929) rules out counting two reads of that same source as independent raw histories. The permutation establishes logical reversibility. Its energy cost, physical preparation and a mechanism for refreshing the source remain open.

### Does a reversible supply pick a direction of time?

Load a ring of r slots with independent copies of the prepared source. Read slot zero and rotate one step between reads. [Orbit.cycle_records](../checks/SpineOrbit.lean#L11008) proves that the first r raw histories have the independent product law in either direction. The two directions therefore agree on every statistic of that block. [Orbit.supply_period](../checks/SpineOrbit.lean#L10968) returns the ring to its initial state after r steps. The next circuit repeats the first.

[Orbit.independent_budget](../checks/SpineOrbit.lean#L11017) requires at least rH nats of initial entropy for any deterministic generator of r independent histories with single-history entropy H. [Orbit.sharp_budget](../checks/SpineOrbit.lean#L11026) attains equality by storing the histories directly. The controller trees can require more space. These are statements about the initial distribution, independent of any later clearing charge.

[Orbit.record_separation](../checks/SpineOrbit.lean#L11112) gives a test for a fixed finite source with N possible initial states. Ask whether the observed block belongs to the set of blocks the generator can produce. The answer is always yes for the generator. For m independent histories its probability is at most N times the largest single-history probability raised to m. This tends to zero. The test allows the generator to change its rule with m and requires knowledge of its possible outputs. It says nothing about whether an observer limited to a few statistics can implement the test.

### Can feedback identify which way the ring moves?

[Orbit.direction_iff](../checks/SpineOrbit.lean#L11249) gives an exact criterion for this experiment. Reflect the ring about the read head and leave controller memory fixed. Every program and every test of its visible history gives the same probabilities for both directions exactly when this reflection preserves the joint starting distribution.

The controller can read its memory and current slot, change both, then choose a stride including zero. The same program runs in both experiments. [Orbit.feedback_bound](../checks/SpineOrbit.lean#L11189) bounds the difference in test probabilities by the total variation distance between the initial distribution and its reflection. [Orbit.direction_optimal](../checks/SpineOrbit.lean#L11237) attains that bound with a passive circuit. The observer sees the full initial memory and ring through the trace and compares the probabilities of the two candidate starting configurations.

[Orbit.calibration_direction](../checks/SpineOrbit.lean#L11350) compares two preparations of the oscillator calibration records. Independent memory gives no directional signal. Copy slot one into memory instead, keeping the memory distribution and the ring distribution separately unchanged. Compare the next slot with that copy. The match is certain in one direction. In the other, [Orbit.reference_gap](../checks/SpineOrbit.lean#L11325) gives the independent match probability, the sum of squared record probabilities. The difference is strictly positive when the two neighbours are distinct and the record distribution has positive entropy.

The reference already singles out one side. Reversing the direction of travel here keeps the update program fixed. This experiment does not reverse every microscopic operation or explain how a time orientation first appears.

### Can an invertible contact generate the reference?

[Orbit.contact_law](../checks/SpineOrbit.lean#L11419) starts from blank memory and independent ring slots. The ring moves one position, the contact interchanges the blank and the encountered symbol in memory, then the ring moves one more position. After this step the memory matches the slot just passed. The inverse operation from the same ready state writes the opposite neighbour. Applying the inverse to the actual forward endpoint restores the complete starting state.

[Orbit.contact_reverse](../checks/SpineOrbit.lean#L11392) reverses the complete permutation, including its memory operation. [Orbit.local_balance](../checks/SpineOrbit.lean#L11444) proves that the history of memory and the slot at the head has the same distribution in both experiments, even for a test of the whole infinite trace. [Orbit.oriented_probe](../checks/SpineOrbit.lean#L11460) gives an observer who checks a fixed side an advantage after one step. The observer supplies the spatial reference. The blank supplies a special initial condition.

[Orbit.calibration_inverse](../checks/SpineOrbit.lean#L11496) applies both results to the raw oscillator records. [Orbit.contact_price](../checks/SpineOrbit.lean#L11475) gives the minimum heat budget in the conditional clearing model. With the matching neighbour available it is zero. With no side information it is kT times the entropy of one record. The result distinguishes generating a correlation from selecting a universal direction of time. It assigns no mechanical cost to running the permutation.

### Does the memory have to start blank?

The contact still designates one symbol as the blank, but the memory can start with any independent distribution μ. [Orbit.supported_blind](../checks/SpineOrbit.lean#L11665) gives a test for a ring with positive record entropy and distinct neighbours. A follow-up scan can distinguish opposite travel directions exactly when some attainable record x has μ(x) different from μ(blank). If every symbol is attainable, only uniform memory is blind. Bias confined to unused symbols can be irrelevant.

[Orbit.mixed_info](../checks/SpineOrbit.lean#L11546) gives the resource accounting. The contact preserves joint entropy and the ring distribution. The increase in memory entropy therefore equals the mutual information I created between memory and ring. [Orbit.mixed_clear](../checks/SpineOrbit.lean#L11635) puts the threshold for clearing to a definite blank at kT H(μ) with the ring and kT [H(μ) + I] without it. [Orbit.direction_surcharge](../checks/SpineOrbit.lean#L11693) proves that the difference is positive exactly when a follow-up scan can distinguish direction. [Orbit.noisy_calibration](../checks/SpineOrbit.lean#L11708) applies the test to the actual oscillator records, including searches that stop early.

There are two experiments here. A follow-up scan starts from the same **post-contact** state and compares two directions of travel. [Orbit.mixed_local_balance](../checks/SpineOrbit.lean#L11727) instead starts both runs from the same **pre-contact** preparation and inverts the entire dynamics in one run. Even with noisy memory, all tests of memory and the current slot throughout these two runs agree in probability.

### Does direction become clearer as memory entropy grows?

[Orbit.gate_peak](../checks/SpineOrbit.lean#L11980) gives a counterexample. Prepare 2m independent binary readings of the first oscillator calibration gate, with m greater than one. Begin with a false memory bit. Each interaction advances two slots and flips the memory if the intermediate reading is true. After the first contact a comparison with a particular neighbour distinguishes the travel directions. After m contacts the ring has made one circuit and the memory holds the parity of all m odd slots. Reflection preserves that parity. Every follow-up program in the direction test is now blind.

[Orbit.memory_bias](../checks/SpineOrbit.lean#L11848) gives the probability of true after t contacts on distinct sites as [1 − (1 − 2p)ᵗ]/2, where p is the probability of a true gate reading. For this gate p = (5/9)^(k+2), strictly between zero and one half. [Orbit.gate_walk](../checks/SpineOrbit.lean#L11912) proves strict entropy growth through the first circuit. [Orbit.memory_reflection](../checks/SpineOrbit.lean#L11931) shows that the second circuit retraces the same distributions. The full device then returns to its starting state.

[Orbit.walk_price](../checks/SpineOrbit.lean#L11949) separates the cost of clearing the memory in isolation from the cost with access to the ring. The former peaks just as the directional signal disappears. The latter has zero threshold throughout because the ring and step count determine the bit. These are hypothetical clearing budgets at each step. The device does not dissipate those amounts merely by following the permutation.

### Can an extra record outlast the first recurrence?

[Orbit.gate_latch](../checks/SpineOrbit.lean#L12176) adds one saved bit and a cyclic phase with L positions to the binary contact model. The same reversible update runs at every step. The phase controls writes on departure from zero and on return to zero. Starting at phase zero with both bits false, the first write stores the first contact. The running bit continues to accumulate parity.

Choose L to be a multiple of the original two-circuit return time 2m. At every completed circuit strictly before L, [Orbit.saved_gap](../checks/SpineOrbit.lean#L12108) gives the original comparison advantage against the opposite neighbour. For L greater than 2m this includes the point when the original device has returned to its entire starting state. The extra bit retains information about that history. [Orbit.saved_price](../checks/SpineOrbit.lean#L12115) accounts for clearing this bit with and without the matching slot.

At L the second write leaves the parity of the two opposite neighbours. [Orbit.saved_closed](../checks/SpineOrbit.lean#L12126) shows that this record no longer distinguishes the directions. At 2L the whole enlarged device returns. A longer guaranteed interval uses a longer phase cycle and a prepared phase. [Orbit.latch_balance](../checks/SpineOrbit.lean#L12152) shows that the local histories of both bits and the current slot remain statistically symmetric under full reversal when the phase and labelled neighbours are hidden.

### How much does the starting phase matter?

[Orbit.phase_contrast](../checks/SpineOrbit.lean#L12396) compares the same gate records and the same reversible update under two phase preparations. An observer can scan the saved bit and the ring. At the first step, [Orbit.phase_first](../checks/SpineOrbit.lean#L12347) gives a nonzero directional signal even with uniformly random phase. Two of L initial phases permit a write, so this signal is 2/L times the mismatch probability of two independent readings.

At the original device’s return after 2m steps the two preparations separate, provided L exceeds 2m. Phase zero retains directional information. [Orbit.random_phase](../checks/SpineOrbit.lean#L12313) proves that the uniform preparation leaves every scan blind at that return and at every completed ring circuit. The observer has no access to the phase or the running bit. This is an ensemble statement about the available records.

More generally, [Orbit.phase_bound](../checks/SpineOrbit.lean#L12274) pairs starting phase c with −(c+t) modulo L after t steps. At a completed circuit the difference in test probabilities cannot exceed the total variation distance between these two phase laws. [Orbit.phase_reset](../checks/SpineOrbit.lean#L12331) prices one way to prepare the timing reference. Resetting a uniformly distributed phase to zero without side information has minimum heat budget kT log L. That price applies to the specified reset. It is not a per-step charge or a lower bound for every preparation that conveys some directional information.

### Can two uniform phases retain a timing reference?

[Orbit.pair_contrast](../checks/SpineOrbit.lean#L12574) compares independent phases with exactly aligned phases. Each register separately looks uniform in both experiments. A common controlled rotation translates both by the same amount, leaving their difference intact. [Orbit.pair_average](../checks/SpineOrbit.lean#L12496) gives the same reduced quantum channel for every input in both experiments. [Orbit.pair_preserved](../checks/SpineOrbit.lean#L12515) recovers the full joint phase distribution from the phase readout.

Use the phase difference to initialize the reversible memory controller. At the original ring recurrence an independent pair leaves the scans blind, while an aligned pair retains a signal when the phase cycle is longer than the return time. The channel alone therefore cannot predict retention. This model connects the experiments through a readout of the phase difference. The calibration ring is prepared separately.

Where does alignment come from? Start with independent uniform phases x and y and independent auxiliary memory a. The reversible exchange sends (x, y, a) to (x, x+a, y−x) modulo L. A blank auxiliary gives exact alignment. The former difference moves into the auxiliary. [Orbit.phase_resource](../checks/SpineOrbit.lean#L12595) proves that any such finite reversible preparation must increase auxiliary entropy by at least the mutual information created between the phases. [Orbit.pair_resource](../checks/SpineOrbit.lean#L12613) attains equality. For exact alignment the increase is log L nats. [Orbit.exchange_bill](../checks/SpineOrbit.lean#L12551) prices a subsequent reset of the outgoing auxiliary. The exchange itself has no assigned mechanical cost.

### Does the horizon area determine directional retention?

[Orbit.pair_contrast_field](../checks/SpineOrbit.lean#L12820) gives a negative answer within this model. Use one pair of phase registers throughout each horizon history. At each step a system unitary precedes a controlled translation of both registers by the same amount. The size of each register is a multiple of the product of the numbers of distinct labels used through the end of that history.

[Orbit.pair_system](../checks/SpineOrbit.lean#L12710) and [Orbit.pair_information](../checks/SpineOrbit.lean#L12740) recover the original reduced system dynamics and the mutual information between the system and its registers. [Orbit.pair_register](../checks/SpineOrbit.lean#L12724) keeps the entire two-register marginal fixed. Consequently the change in system–pair mutual information agrees with the history entropy change throughout the protected interval. Under the existing geometry and NoGap equalities, [Orbit.pair_field](../checks/SpineOrbit.lean#L12785) makes the area test for that change equivalent to the field equation for every initial relative phase law.

Use the final phase difference to initialize the separate binary contact experiment. When the register size exceeds the original device’s return time, exact alignment preserves a directional signal there and independent uniform phases give blindness. The area test cannot distinguish those preparations. This comparison uses the same quantum history and a separately prepared contact ring. It supplies neither the initial phase correlation nor the geometry.

### Can the phase pair itself supply the binary ring?

[Orbit.readout_field](../checks/SpineOrbit.lean#L13008) removes the separately sampled ring in the preceding experiment. Read the two phase registers at the end of the quantum history. Their difference initializes the timing reference. The first register provides a uniform value independent of that difference. [Orbit.scan_law](../checks/SpineOrbit.lean#L12958) shows that one deterministic map of this pair gives exactly the distribution used in the memory test, for every starting relative phase law.

For gate setting k the true probability is (5/9)^(k+2). Split the uniform value into r coordinates of size 9^(k+2) and a possible unused factor. On each coordinate return true for the first 5^(k+2) values. [Orbit.supply_size](../checks/SpineOrbit.lean#L12937) proves this is possible exactly when 9^((k+2)r) divides the register size. [Orbit.pair_required](../checks/SpineOrbit.lean#L12971) shows why a general deterministic decoder cannot improve that bound for aligned phases. The probability of the all-true word already has this denominator in lowest terms.

The field equivalence constructs a register size satisfying the history schedule, the denominator and the timing requirement together. The same decoder works for independent and aligned phases. The initial phase law supplies the randomness, and the decoder implements a chosen probability rule. The construction reproduces the binary statistics without deriving the rule, the phase preparation or the geometry from common dynamics. Repeated reads of one unchanged pair do not provide fresh independent rings.

### Can the same phase readout supply the thermal gate?

[Orbit.word_field](../checks/SpineOrbit.lean#L13199) connects two uses of the same decoded data. [Orbit.end_reservoir](../checks/SpineOrbit.lean#L13166) recovers independent pairs of thermal words from the first register at the end of the history. Comparing the words for equality gives the memory readings. Feeding one pair to a gate with an independent qubit gives exact dephasing by [Orbit.word_dephase](../checks/SpineOrbit.lean#L13182). The equality test alone does not set the gate angle.

[Orbit.words_fit](../checks/SpineOrbit.lean#L13147) shows why the richer output fits. For r pairs of length k + 2, the uniform phase register size must be divisible by 9 raised to the power r(k + 2), exactly the requirement for the comparison bits. This construction uses the randomness of the prepared phase. It leaves the physical preparation, choice of decoder and origin of the geometry open.

### Can the memory comparison tell us when dephasing occurred?

[Orbit.word_quarter](../checks/SpineOrbit.lean#L13326) uses the same decoded word pair and equality bit as the memory ring. A fixed quarter turn suffices at every depth. For a tie, the input qubit survives unchanged. For unequal words, the two orders have equal probability and their phases cancel. Keeping only the comparison gives exact dephasing on that branch. The Lean equations weight each output by its branch probability.

[Orbit.swap_cancel](../checks/SpineOrbit.lean#L13235) shows that pairwise cancellation requires zero cosine in this gate family. This restricts the angle up to multiples of a half turn. It leaves the origin of the interaction open. Ignoring the flag retains a fraction (5/9)ⁿ of the coherence for decoded words of length n. [Orbit.quarter_limit](../checks/SpineOrbit.lean#L13319) proves convergence for every fixed positive thermal bias as the words grow. The limit concerns a family of prepared inputs and does not establish a direction of time.

### Is the comparison bit the whole thermodynamic record?

[Orbit.comparison_shortfall](../checks/SpineOrbit.lean#L13428) gives an exact test. If the qubit has coherence in the measurement basis, then at every sufficiently large depth there is a budget that clears the comparison alone below kT times the mutual information between the qubit and the full reservoir. Conversely this eventual shortfall implies initial coherence.

The comparison becomes predictable as ties become rare, so its standalone clearing threshold tends to zero. Meanwhile [Orbit.quarter_account](../checks/SpineOrbit.lean#L13352) identifies the mutual information with the entropy gained by the qubit. [Orbit.quarter_information](../checks/SpineOrbit.lean#L13389) shows that this gain approaches the full pinching gain. The reservoir marginal stays unchanged throughout each interaction.

The bit reports which branch occurred. Charging only for its erasure cannot account for all correlations with the words. The reset task leaves out the rest of the reservoir, and a clearing threshold does not specify actual exported heat.

### Does the field limit select a frequency?

[Orbit.quarter_field](../checks/SpineOrbit.lean#L13556) uses one fixed quarter turn for every mode. Contact depth and reservoir word length may grow at independent rates as the drive vanishes. The qubit energy reading is exact at finite size. The scaled mutual information approaches the same response as the excess reset cost in thermal units. This gives the conditional field equivalence without tuning the gate to the bias. The spacetime horizon field, temperature match, calibration and crossing flux remain inputs.

[Orbit.quarter_fit](../checks/SpineOrbit.lean#L13595) isolates a limitation of the two scalar readings. At any bias q between zero and one, a suitable coupling gives any prescribed positive common limit for information and energy in thermal units. That fit cannot determine q if the coupling is unknown. This does not imply that different spectra give identical data under fixed couplings.

[Orbit.finite_comparison](../checks/SpineOrbit.lean#L13617) gives another way to distinguish modes. At known positive word length the exact tie probability identifies q, even though it vanishes in the limit. Inferring an absolute frequency also needs the thermal scale. Identifying a bias from data leaves open why dynamics select it.

### Can one growing output pair reveal the frequency?

[Orbit.output_comparisons](../checks/SpineOrbit.lean#L13666) compares the two bits at each position in a single pair of output words. The resulting bits are independent with the same match probability c. A whole-word tie gets rare as the words grow, while the fraction of matching positions estimates c. [Orbit.recover_collision](../checks/SpineOrbit.lean#L13683) recovers the bias as (1 − √(2c − 1))/(1 + √(2c − 1)).

[Orbit.output_risk](../checks/SpineOrbit.lean#L13707) bounds the probability of a frequency error beyond a fixed tolerance by a mode-dependent constant divided by word length. The bound holds for every drive and contact depth. The estimator uses Lean’s total square root and logarithm at out-of-range empirical values. The proof controls errors by restricting to a neighbourhood of the true probability with high probability.

[Orbit.read_rate_field](../checks/SpineOrbit.lean#L13788) uses the unique limiting rates as energy weights. It assumes access to each labelled output and a known thermal scale. It does not substitute noisy finite samples into the field equation or explain why the initial reservoir has its bias.

### Can the energy test use the finite frequency estimates directly?

[Orbit.noisy_field](../checks/SpineOrbit.lean#L13959) substitutes the frequency estimated from each output pair into the energy sum at every nonzero drive. [Orbit.noisy_flux_iff](../checks/SpineOrbit.lean#L13939) and [Orbit.noisy_test_iff](../checks/SpineOrbit.lean#L13946) show that the resulting flux and calibration tests converge in probability to their targets exactly when the corresponding tests with known frequencies converge.

The population change divided by the squared drive already has a finite limit for each mode. Consequently frequency errors multiply bounded responses near zero drive. The estimator can converge slowly. No relative growth rate between reservoir word length and contact depth is required.

This result isolates uncertainty in the frequencies. The population probabilities and quantum mutual information are exact model quantities. Sampling the populations would introduce a separate error before division by the squared drive. The horizon geometry, temperature match and limiting calibration and flux conditions remain assumptions.

### Can the field tests use qubit counts as well as sampled frequencies?

[Orbit.counted_field](../checks/SpineOrbit.lean#L14188) takes N independent qubit readings at drive t and another N at zero drive for each labelled mode. A separate pair of reservoir words supplies the frequency estimate. Divide the difference of the excited fractions by t². For energy, multiply by the estimated energy gap. For entropy, multiply by log((1 − p)/p) using the observed reference fraction p. The two estimates share the population data. Lean’s total division and logarithm assign zero slope at p = 0 or 1.

[Orbit.count_error](../checks/SpineOrbit.lean#L13987) gives a sufficient sampling schedule. The variance bound for either fraction is 1/(4N), so after division by t² the error bound requires N t⁴ to grow without bound. Halving the drive calls for sixteen times as many shots just to keep that bound fixed. This proof makes no optimality claim.

[Orbit.count_transfer](../checks/SpineOrbit.lean#L14177) identifies the limiting entropy estimate with the scaled mutual information response. This is a limit in probability under the stated preparation and independent sampling laws. The theorem still assumes the geometry, temperature match and limiting calibration and flux tests. It does not derive a field equation from a single finite data set.

### How much stress information can the counts determine?

[Orbit.count_balance](../checks/SpineOrbit.lean#L14238) derives calibration at the oscillator array temperature from the energy and entropy limits. [Orbit.count_einstein](../checks/SpineOrbit.lean#L14293) uses differential geometry directly. Its source test fits energy to κ c times the null contraction of stress. Its curvature test fits information to η c times the null contraction of Ricci curvature. For a conserved symmetric source passing the first test, the second is equivalent to Einstein’s equation with a cosmological constant. This route needs no separate heat, area, bath or horizon temperature data.

[Orbit.source_family](../checks/SpineOrbit.lean#L14386) classifies the possible sources when the curvature test holds. Divide trace-reversed Ricci curvature by the gravitational coupling to obtain one conserved fit. Every other symmetric conserved fit differs by a constant times the metric. Null directions hide the metric term. Conservation and connectedness make its coefficient constant across the region. The converse uses the explicit assumption that constant scalar fields have zero derivative.

This calculation supplies a consistency test for a proposed geometry. It still uses a Ricci tensor, a null frame, differential operators with geometric identities, shared normalizations and the thermal frequency law. It leaves the origin of geometry and the value of the constant open.

### Do the counts select a geometry and a direction of time?

[Orbit.metric_counts](../checks/SpineOrbit.lean#L14503) reconstructs each metric entry at a fixed point in the four-dimensional conformal time model. Suppose the limiting information response on a finite set of null directions is p times the squared time component, with p positive. Normalize the conformal factor to one at the origin and require a clock capable of arbitrarily many registrations toward increasing coordinate time s. The selected metric is Minkowski multiplied by exp(2as), where a = √(p/(2ηc)). Replacing p by the reference ray count estimate gives convergence in probability.

[Orbit.count_reversal](../checks/SpineOrbit.lean#L14520) separates the focusing law from the clock condition. The reversed profile passes the same focusing test. It cannot sustain arbitrarily many registrations in the chosen forward direction. The test alone leaves the orientation open.

[Orbit.counted_triad](../checks/SpineOrbit.lean#L14532) verifies these conditions for the three spatial modes and connects the reconstructed metric to the existing Einstein solution with zero cosmological constant. This is a result within a specified metric family. The construction assumes the null frame, the focusing relation, the normalizations and the choice of clock direction.

### Can two locations replace the assumption of an endless clock?

[Orbit.two_point_metric](../checks/SpineOrbit.lean#L14668) uses an independent batch of counts at the origin and at one known coordinate time s > 0. For a normalized conformal profile f, the reference response is p and the second response is p exp(−2f(s)). Their ratio gives the squared wave at s. [Orbit.wave_interpolate](../checks/SpineOrbit.lean#L14588) recovers its value at any fixed time using the focusing equation. The resulting metric estimator converges entry by entry in probability, including for profiles with no endless clock.

[Orbit.reversal_level](../checks/SpineOrbit.lean#L14625) shows when the second setting distinguishes a profile from its reversal. Their limiting responses coincide exactly when the initial slope vanishes. In that case [Orbit.level_unique](../checks/SpineOrbit.lean#L14612) implies the profile itself is reversal symmetric. This test detects an existing asymmetry and leaves its origin open.

The estimator uses only the count summaries, coordinate labels and fixed scales. The observation model assumes the local probe couples through the unknown conformal factor. Two locations still require growing sample sizes, and the initial directional scan and focusing law remain premises.

### Can the currents supply the probe without a metric input?

[Orbit.load_geometry](../checks/SpineOrbit.lean#L14817) starts from the currents. On a reference spatial axis let L be the sum of squared currents divided by their respective energy weights. The proposed drive is the square root of 1 + (L(t) − L(0))/g, with positive coupling g. Each current changes in proportion to this drive. [Orbit.load_profile](../checks/SpineOrbit.lean#L14744) proves that the drive is smooth and generates the normalized conformal profile through its negative logarithm.

The count experiment uses this drive at the second location. The estimate converges to each fixed metric entry. The second limiting reading distinguishes reversal exactly when the initial visible current is nonzero. Its square also enters the cosmological term in the model field equation. This identifies the initial asymmetry that the model uses.

The calculation sets the entropy density to 1/(2cgT) with T the array temperature. It assumes the spatial response, aligned initial currents, positivity throughout the run, the current law and the existing stress prescription. [Orbit.frame_load](../checks/SpineOrbit.lean#L14790) gives the converse for normalized frame solutions. This is a reformulation of the coupling within the conformal model. It leaves the physical origin of that coupling open.

### Which initial currents give a global solution?

[Orbit.load_exists](../checks/SpineOrbit.lean#L14878) and [Orbit.load_unique](../checks/SpineOrbit.lean#L14910) classify the autonomous current law with an active spatial response. Write a for the positive clock rate and j for the initial visible current on the reference axis. The projected initial current matrix must equal j times the spatial frame and |j| must be at most a. These conditions suffice. Specifying all initial currents fixes the solution, including any components hidden from that projection.

The assigned cosmological term is 3(j² − a²). [Orbit.load_interval_field](../checks/SpineOrbit.lean#L15000) realizes every value in [−3a², 0]. At the lower endpoint the initial visible current vanishes and the geometry is symmetric under reversal. In the interior the second probe detects reversal but neither direction supports unlimited registrations. At zero exactly one direction does, with the sign of j choosing which direction.

The range belongs to global solutions with the specified stress prescription. A constant metric term can be moved between stress and the cosmological term as in [Orbit.metric_shift](../checks/SpineOrbit.lean#L3635). The count data alone do not fix that convention.

### Can hidden currents alone select a visible direction?

[Orbit.hidden_threshold](../checks/SpineOrbit.lean#L15160) separates the three visible axes from the number n of internal modes. In this active spatial model the projection has rank three. A current history can differ from its reversal while the count laws agree exactly when n exceeds three. The extra freedom is internal.

[Orbit.count_identifies_current](../checks/SpineOrbit.lean#L15059) uses equality of probability laws at all sufficiently weak nonzero drives for one positive probe location. This determines the initial visible current. [Orbit.current_reversal_iff](../checks/SpineOrbit.lean#L15099) tests the entire trajectory instead. It requires every initial current to vanish for reversal symmetry.

[Orbit.hidden_reversal](../checks/SpineOrbit.lean#L15124) constructs a stronger example for n greater than three. The initial load on the reference axis can take any positive value. Reversal changes the underlying currents while preserving the full count distribution at every probe location, drive, depth and sample size. The result concerns this readout and this current law. It leaves open whether another interaction transfers hidden directionality to a durable record.

### Can an interaction record what the count measurements miss?

[Orbit.hidden_channel](../checks/SpineOrbit.lean#L15324) takes two reversed histories that give identical count distributions. A second interaction reads the instantaneous currents and subtracts the collective component. [Orbit.residual_fixed](../checks/SpineOrbit.lean#L15197) shows that the remainder stays constant. A nonzero component has opposite signs on the two histories. The sign controls a reversible bit flip on a blank register.

Copies written at arbitrary times agree. Given the reference polarity, a majority vote recovers the orientation after fewer than half the copies change. The intact copies carry one shared random bit. [Orbit.polarity_price](../checks/SpineOrbit.lean#L15289) gives the standalone clearing threshold kT H for a nonempty word, where H is the entropy of the orientation choice. Retaining access to the sign reduces that threshold to zero.

This is an added readout with access to the microscopic currents. The sign is already present in the initial conditions. The calculation does not model the physical cost of the detector, maintenance against noise or the selection of an initial direction.

### Can a hidden record steer the next current state?

[Orbit.polarity_feedback](../checks/SpineOrbit.lean#L15403) starts with two opposite orientations that give identical count measurements. A separate sign probe supplies repeated readings. If fewer than half are wrong, the same controller sends either input to the initial state of an expanding solution with an endless clock. The incoming symmetric solution has no such clock in either direction.

[Orbit.control_laws](../checks/SpineOrbit.lean#L15362) shows where the distinction survives. Running the switch again with the same word recovers the input. Each column retains its weighted load. For deterministic words that decode correctly, [Orbit.control_price](../checks/SpineOrbit.lean#L15383) gives the minimum clearing budget kT H of the orientation when the only side information is any finite reading of the outgoing currents. This excludes the cost of operating the probe and switch.

The reflection uses the chosen target. The two solutions give Λ = −3a² and Λ = 0 under the prescribed source. A dynamical account still has to select the target and supply the source change described by [Orbit.offset_required](../checks/SpineOrbit.lean#L4228). This construction alone does not select a cosmic time direction.

### Can one source rule keep Λ fixed across the feedback states?

Yes, within the normalized frame model. Let L be the hidden load of spatial column 1, g its fixed total initial load, T the array temperature, p the response power and α the calibrated gravitational coupling. Add z times the metric to the gate stress. For any chosen Λ, [Orbit.reserve_unique](../checks/SpineOrbit.lean#L15524) forces

    α z(L) = Λ + 3 T p L.

[Orbit.reserve_range](../checks/SpineOrbit.lean#L15498) realizes every L in [0,g] for an isotropic active array with more than three modes. At Λ = 0 the fully visible state needs no correction and the fully hidden state needs α z = 3 T p g. This gives exactly the difference required by [Orbit.offset_required](../checks/SpineOrbit.lean#L4228). Requiring zero correction at L = 0 would select Λ = 0 as an additional boundary condition.

[Orbit.reserve_balance](../checks/SpineOrbit.lean#L15550) shows that the rule works precisely at the assumed total load. At initial load C, [Orbit.reserve_field](../checks/SpineOrbit.lean#L15458) replaces L by L + g − C. The metric term is invisible to null contractions. The calculation determines the correction needed for separate solutions. It leaves open how the currents could produce that stress during a continuous change of state.

### What must the source supply during motion?

[Orbit.exchange_needs_pressure](../checks/SpineOrbit.lean#L15594) gives a limitation of the fixed-load calculation. Every global exchange at nonzero rate reaches an event where even an arbitrary metric multiple fails, for every Λ. The spatial term matters because it changes the null contraction seen in the [area comparison](../checks/SpineOrbit.lean#L4439).

For the lifted array let w be inverse scale, J the visible current in column 1, h the signed hidden reading, C the total load of that column and R = T p the response scale. [Orbit.current_exchange_field](../checks/SpineOrbit.lean#L15679) reconstructs the correction in units that absorb the gravitational coupling. Its metric coefficient uses the earlier reserve formula evaluated at h²/R + g w² − C. Its additional spatial coefficient is

    2 w (J′ − a² w) = −4 a w² h.

[Orbit.pressure_read](../checks/SpineOrbit.lean#L15666) holds even at J = 0. [Orbit.live_field](../checks/SpineOrbit.lean#L15645) and [Orbit.exchange_components](../checks/SpineOrbit.lean#L15567) show that the coefficients are forced within this tensor decomposition. The formula requires the exact derivative, inverse scale and proposed exchange dynamics. It does not derive the exchange interaction or join the earlier two clock histories.

### Which histories admit continuous oscillator exchange?

[Orbit.fit_array](../checks/SpineOrbit.lean#L15760) gives a test on the full weak-drive limit L, without assuming that an exchange trajectory generated it. Take positive smooth L with two unequal levels L(s) and L(t), and known array power P. Form

    w = √(L/P)
    D = w″/w
    q = P (D(s) − D(t)) / (2 (L(t) − L(s))).

Require q > 0 and D + 2 q w² constant throughout the history. In particular, repeated levels must have the same normalized acceleration. For the isotropic active array with more than three modes, this is necessary and sufficient for an exchange realization with positive rate. [Orbit.fit_dynamics](../checks/SpineOrbit.lean#L15713) reconstructs the hidden amplitude (q − D)/(2√q). [Orbit.fit_excludes_free](../checks/SpineOrbit.lean#L15805) rules out nonconstant histories from the earlier free equation.

[Orbit.fit_pair](../checks/SpineOrbit.lean#L15818) makes the recovered rate and cosmological term independent of the chosen unequal levels. [Orbit.fit_field](../checks/SpineOrbit.lean#L15787) gives the corrected field equation with the exchange stress convention and an endless clock in both orientations. The area scale and conformal probe model remain inputs. The test uses an exact curve and its derivatives. Passing it demonstrates compatibility with the proposed interaction and leaves other mechanisms possible.

### Can three noisy readings exclude free motion?

At labels s − d, s and s + d with d positive, take the square root of each gate reading divided by the known positive power. Subtract the average of the two outer estimates from the middle one. The result estimates the midpoint gap in inverse scale.

If each transformed reading has error at most ε and the estimated gap is at least δ + 2ε for positive δ, the true gap is at least δ. [Orbit.noisy_gap](../checks/SpineOrbit.lean#L15862) places w″ below −δ/d² somewhere inside this interval. [Orbit.gap_stress](../checks/SpineOrbit.lean#L15870) excludes the free equation and forces a negative conformal area target there. Under exchange, the spatial coefficient at that point is less than −2w(δ/d² + a²w). [Orbit.bounce_gap](../checks/SpineOrbit.lean#L15973) gives an explicit positive example.

[Orbit.count_gap_test](../checks/SpineOrbit.lean#L15955) uses three independent banks of count measurements. At fixed spacing and threshold δ, the probability of disagreeing with the true gap decision tends to zero in the weak-drive count limit, provided the true gap differs from δ. This supplies no finite confidence level. A positive gap alone cannot identify the interaction, and a negative test cannot establish free motion.

### How many shots suffice for a finite drive test?

[Orbit.finite_peak_test](../checks/SpineOrbit.lean#L16094) uses one quarter probe at three equally spaced settings with common drive b > 0 and common baseline p₀ < 1/2. Check that each angle b w is at most π/2. The exact excited probability is p₀ + (1 − 2p₀) sin²(b w). [Orbit.probe_order](../checks/SpineOrbit.lean#L16072) makes this an increasing reading of inverse scale. The earlier weak-drive test uses a different estimator.

Choose a threshold δ > 0 and risk α between zero and one before sampling. Take m = ⌈3/(α δ²)⌉ independent shots per setting. Flag if the middle excited fraction exceeds the larger outer fraction by more than δ. Under the product sampling model, the probability of either of these errors is at most α.

- Flagging when the conclusion fails. The conclusion excludes free flow, locates a negative conformal area target inside the interval and forces negative spatial correction there under exchange.
- Missing a peak whose true middle probability exceeds both outer probabilities by at least 2δ.

For δ = 0.05 and α = 0.05 this gives 24,000 shots per setting, 72,000 total. [Orbit.bounce_population](../checks/SpineOrbit.lean#L16125) gives the centered bounce gap as (1 − 2p₀) times the difference between sin²(b) and sin²(b/cosh(ad)). Half that gap is a possible design threshold for a specified bounce. The variance bound is sufficient and can be conservative. It covers sampling error for a single prespecified test. Calibration errors, angle ambiguity and searches across intervals need separate treatment.

### Can the same probe distinguish two families without knowing the trajectory?

[Orbit.thermal_window](../checks/SpineOrbit.lean#L16285) uses three fixed settings −d, 0, d. Choose a cap A on the positive free rate and a positive floor a on the centered bounce rate. The drive is b = π/(4 cosh(A d)). For every normalized free profile the outer inverse scales sum to twice the hyperbolic cosine of its rate times d, independently of the initial slope. [Orbit.free_window](../checks/SpineOrbit.lean#L16169) keeps both angles in range. Centered bounces have inverse scale at most one.

With geometric initial ladder ratio q in (0,1), set p₀ = q/(1+q). Use half the predicted bounce gap at the floor rate as threshold δ.

    δ = (1 − 2p₀) (sin²(b) − sin²(b/cosh(a d))) / 2

[Orbit.window_test](../checks/SpineOrbit.lean#L16255) bounds each family’s error probability by α using ⌈3/(α δ²)⌉ independent shots per setting. For example, with q = 1/9, A = a = d = 1 and α = 0.05, numerical evaluation gives b ≈ 0.509, δ ≈ 0.05302 and 21,348 shots per setting. Use the formula before rounding.

The center, rate bounds and preparation are design inputs. [Orbit.thermal_ready](../checks/SpineOrbit.lean#L16194) gives eventual cooling for a general initial ladder, without a preparation budget or an exact baseline at finite depth. Other trajectories and unknown center searches are outside this comparison.

### What does the peak score forget about time?

[Orbit.peak_blind](../checks/SpineOrbit.lean#L16387) works for every profile. Reversing the trajectory exchanges the two outer batches. The peak score uses their maximum and the middle reading, so every event defined by that score has exactly the same probability after reversal, for every batch size.

For a bounce displaced by u, [Orbit.moved_law](../checks/SpineOrbit.lean#L16317) keeps the same exchange dynamics and [Orbit.moved_reverse](../checks/SpineOrbit.lean#L16380) sends u to −u. At settings −d, 0, d, [Orbit.moved_peak](../checks/SpineOrbit.lean#L16349) puts the true middle population strictly above both neighbors exactly when |u| < d/2. At equality it ties one neighbor. This criterion concerns the sign of the true score. A positive detection threshold still requires a margin.

Keep the ordered outer fractions instead and subtract the left from the right. For u ≠ 0, the true difference Δ has the sign of u. [Orbit.ordered_center](../checks/SpineOrbit.lean#L16424) bounds the chance of a wrong sign or tie by 2/(m |Δ|²) for m independent shots at each setting. The bound can exceed one for small differences. The order of the readings provides an external reference. This locates the center relative to that reference and leaves the origin of time orientation open.

### Can two oscillators serve as references for each other?

Use paired settings for two shifted bounces. Multiply their signed outer differences. Swapping the two settings in both records leaves this product unchanged, so the shared pairing suffices without calling either setting earlier. Reversing one record negates the product. [Orbit.relative_write](../checks/SpineOrbit.lean#L16584) writes the positive sign into a blank bit by XOR and undoes the write if the samples are retained.

For nonzero center displacements u and v, a positive product estimates that they lie on the same side. With m shots per setting and true outer differences Δ₁ and Δ₂, [Orbit.relative_error](../checks/SpineOrbit.lean#L16503) bounds the chance of a wrong sign or tie by 2/(m Δ₁²) + 2/(m Δ₂²). The channels may be correlated if their individual sampling laws hold.

For independent channels, [Orbit.relative_no_choice](../checks/SpineOrbit.lean#L16595) gives exactly one-half success with equal prior probabilities for any binary decision invariant under a common swap, even with arbitrarily many shots. [Orbit.oriented_law](../checks/SpineOrbit.lean#L16530) realizes reversal by exchanging the stored batches. If an independent selector bit controls this operation, [Orbit.orientation_price](../checks/SpineOrbit.lean#L16544) gives a clearing threshold of kT times its entropy with any invariant finite record retained. The relative bit is one example. This prices the selector alone. The shared pairing and the selector are inputs, and the model leaves the origin of a common time direction open.

### How much direction information must a network retain?

Give each oscillator a sign for which side of the common center its bounce lies on. Each edge stores agreement or disagreement. An anchor also retains its own sign. [Orbit.record_components](../checks/SpineOrbit.lean#L16619) shows exactly what this forgets. Flipping all signs in any connected group without an anchor leaves every record unchanged. [Orbit.anchors_iff](../checks/SpineOrbit.lean#L16652) shows that one anchor anywhere in each connected group suffices for exact recovery. Additional internal comparisons cannot replace that sign.

[Orbit.network_risk](../checks/SpineOrbit.lean#L16722) uses the same three batches at a node for all its incident edges. With exact anchors and m independent shots at each setting within a node, the reconstruction error probability is at most the sum over nodes of 2/(m |Δᵢ|²), where Δᵢ is the true difference between the two outer populations. Each displacement must be nonzero. The bound allows correlations between nodes and can exceed one. The decoder uses an abstract inverse on consistent records.

For exact comparisons with every sign assignment possible, [Orbit.anchor_reset](../checks/SpineOrbit.lean#L16705) gives the same coverage criterion for clearing the signs at zero heat budget while retaining the record. [Orbit.component_price](../checks/SpineOrbit.lean#L16784) gives the threshold kT log 2 for a fair flip of one unanchored component with all other variation fixed. These statements price clearing the original signs. They leave the cost of obtaining, maintaining and eventually clearing the anchors open.

### Can an initial imbalance become a shared sign without a designated leader?

Each node compares its sign with its neighbors. It toggles a memory flag if more than half disagree, then flips its sign if the flag is set. [Orbit.align_relative](../checks/SpineOrbit.lean#L16830) needs only agreement records for the decision. [Orbit.align_inverse](../checks/SpineOrbit.lean#L16818) undoes the two operations in reverse order. With blank flags a strict local majority wins. A tie leaves the sign unchanged.

For an odd group with every node comparing against the full group including itself, [Orbit.crowd_align](../checks/SpineOrbit.lean#L16890) gives unanimity after one step. [Orbit.sample_align](../checks/SpineOrbit.lean#L16974) connects the flags to the paired oscillator samples when all measured outer differences have the right sign. This updates stored signs. Physical actuation of the oscillator trajectories remains open.

[Orbit.crowd_fair](../checks/SpineOrbit.lean#L16905) shows that a reversal-symmetric input law selects either sign with equal probability. [Orbit.alignment_no_capture](../checks/SpineOrbit.lean#L16993) shows why the flags matter. Unanimity with blank flags is fixed, so the reversible rule cannot reach that state from any different input. With the visible consensus retained, [Orbit.crowd_price](../checks/SpineOrbit.lean#L16922) prices clearing the flags at kT times the input entropy minus kT log 2. For N independent fair signs the threshold is (N − 1) kT log 2. A shared sign can therefore amplify an initial imbalance while the missing differences survive in memory. Blank memory and the update sequence are supplied, and the rule gives no preferred direction across runs.

### Can the flags switch oscillator currents?

[Orbit.bounce_current](../checks/SpineOrbit.lean#L17170) reads the sign of the displacement of a shifted bounce directly from the first spatial column at zero. This uses simultaneous current data. The earlier finite sample test used observations on both sides of zero.

A marked node keeps the component along a chosen invisible axis and negates its weighted orthogonal complement. [Orbit.pulse_consensus](../checks/SpineOrbit.lean#L17082) aligns the projected signs of an odd fully connected group with nonzero readings and blank flags. Each column keeps its weighted load. [Orbit.board_inverse](../checks/SpineOrbit.lean#L17069) undoes the switch with the flags intact.

[Orbit.bounce_board](../checks/SpineOrbit.lean#L17193) places each output on an exchange solution with the same initial inverse scale and hidden amplitude. All these branches obey the corrected field equation at Λ = 0. They need not share one metric. [Orbit.pulse_corner](../checks/SpineOrbit.lean#L17101) rules out a smooth instantaneous join to the reversed branch at nonzero velocity. A finite interaction would have to account for the change in velocity, its source and its cost.

### Can the oscillator reach the switched state by waiting?

[Orbit.smooth_pulse](../checks/SpineOrbit.lean#L17389) answers for a bounce centered at signed displacement s from the initial reading. The entire reflected array occurs at exactly t = 2s. This lies in the future precisely when the initial visible projection is positive. [Orbit.bounce_array_unique](../checks/SpineOrbit.lean#L17287) excludes alternative exchange trajectories with the same initial scale and currents under the same law.

When s is positive, the solution is smooth through the turn and satisfies the corrected field equation at Λ = 0 throughout. The initial and final weighted loads agree. Between them the [scaled first-column load](../checks/SpineOrbit.lean#L17370) rises to a unique maximum a² at s. This load is a quadratic current observable. Its variation alone gives no heat budget.

[Orbit.bounce_wait](../checks/SpineOrbit.lean#L17431) shows that an unmarked oscillator returns to its exact initial state only at zero delay. Every odd complete majority vote leaves at least one node unmarked. Consequently [Orbit.no_common_wait](../checks/SpineOrbit.lean#L17445) rules out implementing the full switch by waiting for one common positive interval. This obstruction concerns the exact current targets. Agreement of signs alone is a weaker condition.

### Can an active controller complete the switch smoothly?

[Orbit.board_path](../checks/SpineOrbit.lean#L17610) uses the same positive duration T for all nodes. Blend each incoming conformal profile with its selected outgoing profile using a smooth step between T/3 and 2T/3. At T the marked nodes have the reflected currents and the unmarked nodes recover their initial currents. [Orbit.pulse_path](../checks/SpineOrbit.lean#L17587) matches the two branches exactly outside the interval. This construction prescribes the path using each initial bounce displacement and its flag.

With inverse scale w, velocity v and hidden amplitude h = aw², [Orbit.drive_array](../checks/SpineOrbit.lean#L17537) adds the force F = w″ − a²w + 2awh to the visible equation. Let K = v² + h² − a²w². [Orbit.drive_field](../checks/SpineOrbit.lean#L17504) supplies an additional metric coefficient −3K and spatial coefficient 2wF in units absorbing the gravitational coupling. Both vanish outside the interval. Each profile separately satisfies the corrected field equation at Λ = 0.

[Orbit.board_needs_drive](../checks/SpineOrbit.lean#L17650) requires a nonzero F somewhere. Yet [Orbit.pulse_work](../checks/SpineOrbit.lean#L17636) gives zero integral of 2vF for each node because the balance returns to zero. This signed cancellation leaves controller energy, heat and memory reset costs undetermined. The profile construction has no force cap. A physical interaction would still need to generate the schedule and stress, and a common duration does not establish a common metric.

### How fast can a controller switch with bounded force?

Let J be the initial projected current, a the exchange rate, T the transition duration and M a bound on the magnitude of the extra force. [Orbit.current_duration](../checks/SpineOrbit.lean#L17832) gives a necessary condition for either flag on the constructed paths.

    T ≥ 2 |J| / (a² + M)

The condition also constrains an unmarked oscillator returning to its original state. [Orbit.return_budget](../checks/SpineOrbit.lean#L17698) uses the fact that returning to the same inverse scale requires zero velocity somewhere in the interval. The acceleration must account for both the approach to rest and the final velocity. This argument applies to other smooth returns with inverse scale at most one and the same zero-offset force law.

For T a² ≤ |J|, [Orbit.fast_drive](../checks/SpineOrbit.lean#L17804) bounds the integral of squared force below by J²/T. [Orbit.fast_limit](../checks/SpineOrbit.lean#L17815) proves divergence for fixed nonzero initial velocity as T decreases to zero. This is compatible with the zero signed balance change in [Orbit.pulse_work](../checks/SpineOrbit.lean#L17636). Converting the squared force integral to heat would require a dissipation law. The duration floor depends on the assumed force cap and need not be attainable.

### How many binary distinctions identify a hidden connection?

A target stays put on ties and switches on a strict opposing majority. [Orbit.challenge_single](../checks/SpineOrbit.lean#L17862) explains why testing one input at a time can miss every connection. [Orbit.challenge_pivot](../checks/SpineOrbit.lean#L17870) holds the target fixed and varies just one other sign against a prepared background. [Orbit.challenge_identifies](../checks/SpineOrbit.lean#L17901) proves that the complete set of these replies determines which sites feed the target.

Suppose all inputs except one are known. With K known inputs, put ⌈K/2⌉ in opposition. Assign each candidate a distinct binary word and use its columns as a family of sign patterns. The target switches exactly on the ones in the hidden input’s word. [Orbit.challenge_capacity](../checks/SpineOrbit.lean#L17923) gives the sharp probe count. Even adaptive strategies reporting only a fixed number of binary answers obey [Orbit.transcript_bound](../checks/SpineOrbit.lean#L17917). Eight candidates need three binary coordinates, in any order.

A reply can change the board. [Orbit.challenge_echo](../checks/SpineOrbit.lean#L17983) gives a reversible internal protocol that saves the reply and undoes the update. An outside observer has no guaranteed access to that inverse. The model leaves noise, changing commitments and the mapping from oscillator signs to ideas open.

### Can an unseen change reverse a decision?

The [unclocked premise](ONTOLOGY.md) asks what can change while a given view stays fixed. Draw an edge for each pair whose relative sign the observer can read. The decision maker can use a different set of relations. [Orbit.response_geometry](../checks/SpineOrbit.lean#L18129) says that the observer can predict its switch flag for every configuration exactly when a path connects each voting input to the target. An indirect path works because sign comparisons compose. Neither a clock nor an order of questions enters the criterion.

[Orbit.hidden_switch](../checks/SpineOrbit.lean#L18088) constructs the obstruction. Reverse every sign in a disconnected input component. All observed comparisons survive and the target keeps its sign. For a suitable configuration the same rule changes from stay to switch. This is reversible and establishes no durable registration by itself. The binary capacity bound above concerns the number of reply coordinates needed to identify an unknown input. It supplies no duration.

### What changes in a particular spacetime realization?

A separate calculation assumes a smooth conformal chart and a specified pulse. [Orbit.challenge_return](../checks/SpineOrbit.lean#L18039) and [Orbit.challenge_gap](../checks/SpineOrbit.lean#L18055) give a no-switch example. The currents return and net drive work vanishes. The limiting gate information integrates to a positive number. The signed local null area readings integrate to a negative number. By [Orbit.area_boundary](../checks/SpineOrbit.lean#L17998) and [Orbit.return_area](../checks/SpineOrbit.lean#L18027), the endpoint term cancels on return, leaving −2c times the integral of squared scale velocity. These are integrals in the chosen chart of local readings, with no claim about total horizon area, heat or a clock for the underlying game.

### When does an unresolved decision dephase a qubit?

Assume that a switch applies a phase reversal to a qubit and staying leaves it alone. Each branch can undo itself. If comparison paths connect every voting input to the target, [Orbit.response_correct](../checks/SpineOrbit.lean#L18185) gives a correction from the comparison record alone. Under full support on signs, [Orbit.response_reset](../checks/SpineOrbit.lean#L18176) gives exactly the same criterion for clearing the switch bit at zero heat while keeping the comparisons.

With a disconnected voting input, [Orbit.hidden_dephase](../checks/SpineOrbit.lean#L18199) exhibits two configurations with the same comparisons and opposite decisions. On this pair the ideal reset threshold is kT times the entropy of the branch weights. Equal weights give kT ln 2 and complete dephasing even if the observer chooses a phase correction from the comparisons. A retained branch label would allow reversal. The reset threshold concerns clearing that label when only the comparisons are kept.

[Orbit.response_coherence](../checks/SpineOrbit.lean#L18229) and [Orbit.response_symmetry](../checks/SpineOrbit.lean#L18236) isolate the missing physical premise. For a coherent input the averaged phase cancels exactly when the two weights agree. Geometry supplies the hidden pair. For one disconnected voting input, [Orbit.single_reply](../checks/SpineOrbit.lean#L18282) derives a fair response independent of the entire comparison record when the preparation assigns equal probability to configurations related by the component flip. The whole distribution can be nonuniform. The argument uses [Orbit.symmetric_reply](../checks/SpineOrbit.lean#L18259) and requires the component reversal to change every decision. A general majority can fail that requirement. No duration or order of observation enters these statements.

### Which reversible switches force phase reversal?

Take distinct energy levels. Assume the switch is unitary, commutes with the energy observable and squares to a common phase. [Orbit.switch_diagonal](../checks/SpineOrbit.lean#L18327) and [Orbit.switch_relative](../checks/SpineOrbit.lean#L18338) force the phases to be equal or opposite. For two levels, [Orbit.qubit_switch](../checks/SpineOrbit.lean#L18385) shows that any switch changing at least one density matrix gives exactly the phase action used above. [Orbit.energy_reply](../checks/SpineOrbit.lean#L18478) combines this with a symmetric hidden input. The reset threshold concerns the decision bit. The model still supplies the coupling to a nontrivial switch and the symmetry of its preparation.

For more levels, [Orbit.switch_sectors](../checks/SpineOrbit.lean#L18361) gives at most two sectors per binary average. Coherence within each sector survives. [Orbit.switch_reads_entry](../checks/SpineOrbit.lean#L18416) shows that the surviving entries depend only on which switches occur. Order and repetition make no difference for these averaged channels. The list is a way to compose maps and supplies no clock.

[Orbit.switch_capacity](../checks/SpineOrbit.lean#L18445) proves the exact design bound. To separate d levels with q switches requires d ≤ 2^q, and distinct binary words achieve it. This uses the same counting argument as the hidden connection test. It assumes independent fair averaging at each application. It leaves open which switches the oscillator dynamics selects and whether repeated contacts supply independent choices.

### Can one oscillator configuration supply all the switch choices?

Choose a reference site and one site in each of q other connected components. The q signs relative to the reference form a word in a single configuration. [Orbit.turn_group](../checks/SpineOrbit.lean#L18517) and [Orbit.turn_word](../checks/SpineOrbit.lean#L18538) show how to change any subset of its bits while preserving every observed comparison. If these reversals preserve the preparation probabilities, [Orbit.joint_uniform](../checks/SpineOrbit.lean#L18551) gives a uniform word independent of the complete comparison record. No order of probes or independent draws enter the construction.

[Orbit.thermal_components](../checks/SpineOrbit.lean#L18734) constructs such a preparation. Give each sign configuration an equilibrium weight proportional to exp(−H/kT), where H may couple the observed comparisons in any way. Reversing a whole component preserves H. An absolute sign field or an interaction across hidden components can break this symmetry. The theorem assumes equilibrium and the comparison graph.

Assign each basis state a binary label. [Orbit.word_switch](../checks/SpineOrbit.lean#L18614) uses the parity of the overlap between label and word to select its phase. [Orbit.word_average](../checks/SpineOrbit.lean#L18658) preserves coherences within labels and cancels the rest. [Orbit.component_design](../checks/SpineOrbit.lean#L18703) gives complete dephasing for up to 2^q distinct labels. The energy spectrum does not select those labels in this construction.

[Orbit.component_channel](../checks/SpineOrbit.lean#L18677) gives the ideal heat threshold q kT ln 2 for clearing the whole word while retaining just the comparisons. This is a cost of the specified reset. The controlled phase operation itself is reversible. The argument does not assign that heat to dephasing or derive a spacetime clock.

### What does a retained observation reveal about dephasing?

Take any finite joint distribution of a q-bit sign word and an observer’s record. Prepare a probe with one basis state per word and equal amplitudes. [Orbit.packet_probe](../checks/SpineOrbit.lean#L18891) and [Orbit.packet_control](../checks/SpineOrbit.lean#L18905) show that the same reversible sign coupling used above yields a joint state with a separate block for each observed value. [Orbit.packet_entropy](../checks/SpineOrbit.lean#L18797) identifies its entropy with the joint classical entropy. No Gibbs preparation is needed.

[Orbit.packet_complete](../checks/SpineOrbit.lean#L18852) proves a converse for this probe. All the blocks are diagonal exactly when the word is uniform and independent of the record. A uniform word alone can hide a correlation with the observer. For example, a record containing a copy of the word identifies every applied phase. Averaging away the record would conceal that distinction.

Let C be the additional von Neumann entropy in nats that full dephasing would produce with the record retained. [Orbit.packet_witness](../checks/SpineOrbit.lean#L18919) detects positive C by an off-diagonal entry in a single observation block. [Orbit.packet_reset](../checks/SpineOrbit.lean#L18871) gives the exact threshold kT (q ln 2 − C) for clearing the original word given only the classical record. Each nat of remaining coherence measured this way lowers that threshold by kT. The probe is a diagnostic here. Its quantum state is unavailable as side information in the reset and its own preparation and disposal are outside the budget.

### Which observer costs belong in the horizon comparison?

A thermal contact produces a binary outcome. An observer has an independent setting and keeps a finite record determined by that setting and the outcome. Keep the setting throughout. [Orbit.observer_prices](../checks/SpineOrbit.lean#L18973) prices clearing the outcome while keeping the record, then clearing the record. [Orbit.observer_balance](../checks/SpineOrbit.lean#L18955) shows that their sum is kT times the original entropy. The first term uses the residual coherence of the diagnostic phase probe. The second pays for the observer’s memory.

[Orbit.observer_binary](../checks/SpineOrbit.lean#L19023) identifies the share of the total assigned to memory. It is the probability of choosing a setting that distinguishes the two outcomes. With the same observer on every mode, [Orbit.observer_obstruction](../checks/SpineOrbit.lean#L19047) shows why the original register alone can miss the horizon signal. A perfect copy moves the whole threshold into memory.

[Orbit.observer_total](../checks/SpineOrbit.lean#L19013) proves that the two contributions together reproduce the contact response even before the weak drive limit. The calculation subtracts the idle threshold at the same depth and divides by squared drive. [Orbit.observer_field](../checks/SpineOrbit.lean#L19067) then transfers the existing field equivalence to arbitrary finite readouts of this form. These are ideal entropy budgets. The field still requires the horizon geometry and excitation flux identification, and the probe’s own physical cost is outside the calculation.

### Can thermal competition select a relationship only at intermediate coupling?

Fix a finite set of configurations and a positive inverse temperature. Give each configuration j energy Eⱼ + x Sⱼ. [Orbit.competition_iff](../checks/SpineOrbit.lean#L19125) characterizes when a target can beat some sample on either side of any chosen x. There must be a competing slope above its slope and another below. This does not guarantee a high peak. The energy offsets matter for the absolute threshold.

The reciprocal target probability is a sum of exponentials of affine energy differences. Strict convexity gives [Orbit.target_between](../checks/SpineOrbit.lean#L19154) and [Orbit.target_window](../checks/SpineOrbit.lean#L19187). One strict hit between two strict misses forces exactly two crossings, with the entire region above threshold between them. A second separated interval would falsify this model for that observable and control coordinate.

For comparison energies, [Orbit.relative_pair](../checks/SpineOrbit.lean#L19234) combines both orientations of a full sign pattern. [Orbit.comparison_ceiling](../checks/SpineOrbit.lean#L19269) caps the probability of either orientation at one half. [Orbit.pattern_window](../checks/SpineOrbit.lean#L19297) applies the crossing test to their combined probability. For example, take two relative signs with four patterns of weights 4, exp(x), exp(−x) and 1. The first pattern has probability 4/7 at zero and 16/37 at either ±ln 4. Each absolute orientation carries half its pattern’s probability.

This is an equilibrium benchmark. A quantum fidelity needs a separate derivation tying its target projector to the measured weights. The model supplies the energy slopes and offsets and makes no claim that an oscillator phase spacing enters them linearly.

### Can a target spread across energy levels have several winning intervals?

For the [finite thermal model](../lean/mathlib/Unification/RegistrationHeat/FoldThermo.lean), [Orbit.overlap_sum](../checks/SpineOrbit.lean#L19326) evaluates the trace overlap F with a fixed density matrix. For a pure target this is the probability of projecting onto it. Off-diagonal target entries in the energy basis drop out. This statement does not identify a trace overlap with general mixed-state fidelity.

Suppose F exceeds a threshold c ≥ 1/2. Only one target weight can exceed c. [Orbit.overlap_shift](../checks/SpineOrbit.lean#L19355) multiplies each Boltzmann weight by the absolute difference between its target weight and c. The original test is equivalent to asking whether the distinguished level holds more than half of this reweighted population. This is a mathematical transformation of the threshold test. The physical energies are unchanged.

[Orbit.overlap_window](../checks/SpineOrbit.lean#L19418) proves that a strict hit between two strict misses yields exactly one interval above c. This requires a fixed target, a common energy basis, fixed positive inverse temperature and affine dependence of the energies on the control coordinate. No assumption places the target in a single eigenspace.

There is also a test at a single setting. [Orbit.overlap_dominant](../checks/SpineOrbit.lean#L19458) and [Orbit.overlap_energy_gap](../checks/SpineOrbit.lean#L19474) imply that when F > 1/2, the same basis state carries at least F in both distributions. At positive inverse temperature β it is the unique ground state, and every other level lies at least ln(F/(1−F))/β higher. A measured spectrum violating this bound rules out the proposed Gibbs description at that setting. The calculation does not establish an entanglement witness or assume a driven steady state is thermal.

### Can changing phases alone select a stationary population?

For a jump L the model uses twice the usual dissipator, 2LρL† − L†Lρ − ρL†L. In each collective jump all paths lower energy by the same gap ω. Pair the jump with its adjoint at reverse ratio exp(−βω). [Orbit.collective_balance](../checks/SpineOrbit.lean#L19559) shows that arbitrary complex path amplitudes leave the Gibbs state stationary. If every pair has the same inverse temperature and the Hamiltonian commutes with the Gibbs state, [Orbit.bath_selection](../checks/SpineOrbit.lean#L19604) fixes any unique steady state independently of the phases. [Orbit.bath_residual](../checks/SpineOrbit.lean#L19574) isolates the terms that can evade this cancellation. A change in the dimension of the stationary space also invalidates the uniqueness inference.

Now take a ground level and two degenerate excitations. Each transition couples to a warmer port with unit amplitude and reverse ratio 3/4. The colder port has reverse ratio 1/4 and amplitude 1−z² from [Orbit.interference_port](../checks/SpineOrbit.lean#L19724). Changing the phase changes the effective coupling while leaving the individual path magnitudes and both reverse ratios fixed.

Write w = |1−z²|². The effective downward and upward coefficients are d = 1+w and u = (3+w)/4. [Orbit.port_steady](../checks/SpineOrbit.lean#L19673) and [Orbit.port_unique](../checks/SpineOrbit.lean#L19680) give the unique population vector (d,u,u)/(d+2u) with zero off-diagonal entries. For unit z, [Orbit.port_window](../checks/SpineOrbit.lean#L19731) gives ground population above one half exactly when w > 1. It is 2/5 at z = 1 and 10/17 at z = i. At z = −1 the paths have returned to their initial relative phase.

[Orbit.port_current](../checks/SpineOrbit.lean#L19749) gives equal and opposite port currents for the first excitation. In this normalization the warm contribution is 5/2 times the ground population minus one. [Orbit.current_selection](../checks/SpineOrbit.lean#L19766) turns the population test into an independent current measurement. This model supplies both reservoirs and the interfering paths. It illustrates selection through changing relative bath strengths. It explains neither a six-site entanglement certificate nor an absolute ordering of oscillator spacings.

### Does the selected population actually emerge?

[Orbit.ground_relaxes](../checks/SpineOrbit.lean#L19808) solves the population equation on the nonnegative half-line. With the coefficients d and u from the two-reservoir model, the difference from the stationary ground population decays as exp(−2(d+2u)t). [Orbit.port_relaxes](../checks/SpineOrbit.lean#L19832) proves entrywise convergence for every density trajectory satisfying the generator, including trajectories with initial coherences. Here t parametrizes this dissipative model. It supplies no shared clock for the underlying oscillators.

[Orbit.port_capture](../checks/SpineOrbit.lean#L19886) rules out transient crossings from below outside the phase window, including at the boundary. [Orbit.fill_run](../checks/SpineOrbit.lean#L19965) supplies an explicit solution starting entirely in the excited subspace with equal probabilities. For that preparation, [Orbit.selection_export](../checks/SpineOrbit.lean#L19989) connects an actual crossing to the stationary reservoir currents.

For a common excitation gap Δ and thermal ratios exp(−βΔ), the difference in inverse temperatures times Δ is ln(3/4) − ln(1/4) = ln 3. At stationarity the two excitation channels carry equal currents and the two ports exchange equal and opposite fluxes. The export convention counts twice the warm current into one excitation times this log ratio. [Orbit.export_law](../checks/SpineOrbit.lean#L19919) gives export above (ln 3)/2 exactly when ground population exceeds one half. This number uses the doubled generator normalization. It is neither a universal entropy bound nor the integrated cost of reaching the state.

### Where do the two directions of a thermal jump come from?

Prepare a two-level auxiliary system with populations 1/(1+r) and r/(1+r). Couple a lowering matrix L to excitation of the auxiliary system and its adjoint to de-excitation. [Orbit.exchange_unit](../checks/SpineOrbit.lean#L20023) proves reversibility for every angle. [Orbit.exchange_energy](../checks/SpineOrbit.lean#L20109) proves conservation of joint energy when every nonzero entry lowers by the auxiliary gap. [Orbit.port_energy](../checks/SpineOrbit.lean#L20130) checks this condition for the two excited levels.

Trace out the auxiliary system. At zero angle [Orbit.bath_return](../checks/SpineOrbit.lean#L20099) recovers the input. The first derivative vanishes because the first change lies in the off-diagonal blocks. In [Orbit.read_response](../checks/SpineOrbit.lean#L20066) the second derivative gives the downward and upward terms in ratio 1 to r, with the normalization fixed by the preparation.

Weight each response by 1+r. [Orbit.contact_selection](../checks/SpineOrbit.lean#L20147) recovers the generator used in [Orbit.selection_export](../checks/SpineOrbit.lean#L19989). The warm and cold ratios 3/4 and 1/4 and amplitudes 1 and 1−z are inputs. This identity concerns curvature at zero contact angle. Deriving a sequence of contacts that realizes the relaxation equation and explaining the source of the phase coupling remain open.

### Can biased two-level inputs reproduce a uniform phase average?

At each contact prepare an independent auxiliary system with upper-to-lower population ratio r. Apply the phase wᵢ to basis state i only when the auxiliary is in its upper level, then discard the auxiliary. [Orbit.control_unit](../checks/SpineOrbit.lean#L20165) and [Orbit.control_energy](../checks/SpineOrbit.lean#L20173) check reversibility and energy conservation for a diagonal energy. This gate preserves populations. The exchange gate above transfers excitations.

By [Orbit.phase_contacts](../checks/SpineOrbit.lean#L20208), entry (i,j) acquires the factor ((1 + r wᵢ conj(wⱼ))/(1+r))ⁿ after n contacts. Equal phases preserve the entry exactly. Distinct phases give a strict contraction for r > 0 by [Orbit.factor_small](../checks/SpineOrbit.lean#L20193). With r = 0 nothing changes. With 0 < r < 1, [Orbit.finite_survival](../checks/SpineOrbit.lean#L20238) excludes exact removal of a nonzero coherence by any finite batch.

[Orbit.contact_history_limit](../checks/SpineOrbit.lean#L20258) applies that contraction at each of a fixed finite number of cuts. As the number of fresh contacts per cut grows, the entries converge to the same values as complete uniform phase averaging, including through the intervening unitaries. [Orbit.contact_state_limit](../checks/SpineOrbit.lean#L20284) identifies the result with the state used in the existing entropy calculation. The construction supplies the block labels, their phase encoding, the unitaries and independent inputs. It does not derive the horizon geometry or give a uniform bound over arbitrarily long histories.

### What does the entropy of finite contacts predict at a horizon?

For each fixed pair of cuts, compute the change in von Neumann entropy after using n fresh auxiliary systems at each step. [Orbit.history_density](../checks/SpineOrbit.lean#L20351) validates every finite state. [Orbit.entropy_limit](../checks/SpineOrbit.lean#L20313) passes to the limit by applying the continuous function −x log x on [0,1] to the matrices and taking the trace. Zero eigenvalues are allowed.

[Orbit.batch_gain_limit](../checks/SpineOrbit.lean#L20385) gives the entropy change used in the horizon ledger. [Orbit.batch_budget](../checks/SpineOrbit.lean#L20390) shows that for any ε > 0, the finite entropy gain eventually lies below the registered information plus ε. The registered information is bounded both by the horizon heat flux divided by kT and by the cut memory heat divided by kT plus its Shannon entropy change. These two heats have different meanings. The bound uses the given ledger and does not compute the cost of refreshing the auxiliary systems.

With both equalities in the horizon flux ledger, [Orbit.batch_field](../checks/SpineOrbit.lean#L20400) makes the Einstein equation equivalent to convergence of this entropy gain to η ΔA in every null direction. The limit increases the number of contacts at each fixed cut. It requires neither an external clock nor a finite batch that achieves exact dephasing. The geometry and the choice of which phases distinguish the blocks remain inputs.

### Which distinctions does the energy spectrum select?

Take a real level Eᵢ for each basis state in units where the first coupling gives phase exp(i Eᵢ). Use a second coupling with phase exp(i s Eᵢ). The two operations are diagonal phase controls, so [Orbit.control_energy](../checks/SpineOrbit.lean#L20173) applies at each contact. The intervening gates are separately supplied unitaries.

One phase cannot distinguish levels separated by 2π. By [Orbit.phase_resolve](../checks/SpineOrbit.lean#L20440), any irrational s resolves all real levels jointly. For s = p/q with q nonzero, [Orbit.phase_alias](../checks/SpineOrbit.lean#L20455) gives the indistinguishable pair 0 and 2πq. A rational ratio may still resolve a particular finite spectrum. The result concerns exact equality and gives no minimum phase separation.

At each cut use n fresh contacts of each type. [Orbit.spectral_entry](../checks/SpineOrbit.lean#L20468) gives the product of the two factors raised to n. For positive auxiliary population ratio and irrational s, different energies contract while all coherence within a degenerate energy level survives the contact stage. [Orbit.energy_limit](../checks/SpineOrbit.lean#L20567) starts from energies, a preparation and gates without a supplied partition. Its limiting history groups states by energy equality. Changing the multiplicity of a level can change internal degrees of freedom without increasing the number of sectors.

For a separately specified horizon history, EnergyReading requires its blocks to agree with those classes at every cut. Under that condition [Orbit.energy_gain_limit](../checks/SpineOrbit.lean#L20622) recovers the horizon entropy change, and [Orbit.energy_field](../checks/SpineOrbit.lean#L20628) gives the field criterion under the existing geometry and flux assumptions. The result determines which distinctions survive given a spectrum. It leaves the physical source of the spectrum and the coupling ratio open.

### When is a finite number of contacts enough?

Use the existing gapTimes list for the current spectrum. For every distinct positive gap g apply one controlled phase at coupling π/g, using a fresh two-level input. [Orbit.gap_gate](../checks/SpineOrbit.lean#L20688) checks joint energy conservation. Small gaps require large couplings. This construction presupposes access to the gaps and exact control.

For upper-to-lower population ratio r > 0, put c = abs(1−r)/(1+r). [Orbit.residual_floor](../checks/SpineOrbit.lean#L20655) shows that every single contact retains at least a fraction c of the magnitude of each entry. [Orbit.residual_hit](../checks/SpineOrbit.lean#L20664) attains that bound on the targeted pair. A list of N contacts therefore retains at least cᴺ of each magnitude. By [Orbit.gap_rounds](../checks/SpineOrbit.lean#L20717), n complete rounds leave at most cⁿ of each unequal-energy coherence. These bounds concern the contact stages with a fixed spectrum. Within equal-energy sectors the matrix entries stay unchanged.

At r = 1 the targeted pair cancels exactly. By [Orbit.balanced_gap](../checks/SpineOrbit.lean#L20743) one round realizes the full measurement channel. [Orbit.gap_history](../checks/SpineOrbit.lean#L20759) allows intervening unitaries between cuts and new spectra at successive cuts. [Orbit.finite_gap_field](../checks/SpineOrbit.lean#L20810) then uses the actual finite entropy gain in the conditional field criterion. The model supplies balanced inputs and does not price their preparation. With r ≠ 1, [Orbit.gap_survives](../checks/SpineOrbit.lean#L20787) excludes exact cancellation of a nonzero entry by any finite list of these contacts.

### Can one two-level auxiliary replace the fresh inputs?

Keep one auxiliary attached across a fixed-energy contact stage. Apply all controlled phases before tracing it out. [Orbit.retained_sum](../checks/SpineOrbit.lean#L20836) reduces the whole sequence to a single gate. [Orbit.reuse_criterion](../checks/SpineOrbit.lean#L20950) gives the exact threshold for matching the fresh balanced channel on every input. There can be at most two distinct energies. Each energy sector can have arbitrary finite multiplicity.

A half turn across the gap suffices for two energies. For three distinct energies, [Orbit.retained_triple](../checks/SpineOrbit.lean#L20886) guarantees that some pair retains at least half its initial coherence magnitude, for every coupling sequence and initial population ratio. [Orbit.retained_capacity](../checks/SpineOrbit.lean#L20923) tests this on the pure state with equal amplitudes, where all three pairwise coherences are present. This obstruction applies to the diagonal phase controls here. Other joint gates could have different capacities.

[Orbit.fresh_echo_loss](../checks/SpineOrbit.lean#L20957) gives a direct test of the memory assumption even for two energies. After a matched half turn the targeted reduced entry vanishes. Apply the opposite phase to the same joint system and the entire input returns. Apply it with a fresh balanced auxiliary and that entry stays zero. A single reduced readout cannot certify durable loss. The two procedures differ in whether the next operation can act on the earlier correlations.

### Where does the entropy of the finite schedule go?

A fresh two-level input interacts with the system through a controlled phase. [Orbit.gap_marginal](../checks/SpineOrbit.lean#L21006) recovers the phase channel by tracing out the auxiliary. [Orbit.gap_auxiliary](../checks/SpineOrbit.lean#L21014) shows that the outgoing auxiliary alone is unchanged for every input state. Its mean energy is consequently unchanged for a fixed Hamiltonian. By [Orbit.gap_information](../checks/SpineOrbit.lean#L21029), the joint mutual information equals the system entropy increase.

Count that mutual information immediately after each contact. [Orbit.gap_ledger_info](../checks/SpineOrbit.lean#L21055) sums these contributions for any phase list. With equal populations and one matched half turn per distinct gap, [Orbit.gap_info_relative](../checks/SpineOrbit.lean#L21083) identifies the sum with the quantum relative entropy of the input to its energy-dephased state. This sum refers to successive pairs at their interaction stages. It does not assume that each pair still has that mutual information at the end.

Across a horizon interval, [Orbit.cut_info_pos](../checks/SpineOrbit.lean#L21109) gives a strict test. Some premeasurement state must have a nonzero matrix entry joining unequal energies, and any such entry suffices. [Orbit.cut_info_bounds](../checks/SpineOrbit.lean#L21121) bounds the total by registered information. It leaves the accounting for memory heat and crossing flux separate. The cost of preparing or replacing auxiliaries is outside this calculation.

[Orbit.cut_info_field](../checks/SpineOrbit.lean#L21128) equates the Einstein criterion with matching this correlation sum to η ΔA in every null direction under the existing geometry and two flux equalities. The agreement of the energy classes with the horizon blocks is still supplied.

### Do the correlations survive to the end of the interval?

Prepare one register of independent bits at the start. Its basis words select products of the phase gates and the intervening system unitaries. [Orbit.bank_unit](../checks/SpineOrbit.lean#L21157) gives a single joint unitary with no intermediate discard. [Orbit.interval_size](../checks/SpineOrbit.lean#L21308) counts the register dimension as 2ᴺ for N scheduled contacts. This avoids mid-interval replacement by supplying the independent bits in advance.

[Orbit.interval_read](../checks/SpineOrbit.lean#L21321) recovers the final system state. [Orbit.bank_restored](../checks/SpineOrbit.lean#L21186) shows that even the entire register viewed alone has its original state. Yet [Orbit.interval_info](../checks/SpineOrbit.lean#L21331) identifies the mutual information between the system and that register at the end with the sum generated at the individual contacts. This equality concerns the whole register. It does not assert that every individual pair retains its earlier correlation.

[Orbit.bank_recover](../checks/SpineOrbit.lean#L21272) restores the initial product by reversing the joint gate. The unchanged register marginal therefore cannot by itself establish that the register is independent and ready for reuse. [Orbit.bank_field](../checks/SpineOrbit.lean#L21354) connects the final mutual information to η ΔA under the existing horizon assumptions. The result gives no autonomous source of independent inputs, no permanent loss of joint access and no conservation guarantee for arbitrary intervening gates.

### What can an observer recover after losing the earlier register?

Let Q act first and P second, starting with independent controls. Keep the system and all of P. Trace out Q. By [Orbit.partial_inverse](../checks/SpineOrbit.lean#L21390) reversing P recovers the reduced output of Q. By [Orbit.view_iff](../checks/SpineOrbit.lean#L21395) no choice of P can distinguish two inputs with the same reduced output of Q. This statement depends on excluding further access to Q.

When Q implements one balanced gap schedule, [Orbit.hidden_view](../checks/SpineOrbit.lean#L21421) identifies the surviving data exactly. Every matrix entry within an energy sector remains available, including its internal coherences. If two energies differ, [Orbit.hidden_recovery](../checks/SpineOrbit.lean#L21464) rules out a decoder that works for every input. Some restricted input families can still be recovered.

For input ρ, its dephased version has the same view by [Orbit.hidden_projection](../checks/SpineOrbit.lean#L21436). It also has the highest entropy of all compatible inputs by [Orbit.hidden_maximum](../checks/SpineOrbit.lean#L21443). Its excess over S(ρ) is exactly the mutual information generated by that cut. [Orbit.interval_split](../checks/SpineOrbit.lean#L21492) separately accounts for the correlations accessible when the observer keeps the later part of a history.

[Orbit.cut_maximum](../checks/SpineOrbit.lean#L21523) maximizes the sum of entropy increases by choosing compatible inputs independently at each cut. The alternatives need not be successive states of one history. Under the existing horizon assumptions [Orbit.maximum_field](../checks/SpineOrbit.lean#L21536) identifies η ΔA with that maximum in every null direction. The calculation does not explain why earlier controls become inaccessible.

### Can one alternative history realize the local entropy maximum?

Allow an arbitrary first premeasurement input. Require each alternative to give the same partial view as the reference at that cut. To reach the next input, project the current alternative and apply the prescribed next unitary. This defines LinkedInputs. Agreement here includes every within-energy coherence, a stronger observation than a list of sector probabilities.

[Orbit.linked_output](../checks/SpineOrbit.lean#L21575) fixes the first post-measurement state. By [Orbit.linked_tail](../checks/SpineOrbit.lean#L21585) all later inputs then coincide with the reference. The first input can be replaced by its dephased version, so [Orbit.path_maximum](../checks/SpineOrbit.lean#L21620) attains exactly the first gain. An empty interval contributes zero.

[Orbit.path_attains](../checks/SpineOrbit.lean#L21638) shows that the sum of independently optimized gains is attainable by a single path exactly when no later cut encounters coherence between unequal energies. [Orbit.split_failure](../checks/SpineOrbit.lean#L21703) gives a four-state example. Begin with equal amplitudes on pairs of bits and identity gates. The first measurement distinguishes the first bit and leaves coherence between 00 and 01. The second distinguishes the second bit and contributes positive entropy, even though the alternative input is already fixed there.

Under the area law, [Orbit.path_area](../checks/SpineOrbit.lean#L21679) applies the same test to η ΔA. The local maximum in the field criterion still holds. Interpreting it as the excess entropy of one compatible path requires the additional condition on later cuts.

### What does the complete classical record determine?

Use fixed-basis sector measurements with identity gates between them. The sector labels may change. [Orbit.sector_law](../checks/SpineOrbit.lean#L21749) gives the joint probability of every outcome word at every finite length. It depends only on the initial diagonal. In contrast, [Orbit.sector_state](../checks/SpineOrbit.lean#L21759) keeps the coherences between basis states that still share a word.

Suppose the words distinguish all basis states after n measurements. The record distribution now fixes every initial basis probability. By [Orbit.word_gain_ambiguity](../checks/SpineOrbit.lean#L21898), an input with nonzero off-diagonal coherence and its fully dephased version give identical record distributions at all lengths and the same final state. The coherent input gains entropy and the dephased input gains none.

For each alternative initial state with the same length-n word law, follow one history and sum its entropy excess over the reference just before each cut. [Orbit.word_maximum](../checks/SpineOrbit.lean#L21820) shows that the initially dephased state attains the maximum. With gain gₘ at cut m, starting at m = 0, [Orbit.word_weighted](../checks/SpineOrbit.lean#L21858) gives the maximum as ∑ (m+1) gₘ. A distinction lost at the third cut contributes to all three preceding input comparisons. This repeated counting measures ambiguity across observations. The physical entropy gain remains ∑ gₘ.

In the two-bit example [Orbit.split_word_exceeds](../checks/SpineOrbit.lean#L21883) gives a maximum g₀ + 2g₁ strictly above g₀ + g₁. The stronger observation in [Orbit.split_failure](../checks/SpineOrbit.lean#L21703) admits only g₀ along one compatible path. Substituting classical word probabilities for the full quantum view therefore changes the entropy optimization. The area criterion still requires its original accounting assumptions.

### Can later interactions recover the first entropy gain?

Fix every gate and projection in a finite-dimensional quantum history. Change only the preparation. Take the state just after the first projection and apply the inverse of the first gate to it. This new preparation enters the first measurement already block diagonal. [Orbit.branch_test](../checks/SpineOrbit.lean#L21977) and [Orbit.pulled_branches](../checks/SpineOrbit.lean#L21990) show that the two histories agree on every nonempty outcome word, including its probability and its conditional state whenever the probability is positive. [Orbit.pulled_memory](../checks/SpineOrbit.lean#L22010) carries this agreement through any common finite memory update rule.

The projected state fixes the largest compatible initial entropy. [Orbit.branch_unique](../checks/SpineOrbit.lean#L22074) identifies the unique maximizing preparation. At every positive depth, [Orbit.pulled_gain](../checks/SpineOrbit.lean#L22030) gives the difference in cumulative entropy gains as the original first gain. It is positive exactly when the original first gate leaves coherence between different measurement sectors. The entropy increments after that projection coincide.

[Orbit.branch_error](../checks/SpineOrbit.lean#L22061) gives a lower bound even for an estimator given the entire family of branch matrices. At least one of the preparations incurs absolute error of half the first gain or more. [Orbit.pulled_unpaid](../checks/SpineOrbit.lean#L22042) places the corresponding difference in the gap between record entropy and quantum gain. [Orbit.pulled_contacts](../checks/SpineOrbit.lean#L22048) gives the same difference in the sum of generated contact correlations. Access to the initial preparation or to the joint register before reduction changes the available information. The construction does not assert that the two preparations satisfy identical tight horizon accounting.

### When does registered information equal the entropy gain?

[Orbit.ledger_parts](../checks/SpineOrbit.lean#L22134) splits the difference into two nonnegative contributions. First take the growth of word entropy minus cumulative quantum entropy gain between the two endpoints. [Orbit.unpaid_mono](../checks/SpineOrbit.lean#L22144) proves this difference cannot decrease. Then add the extra uncertainty about each next outcome when conditioning on memory instead of the full preceding word. [Orbit.pencil_exact](../checks/SpineOrbit.lean#L22169) shows that equality requires and suffices for both contributions to vanish.

A fixed-basis scan with identity gates starting from square-root amplitudes over a probability distribution has quantum entropy equal to word entropy at every depth by [Orbit.coherent_scan](../checks/SpineOrbit.lean#L22101). For arbitrary preparations, if the final word distinguishes every basis state, [Orbit.resolved_exact](../checks/SpineOrbit.lean#L22159) shows that saturation from the start requires zero initial entropy and no prediction loss. A memory that decodes the past suffices. At steps with an independent next outcome, [Orbit.fresh_prediction](../checks/SpineOrbit.lean#L22120) removes that decoding requirement.

[Orbit.scan_bank_field](../checks/SpineOrbit.lean#L22226) derives the register correlation area test for these preparations and memory conditions with reversible emitters. It also covers intervals beginning after the scan has already resolved all basis states. For general histories [Orbit.bank_field_parts](../checks/SpineOrbit.lean#L22269) gives a separate identity. Under the existing geometry the Einstein criterion equates η ΔA with final register mutual information plus the registration shortfall plus excess crossing heat in units of kT. The last term is crossing heat divided by kT minus registered information. These terms sum to the supplied normalized flux. The identity does not infer that flux from correlations alone.

### Can interacting histories saturate registration?

Start from a pure state with amplitude vector ψ. For each outcome word w, apply its sequence of gates and projections to ψ without renormalizing. Put the resulting vectors in the columns of A. [Orbit.branch_product](../checks/SpineOrbit.lean#L22302) gives the system state AA†. The Gram matrix A†A has the word probabilities on its diagonal by [Orbit.gram_diagonal](../checks/SpineOrbit.lean#L22318) and the same entropy as the system by [Orbit.gram_entropy](../checks/SpineOrbit.lean#L22331).

[Orbit.gram_relative](../checks/SpineOrbit.lean#L22358) identifies the gap between word entropy and system entropy gain with the relative entropy of A†A to its diagonal. By [Orbit.gram_exact](../checks/SpineOrbit.lean#L22367) this vanishes precisely when the vectors belonging to distinct words are orthogonal. Zero columns cause no restriction. The gates may mix basis states between successive projections.

For registration from the beginning, [Orbit.branch_saturation](../checks/SpineOrbit.lean#L22400) requires both orthogonality and zero memory prediction loss at each step. [Orbit.capacity_shortfall](../checks/SpineOrbit.lean#L22407) proves that more positive-probability words than system dimensions force a strict gap. The converse of the counting bound alone does not follow. Overlap matters even when few words occur.

For an interval beginning later, orthogonality at its final cut suffices to give orthogonality at its start by [Orbit.separate_prefix](../checks/SpineOrbit.lean#L22373). With zero prediction losses in the interval and reversible emitters, [Orbit.branch_bank_field](../checks/SpineOrbit.lean#L22443) recovers the field criterion from final register correlations. For such later intervals, the general equality test only requires that unpaid entropy be constant across the interval.

### How much capacity does a mixed preparation occupy?

Choose an orthonormal eigenbasis of the input density matrix. For each eigenvector multiply by the square root of its eigenvalue and apply each outcome sequence of gates and projections. The columns are indexed by an initial component i and a complete outcome word w. The diagonal of their Gram matrix gives a joint probability law. [Orbit.component_input](../checks/SpineOrbit.lean#L22540) and [Orbit.component_output](../checks/SpineOrbit.lean#L22550) recover the eigenvalues and the observed word probabilities respectively.

By [Orbit.mixed_relative](../checks/SpineOrbit.lean#L22575), word entropy minus system entropy gain is the sum of two nonnegative quantities. The first is classical mutual information between i and w. The second is the relative entropy of the Gram matrix to its diagonal. A spectral label represents a mathematical decomposition of the state. There need not be an accessible record of that label. Degenerate eigenspaces allow different basis choices, while the total shortfall is fixed.

[Orbit.mixed_registration](../checks/SpineOrbit.lean#L22633) gives the exact test from the initial cut. The components and words must be independent, the joint columns mutually orthogonal, and each prediction loss zero. Independence makes every supported pair occur. By [Orbit.mixed_capacity](../checks/SpineOrbit.lean#L22596), r positive eigenvalues counted with multiplicity and W possible words therefore require rW ≤ d in system dimension d. A full-rank input with two or more possible words forces strict shortfall by [Orbit.mixed_shortfall](../checks/SpineOrbit.lean#L22640). Satisfying the count alone does not ensure orthogonality.

For a later interval the endpoint conditions and zero prediction losses within the interval suffice. [Orbit.mixed_bank_field](../checks/SpineOrbit.lean#L22672) gives the correlation area test with the existing geometric and emitter assumptions. The endpoint conditions can be stronger than necessary when unpaid entropy is already positive at the start of the interval.

### Can a thermal input saturate a growing horizon?

Let the initial density matrix have rank r in a system of Hilbert dimension D. When the cumulative record entropy equals the quantum entropy gain, [Orbit.dimension_price](../checks/SpineOrbit.lean#L22718) gives **r exp(ΔS) ≤ D**. For example, rank two in dimension four leaves room for at most log 2 nats of exactly accounted gain. At full rank the bound drops to zero. [Orbit.faithful_shortfall](../checks/SpineOrbit.lean#L22739) then makes the registration inequality strict for positive registered information measured from the initial cut.

A finite Gibbs state has full rank at every finite inverse temperature. Under the existing horizon geometry and Einstein equation, [Orbit.einstein_thermal_gap](../checks/SpineOrbit.lean#L22818) places the final mutual information with the prepared control bank strictly below η ΔA for a positive area change starting at cut zero. [Orbit.thermal_area_correction](../checks/SpineOrbit.lean#L22811) identifies the difference as the sum of the registration deficit and crossing excess. This does not give a uniform lower bound on the difference. A thermal marginal alone does not establish full rank of the measured system.

### Can an energy cycle hide an earlier entropy gain?

Start the measured system in a finite Gibbs state for a fixed spectrum. Write ΔE for its mean energy change **from preparation to cut q**. Let g(p) be the entropy gain before the interval, I(p,q) the final mutual information with the prepared control bank for that interval, and D(q) the relative entropy of the final state with respect to the preparation. Then [Orbit.thermal_bank_account](../checks/SpineOrbit.lean#L22900) gives

**β ΔE = g(p) + I(p,q) + D(q).**

If the mean energy returns to its initial value, [Orbit.thermal_return](../checks/SpineOrbit.lean#L22860) forces the final measured state to return as well. Every intervening pinch has zero entropy gain. In fact [Orbit.thermal_no_cross](../checks/SpineOrbit.lean#L22876) shows that each pre-measurement state already has zero entries between distinct blocks. Reversible changes between cuts remain possible. A reservoir that replaces the system state during the history falls outside this argument.

For a balanced horizon, [Orbit.thermal_correction_bound](../checks/SpineOrbit.lean#L22928) bounds the total correction from below by **η ΔA + g(p) − β ΔE**. The bound can be negative. The exact difference between the correction and this bound is D(q). With the existing geometric assumptions, [Orbit.thermal_field_account](../checks/SpineOrbit.lean#L22940) gives the corresponding field equation equivalence. The preparation spectrum defines ΔE independently of the horizon heat flux. Identifying those energies or their temperatures requires additional physics.

### Which gates supply the energy?

Choose a fixed diagonal Hamiltonian H and compare both ends of a pencil with the same finite Gibbs state. The measured system may start in any state. Write D(p) and D(q) for its relative entropies with respect to that reference. For each incoming state ρ and gate U, set W = Re tr((HU − UH)ρU†). The subsequent pinch leaves mean energy unchanged by [Orbit.readout_neutral](../checks/SpineOrbit.lean#L22968). Summing only over gates from p through q − 1, [Orbit.gate_interval](../checks/SpineOrbit.lean#L23066) gives

**I(p,q) + D(q) = β ∑ W + D(p).**

For example, gates confined to degenerate levels can change the state inside those levels. Their energy contributions vanish, so the bank can gain at most D(p). If I(p,q) exceeds D(p), [Orbit.interval_gate_needed](../checks/SpineOrbit.lean#L23098) locates a nonzero matrix entry joining unequal levels within the interval, with a strictly positive contribution to the scaled sum. [Orbit.gate_expansion](../checks/SpineOrbit.lean#L22996) shows why the converse can fail. The contributions depend on the state and can cancel.

[Orbit.gate_work_field](../checks/SpineOrbit.lean#L23078) inserts this balance into the horizon equation with both existing corrections. The chosen reference spectrum and inverse temperature need not describe the horizon bath. The equality alone cannot select a physical spectrum or identify gate energy with horizon heat.

### What can transition rates determine?

Suppose a finite population law p satisfies detailed balance with transition rates r. Require the edges with positive rates in both directions to connect all sites. Then [Orbit.rate_gap](../checks/SpineOrbit.lean#L23142) and [Orbit.rate_unique](../checks/SpineOrbit.lean#L23149) determine all differences of the dimensionless levels F up to the choice of a common origin. On each edge,

**F(j) − F(i) = log(r(j,i) / r(i,j)) = log p(i) − log p(j).**

For example, consider a three-site chain with rates 2 towards the centre and 1 away. The balanced populations are 1/4, 1/2, 1/4. The end sites share a level even though they have no direct edge. By [Orbit.rate_contacts](../checks/SpineOrbit.lean#L23168), the balanced contact schedule built from those gaps preserves coherence between the ends and removes it between the centre and either end. The schedule remains a construction. Detailed balance by itself does not implement it.

If p is the diagonal of the state σ at the start of a horizon interval, choose F = −log p. By [Orbit.rate_minimum](../checks/SpineOrbit.lean#L23210) the corresponding Gibbs state is the unique closest diagonal Gibbs reference in relative entropy. Its cost is the entropy increase on removing all off-diagonal entries of σ. By [Orbit.rate_transition](../checks/SpineOrbit.lean#L23248), bank information above this cost requires a gate coupling unequal starting populations within the interval. This test assumes a basis and balanced rates. It fixes neither the physical temperature nor the absolute energy scale.

### Do reversible contacts determine the quantum channel from its rates?

Take a finite system and a Gibbs auxiliary. A unitary acts on both, preserving their summed energy on each nonzero transition. Assume reciprocal squared amplitudes. For basis input i, sum the joint transition probabilities over auxiliary outputs and average over Gibbs inputs. [Orbit.micro_normal](../checks/SpineOrbit.lean#L23294) and [Orbit.micro_balance](../checks/SpineOrbit.lean#L23313) give a normalized system transition matrix satisfying detailed balance. [Orbit.micro_diagonal](../checks/SpineOrbit.lean#L23384) checks the population formula against the reduced quantum output.

With connected support, [Orbit.micro_fit](../checks/SpineOrbit.lean#L23372) and [Orbit.micro_spectrum](../checks/SpineOrbit.lean#L23354) recover β times each system energy difference from these probabilities. The forward model still supplies the energies and auxiliary preparation. At nonzero β, [Orbit.micro_contacts](../checks/SpineOrbit.lean#L23362) uses the recovered gaps to build a separate dephasing schedule.

**The original gate can behave differently.** Consider two bits with flat energies and a uniform auxiliary. One gate flips the system bit when the auxiliary is one. The other swaps the bits. Both gates are their own inverses. [Orbit.identical_rates](../checks/SpineOrbit.lean#L23411) gives probability 1/2 for every input-output pair of system basis labels. For a uniform superposition, [Orbit.coherence_witness](../checks/SpineOrbit.lean#L23424) gives an output off-diagonal entry of 1/2 for the controlled flip and zero for swap. Population data alone therefore leave the coherence action undetermined, even with reciprocal amplitudes in magnitude and energy conservation.

### When does the interaction itself produce dephasing?

Repeat the same reciprocal energy-conserving gate with a fresh Gibbs auxiliary at each contact. The auxiliary output is discarded. By [Orbit.contact_sector](../checks/SpineOrbit.lean#L23446), an output matrix entry can depend only on input entries with the same signed energy difference. If just one ordered pair has that difference, its coherence after n contacts is the starting coherence times a complex amplitude to the power n. By [Orbit.survival_bound](../checks/SpineOrbit.lean#L23476) the magnitude of that amplitude is at most the mean of the two probabilities of staying at the starting site. Connected transitions force this bound below one for distinct sites.

Suppose the levels are distinct, every nonzero signed gap occurs once and the initial diagonal has Gibbs populations at the auxiliary temperature. Then [Orbit.fresh_dephase](../checks/SpineOrbit.lean#L23563) derives energy dephasing as the limit of these contacts. No averaging period or list of gap-specific contact times enters the iteration. The populations remain fixed even if the input has off-diagonal coherence. By [Orbit.fresh_neutral](../checks/SpineOrbit.lean#L23625) the system mean energy stays constant. By [Orbit.fresh_entropy](../checks/SpineOrbit.lean#L23612) the limiting entropy gain is the relative entropy of the input with respect to its energy-dephased state.

A coherent input with Gibbs populations differs from a Gibbs state. The initial coherence can supply the entropy gain. A spectrum with equally spaced levels can repeat a gap, allowing several entries to feed the same output. The [repeated-gap proof](#can-repeated-gaps-support-persistent-coherence) handles this case. The construction also assumes independent fresh auxiliaries and leaves their preparation cost open.

### Can repeated gaps support persistent coherence?

**Every off-diagonal entry decays** under repeated identical reciprocal, energy-conserving contacts with fresh Gibbs auxiliaries when the finite system has distinct levels and connected transitions. [Orbit.resonant_decay](../checks/SpineOrbit.lean#L23891) covers arbitrary input matrices. Repeated signed gaps allow coherence to move between entries. They do not by themselves protect it indefinitely in this model.

For example, the ladder 0, 1, 2 has two ordered pairs with difference +1. A contribution can move between (1,0) and (2,1). A persistent positive maximum of the bound would require a pair with first energy 0 and second energy −1. There is no such pair.

The proof transports an upper bound on the sum of absolute off-diagonal entries backwards through the contacts. [Orbit.pair_propagate](../checks/SpineOrbit.lean#L23726) shows that saturation of a positive maximum requires a partner at the same gap for each reachable level. By [Orbit.pair_boundary](../checks/SpineOrbit.lean#L23755), both endpoints of the finite spectrum can meet this requirement only at gap zero. The bound starts at zero on the diagonal and stays zero there. Its limit therefore vanishes.

With Gibbs populations, [Orbit.resonant_entropy](../checks/SpineOrbit.lean#L23922) gives the same entropy limit as for isolated gaps. Arbitrary initial populations need not stay fixed. The proof gives no common decay rate across ladders of increasing size. Degenerate levels, infinite spectra and reuse of a correlated auxiliary remain outside this result. [Finite retention](#can-a-finite-retained-auxiliary-reproduce-fresh-contacts-forever) addresses the last case for a fixed joint unitary.

### Can a finite retained auxiliary reproduce fresh contacts forever?

Keep the whole finite joint system and repeat one fixed unitary, with no reset. [Orbit.power_returns](../checks/SpineOrbit.lean#L23945) gives a sequence of unbounded contact counts along which its powers approach the identity. The same shifts recover each earlier reduced state and entropy to arbitrary accuracy, even from a correlated joint preparation. By [Orbit.retained_reversal](../checks/SpineOrbit.lean#L24020), every rise above the starting entropy is followed by arbitrarily late values below that elevated value. This does not imply a fall below the initial entropy.

For the reciprocal contact model, [Orbit.kept_first](../checks/SpineOrbit.lean#L24045) proves exact agreement on the first step. With connected transitions and distinct levels, fresh contacts suppress the input coherences. Reuse restores them along the return sequence. [Orbit.late_separation](../checks/SpineOrbit.lean#L24073) bounds the resulting discrepancy from below along arbitrarily late steps.

The obstruction applies even if the simulator chooses a different gate and a larger finite auxiliary. Suppose the fresh model starts with Gibbs populations and has limiting entropy gain G. For every ε < G and every starting index N, [Orbit.finite_simulator_gap](../checks/SpineOrbit.lean#L24098) gives an n ≥ N at which the fresh entropy exceeds the simulator entropy by more than ε. The simulator may start correlated so long as its system marginal matches. The proof gives no upper bound on n. It leaves finite observation windows, changing gates, growing memory and infinite environments open.

### What can a moving source supply?

The proposed spacetime slingshot asks which part of a larger pattern can surrender energy and angular momentum. In a finite exchange, [Orbit.draw_requires_match](../checks/SpineOrbit.lean#L24397) requires at least one active transition with opposite changes of equal magnitude. Size alone gives no such coupling.

Choose a source reference proportional to exp(−β(F − Ω L)), where F is energy and L is angular momentum. Suppose the gate conserves both additive quantities. Write ΔE and ΔM for receiver gains, ΔS for source entropy change and D for source relative entropy to that reference. [Orbit.rotating_account](../checks/SpineOrbit.lean#L24430) gives

**β(ΔE − Ω ΔM) = D(initial) − D(final) − ΔS.**

This allows an initially correlated pair. With a rotating Gibbs source, positive β and nondecreasing source entropy, [Orbit.rotation_bound](../checks/SpineOrbit.lean#L24445) gives ΔE < Ω ΔM for a positive draw.

For a matched two-level swap, the source has gaps d in energy and m in angular momentum. With d and β positive, [Orbit.spin_extractable](../checks/SpineOrbit.lean#L24561) gives an exact test for a local unitary to lower the received energy. It succeeds precisely when **d < Ω m**. The flip is optimal there. At equality the two populations are equal. [Orbit.spin_cycle](../checks/SpineOrbit.lean#L24572) restores a suitably prepared receiver and charges the entire energy decrease to the source. The extraction step has an external unitary control. The [storage relay](#can-a-storage-cell-capture-the-entire-available-energy) accounts for energy and angular momentum through charging. The [Kerr–Newman comparison](#how-much-energy-can-a-rotating-horizon-supply) supplies geometric parameters. The [matched swap](#can-one-receiver-keep-drawing-from-successive-levels) supplies a finite coupling model.

### Can we retain every outgoing auxiliary?

[Orbit.roll_depth](../checks/SpineOrbit.lean#L24274) constructs a joint state at every finite depth. A new independent Gibbs input interacts with the system through the same gate. All older outputs remain present. [Orbit.output_inverse](../checks/SpineOrbit.lean#L24254) undoes a step with access to the full state. [Orbit.record_consistency](../checks/SpineOrbit.lean#L24297) shows that forgetting the newest output recovers the earlier output marginal exactly.

After n steps the output dimension is its initial value times the auxiliary dimension to the nth power. [Orbit.roll_entropy](../checks/SpineOrbit.lean#L24280) counts exactly the entropy supplied with the new inputs. Under the dephasing assumptions, [Orbit.roll_gain](../checks/SpineOrbit.lean#L24327) recovers the same limiting local entropy gain as the fresh model. These compatible finite states still require a prepared input supply. They do not construct a single infinite Hamiltonian or derive the initial conditions of that supply.

### Can a storage cell capture the entire available energy?

Use three matched two-level systems in the order source, receiver, storage. Let S be the rotating state and R its population reversal. When β and d are positive and Ω m > d, [Orbit.flip_gibbs](../checks/SpineOrbit.lean#L24635) identifies R as a positive-temperature Gibbs state. The receiver and storage cell both start in R.

The two swaps give **(S, R, R) → (R, S, R) → (R, R, S)**. The controlled discharge then gives **(R, R, R)**.

Charging consists of the two swaps. Each preserves total energy and total angular momentum by [Orbit.relay_conserves](../checks/SpineOrbit.lean#L24669). The receiver returns unchanged, and the storage cell receives the full initial source state by [Orbit.relay_storage](../checks/SpineOrbit.lean#L24696). The source must be replenished to repeat the transfer.

For instance, take d = β = m = 1 and Ω = 1 + log 3. The excited population of S is 3/4 and that of R is 1/4. Charging raises the mean energy of storage by 1/2 and lowers the source mean energy by 1/2.

Here recoverable energy means the largest decrease in mean energy under a unitary. By [Orbit.relay_yield](../checks/SpineOrbit.lean#L24773) the storage flip releases exactly the source depletion. By [Orbit.relay_optimal](../checks/SpineOrbit.lean#L24736) even a joint unitary cannot do better. The final product of three R states is itself Gibbs and minimizes energy at that entropy. The discharge control and a mechanical load receiving energy and angular momentum are external to this accounting. The argument does not guarantee a fixed work output on each run or identify the rotating source with spacetime.

### How much energy can a rotating horizon supply?

Use the [Kerr–Newman energy and angular velocity](../lean/mathlib/Unification/KerrNewman.lean) with fixed horizon entropy S and charge Q. Write E(J) for energy at angular momentum J, Ω for its derivative and W(u) = E(J) − E(J − u). By [Orbit.spin_square](../checks/SpineOrbit.lean#L24824), E(J)² = A + K J² with A and K positive for S > 0. For every nonzero u, [Orbit.spin_draw_strict](../checks/SpineOrbit.lean#L24849) gives **W(u) < Ω u**.

Set the rotating source parameters to the horizon angular velocity and inverse thermal energy of a subextremal horizon. By [Orbit.horizon_activation](../checks/SpineOrbit.lean#L24926), the relay releases positive mean energy exactly when **t d < W(t m)** for every sufficiently small positive t. Here d and m are the positive energy and angular momentum gaps. By [Orbit.exterior_activation](../checks/SpineOrbit.lean#L24956), a strict activation threshold also persists near the horizon when using the exterior frame-dragging angular velocity at fixed inverse temperature.

For a finite t > 0, [Orbit.draw_window](../checks/SpineOrbit.lean#L24875) requires both **t d < E(J)** and **t (K m² − d²) < 2 E(J) (Ω m − d)** for strict budget room. At t = 1 this tests the full gap. For the mean transfer, [Orbit.horizon_mean_window](../checks/SpineOrbit.lean#L24980) sets t to the excited population minus the ground population.

For a numerical example set G, c, ħ and kB to one, with M = 1, Q = 0, J = 0.8, m = 0.4 and d = 0.09. Then Ω = 0.25 and K = 0.3125. The full gap is below Ω m = 0.1 but above W(0.4) ≈ 0.07805. At the model horizon temperature the population difference is about 0.166. The mean request is about 0.01494 and W(0.166 × 0.4) ≈ 0.01604. These rounded values illustrate the analytic test. An inequality on means does not certify individual transitions.

This comparison assumes a stationary energy relation and a prepared two-level state. It supplies neither a dynamical coupling to the metric nor a mechanism for replenishing angular momentum.

### Can one receiver keep drawing from successive levels?

Use two source labels with angular momenta J and J − m. Assign their energies from the same Kerr–Newman curve E at fixed entropy and charge. The receiver has angular momentum spacing m and energy spacing d. In this closed pair, exact conservation of both observables permits an excitation exchange precisely at

**d = E(J) − E(J − m).**

[Orbit.exchange_iff_gap](../checks/SpineOrbit.lean#L25064) gives the test and constructs a swap at equality. For nonzero m and any other d, [Orbit.detuned_lock](../checks/SpineOrbit.lean#L25076) forces the gate to be diagonal. Phase changes are still possible. [Orbit.spin_detunes](../checks/SpineOrbit.lean#L25028) gives a strictly smaller gap between J − m and J − 2m. By [Orbit.next_step_lock](../checks/SpineOrbit.lean#L25096), the original receiver draws zero mean energy from that next pair even with initial correlations.

For the numerical geometry above, take m = 0.2. The first energy gap is approximately 0.04475 and the second is 0.03329. The first ratio d/m ≈ 0.22376 lies between the endpoint angular velocities 0.19628 and 0.25.

Which endpoint sets the preparation matters. With positive m, positive energy gap and positive inverse temperature, [Orbit.rotor_threshold](../checks/SpineOrbit.lean#L25133) requires Ω > d/m for unitary extraction. The upper endpoint meets that condition and the lower endpoint fails it by [Orbit.slope_bracket](../checks/SpineOrbit.lean#L25123). At Ω = d/m the two rotating energies coincide. Using the upper endpoint angular velocity and Hawking temperature, [Orbit.matched_horizon_draw](../checks/SpineOrbit.lean#L25157) establishes a positive mean draw with exact energy and angular momentum debits. The receiver starts with the reversed populations.

This is a finite model of a possible interaction. It assumes the endpoint spectrum, Gibbs preparation and swap. It does not derive a metric interaction, assert physical accessibility of every point on the mass curve, or identify the mean draw with a full downward jump. A [fixed multilevel receiver](#can-fixed-levels-replace-retuning) can follow the changing gaps along a prescribed path. Changing entropy requires a separate calculation.

### Can fixed levels replace retuning?

Yes, on a prescribed finite path. Give the source N angular momenta J − i m and energies E(J − i m) on the same fixed-entropy and charge curve. Give receiver label i angular momentum i m and energy E(J) − E(J − i m). One permutation advances matched pairs (i,i) together modulo N and leaves all other pairs alone. [Orbit.track_unit](../checks/SpineOrbit.lean#L25209) proves unitarity, and [Orbit.track_observables](../checks/SpineOrbit.lean#L25251) proves conservation of both totals.

Starting from (0,0), [Orbit.track_receipt](../checks/SpineOrbit.lean#L25302) gives the exact load at every step before wraparound. For the preceding example, the first two increments are approximately 0.04475 and 0.03329. A three-level receiver with levels 0, 0.04475 and 0.07805 can take both steps. Keeping the same gate active for the third step returns the energy to the source by [Orbit.track_cycle](../checks/SpineOrbit.lean#L25228). The construction specifies no load-removal mechanism.

[Orbit.track_capacity](../checks/SpineOrbit.lean#L25233) requires at least N receiver labels along this definite angular momentum path. [Orbit.track_required](../checks/SpineOrbit.lean#L25258) forces their energy differences. By [Orbit.no_flat_receiver](../checks/SpineOrbit.lean#L25328) a constant increment fails as soon as the path requires two successive transfers. A fixed receiver can work because its unequal spacings already encode the changing source gaps.

There is also a direction built into the chosen gate. By [Orbit.reciprocal_steps](../checks/SpineOrbit.lean#L25314), a unitary with reciprocal squared amplitudes satisfies **P(x → y) + P(y → z) ≤ 1** whenever x and z differ. Two certain forward steps through a definite intermediate label are therefore impossible under this additional condition. [Coherent transfer](#can-a-reciprocal-gate-transfer-the-full-load-in-two-steps) can still reach the target with certainty. The cyclic gate is reversible and violates reciprocity for N ≥ 3. This example does not derive a preferred direction, identify a physical coupling to the metric or model a thermal ensemble of starting points.

### Can a reciprocal gate transfer the full load in two steps?

Yes, if the two alternatives can interfere. Start in basis state x and apply the same finite unitary twice. Assume its transition probabilities are reciprocal in this basis. For a different target z, a complete nonselective basis measurement between the steps gives

**P(z) = ∑ᵧ P(y | x) P(z | y) ≤ 1/2.**

By [Orbit.registered_half](../checks/SpineOrbit.lean#L25391), each product is bounded by one quarter of the sum of its factors. This follows from reciprocity and the bound on consecutive transitions. The two probability sums each equal one. When the uninterrupted transfer is perfect up to phase, [Orbit.flight_cost](../checks/SpineOrbit.lean#L25626) shows that full intermediate dephasing adds at least log 2 nats of entropy to the state. This is an entropy statement. Erasure heat would require a separate memory model.

For a sharp example let P exchange the initial and final matched pairs. Apply **U = ((1 + i) I + (1 − i) P)/2** twice. This reciprocal unitary satisfies U² = P. It directly couples the endpoint pairs and need not visit intervening ladder levels. By [Orbit.horizon_half](../checks/SpineOrbit.lean#L25603) it conserves the total energy and angular momentum of the complementary horizon ladder.

After one use, each endpoint has probability one half. By [Orbit.matched_readout](../checks/SpineOrbit.lean#L25610), reading total energy leaves the alternatives in one block and the target is certain after the second use. Reading the receiver label separates them and yields target probability one half and joint entropy log 2. This calculation assumes a nonselective measurement with no subsequent recovery of its record. It does not derive the coupling or a preferred time direction.

### Which records preserve a perfect transfer?

Suppose U followed by V takes the initial basis state to the target with certainty. Group the intermediate basis states into labels and write q for the distribution of those labels after U. Measure the label, discard the outcome and apply V unchanged. By [Orbit.transfer_collision](../checks/SpineOrbit.lean#L25650), the probability of hitting the target is **∑ qᵦ²**, the chance that two independent draws of the label agree. The two gates may differ. The result requires no reciprocity. The amplitude through each group is its probability times the common final phase.

In the [horizon example](../checks/SpineOrbit.lean#L25610), the two paths agree on total energy and differ on receiver level. The two measurements give success probabilities 1 and 1/2 respectively. More generally, merging two groups of weights a and b adds 2ab to the success probability. [Orbit.transfer_coarsen](../checks/SpineOrbit.lean#L25721) covers any grouping. The grouping must determine what the measurement distinguishes. Relabelling an existing record cannot recover the lost interference.

By [Orbit.transfer_surprise](../checks/SpineOrbit.lean#L25710), the label entropy in nats is at least −log of the success probability. This quantifies disturbance of a specified target. Inferring energy gain requires the energies and populations of the other possible outputs as well. The [source account](../checks/SpineOrbit.lean#L24430) separately tracks what a rotating source can supply.

### How much energy does the receiver retain after a measurement?

Take the same [intermediate measurement](#which-records-preserve-a-perfect-transfer) on a complementary ladder. Start the receiver empty. Require both gates to conserve total energy and the uninterrupted pair to reach the top with certainty. By [Orbit.read_shell](../checks/SpineOrbit.lean#L25752), the measurement leaves all occupied outputs at the initial total energy. Since receiver levels strictly increase, each occupied receiver level fixes the corresponding source level. [Orbit.ladder_read_budget](../checks/SpineOrbit.lean#L25805) accounts for the mean energy on both sides.

Let W be the top receiver energy, g the gap between the last two levels, and t = ∑ qᵦ² the probability of hitting the top. On the fixed-entropy Kerr–Newman ladder, [Orbit.horizon_read_budget](../checks/SpineOrbit.lean#L25849) gives

**tW ≤ mean receiver gain ≤ W − (1 − t)g.**

The source loses exactly the mean gain. With two levels, g = W and the mean gain is tW. In the equal split example, resolving the receiver level therefore halves the mean gain. On a longer ladder, misses can still deliver energy. A higher hit probability by itself does not order two mean gains when the remaining populations differ.

This is energy deposited in the receiver. To count useful work one must also specify which operations can discharge it. The proof assumes a complementary spectrum and conserving gates. The horizon mass curve supplies the gaps and leaves the interaction mechanism open.

### Can the receiver discharge the energy on its own?

Use a source with energies base and base − d and a receiver with energies 0 and d, where d > 0. Start at (false, false). Two total-energy conserving gates would take the pair to (true, true) with certainty. Insert a nonselective measurement between them. The controller gets only the final receiver and can apply any unitary to it. We count the largest possible reduction in its mean energy, excluding the cost of the control.

Let a be the intermediate probability of (true, true). By [Orbit.bit_reduced](../checks/SpineOrbit.lean#L25919) and [Orbit.bit_target](../checks/SpineOrbit.lean#L25940), the final receiver is diagonal. Its excited population is 1 if the measurement groups the two paths together, and a² + (1 − a)² if it separates them. By [Orbit.local_work_optimum](../checks/SpineOrbit.lean#L25992), a flip is optimal.

* **Grouped paths** give mean energy d and maximum local reduction d.
* **Distinguished paths** give mean energy d [a² + (1 − a)²] and maximum local reduction d (2a − 1)².
* **Distinguished paths with an equal split** give mean energy d/2 and zero local reduction.

For the equal split, [Orbit.resolved_half_passive](../checks/SpineOrbit.lean#L26016) proves that **every** receiver unitary leaves its energy unchanged. Thus the [mean energy bound](#how-much-energy-does-the-receiver-retain-after-a-measurement) alone can overstate what local control can recover. Feedback from a retained record, joint control and a physical work store would each change the operations available. The interaction and the choice of measurement remain inputs.

### Can keeping the intermediate record recover the missing work?

Keep a classical record of the intermediate receiver level. Apply the fixed second gate, then allow the controller to choose a receiver unitary using the record. By [Orbit.resolved_branch](../checks/SpineOrbit.lean#L26090), a recorded path b of positive probability pᵦ selects the matched basis pair (b,b). Perfect uninterrupted transfer fixes the second gate’s transition probability from this pair to the top. By [Orbit.path_state](../checks/SpineOrbit.lean#L26061), it is exactly pᵦ.

At gap d, [Orbit.feedback_optimal](../checks/SpineOrbit.lean#L26114) gives the maximum mean energy reduction **∑ pᵦ max(0, (2pᵦ − 1)d)**. Flip only when the branch makes excitation more likely than the ground state. With weights 3/4 and 1/4 this gives 3d/8, compared with d/4 [without the record](#can-the-receiver-discharge-the-energy-on-its-own).

At equal weights, [Orbit.split_feedback](../checks/SpineOrbit.lean#L26172) gives zero for every such controller. The intermediate bit and final energy label have four equally likely pairs by [Orbit.split_joint](../checks/SpineOrbit.lean#L26179). Even keeping the final label, clearing the first requires a heat budget of at least kT log 2 by [Orbit.split_clear](../checks/SpineOrbit.lean#L26185) in the [record reset model](../lean/mathlib/Unification/RegistrationHeat/RecordRecovery.lean#L32). This is a separate reset calculation on the pre-feedback joint law. It excludes other side information. It does not account for coherent reversal of the measurement, control costs or a complete engine cycle.

### Does undoing the write restore the transfer?

Write a path label reversibly onto a blank pointer after the first gate. Before undoing that write, let the pointer interact with n fresh two-state auxiliaries. Each auxiliary has weights 1 and r normalized by 1 + r. Its first state leaves the pointer alone and its second applies a phase determined by the written label. Trace out each auxiliary after contact. Here n counts interactions. No elapsed time or uniform average over a period is required.

By [Orbit.pointer_blank](../checks/SpineOrbit.lean#L26211), undoing the write returns the pointer to blank in product with the system at every n. At zero contacts it also restores the system. For r > 0, [Orbit.pointer_transfer](../checks/SpineOrbit.lean#L26247) shows that the limiting target probability is the sum of squared probabilities of the groups of paths with equal phases. The groups that matter can be coarser than the labels stored in memory.

For two opposite signs and the balanced exchange, [Orbit.sign_transfer](../checks/SpineOrbit.lean#L26289) gives **P(hit) = (1 + ((1 − r)/(1 + r))ⁿ)/2**. With r = 1 one contact suffices to reach half. With r = 3 the probabilities at depths zero through three are 1, 1/4, 5/8 and 7/16. The sign alternates while the magnitude of the coherence shrinks. This regime weights the phase-applying branch more heavily.

The [classical feedback calculation](#can-keeping-the-intermediate-record-recover-the-missing-work) keeps a label after measuring it. Here the pointer is coherently uncomputed before the second gate. A blank pointer alone cannot certify that interference returned. Fresh auxiliary preparation, inaccessible outputs and the phase coupling remain assumptions. This calculation assigns no reset heat to those auxiliaries.

### Can one uncertain oscillator parameter replace fresh contacts?

Yes for the limiting ensemble state. Draw one real parameter t from any nonnegative normalized density and hold it fixed throughout a run. At depth n a level Eᵢ carries phase exp(−2πi n t Eᵢ). This uses a count of repetitions and a common phase scale. By [Orbit.held_pointer](../checks/SpineOrbit.lean#L26346), the same operation can act on a reversibly written label. Undoing the write restores a blank pointer and leaves the phase on the system.

By [Orbit.held_entry](../checks/SpineOrbit.lean#L26327), averaging a coherence between levels i and j samples the Fourier transform of the density at n(Eᵢ − Eⱼ). Equal levels retain the coherence. For unequal levels the argument escapes every bounded interval, so the Riemann–Lebesgue lemma gives decay. [Orbit.held_limit](../checks/SpineOrbit.lean#L26367) yields the same limiting cut as [fresh contacts](#does-undoing-the-write-restore-the-transfer) with the corresponding phase classes. No period or independent resampling is needed. The level assignment and the distribution of the unknown parameter remain inputs.

By [Orbit.held_transfer](../checks/SpineOrbit.lean#L26384), perfect transfer tends in the ensemble to the sum of squared level probabilities. [Orbit.held_entropy](../checks/SpineOrbit.lean#L26462) gives the quantum relative entropy of the cut as the limiting entropy gain of the mean state. Meanwhile [Orbit.held_single_entropy](../checks/SpineOrbit.lean#L26469) preserves entropy in each realization and [Orbit.held_echo](../checks/SpineOrbit.lean#L26337) restores the original matrix exactly when the same phase accumulation is reversed. The average alone establishes neither a durable record nor heat export. A single fixed value or a distribution with atoms falls outside this density theorem.

### Can one oscillator parameter reproduce several measurements?

Fix a finite sequence of gates and nonselective measurements. Assign equal levels exactly to basis states with the same label at each stage. Draw a [single parameter](#can-one-uncertain-oscillator-parameter-replace-fresh-contacts) t for the run. Replace each measurement by a reversible rotation with phase −2π n t times the stage level. The same repetition count n applies throughout. Average only after all gates and rotations.

The deciding quantity is the **sum of level differences across the history**. By [Orbit.history_resonance_limit](../checks/SpineOrbit.lean#L26562), contributions with a nonzero sum disappear as n grows. A zero sum can survive even if individual differences are nonzero. For example, [Orbit.shared_reversal](../checks/SpineOrbit.lean#L26695) restores the original state exactly with two opposite spectra and identity gates. Two separate measurements in those same sectors would remove any initial coherence between distinct sectors.

By [Orbit.shared_history](../checks/SpineOrbit.lean#L26675), positive integer multipliers of the stage spectra can always make the limiting mean equal the final sequential measurement state. Each multiplier preserves the labels within its stage. Only finitely many earlier offsets can cancel a new gap. [Orbit.scale_choice](../checks/SpineOrbit.lean#L26621) excludes the corresponding multipliers and [Orbit.scale_history](../checks/SpineOrbit.lean#L26651) repeats that choice for the given finite history. The resulting scales work for every normalized density in the model.

This is an existence result for a designed spectrum. It gives no dynamical selection law, uniform bound on the required scales or convergence rate. Equality of the final density matrix does not produce a durable sequence of outcomes or assign an erasure cost.

### Can one fixed scaling rule work at every finite depth?

At stage l multiply the assigned levels by qˡ. For any fixed sequence of finite level maps, a cancellation involving a nonzero difference at the latest stage gives a nonzero polynomial in q. Earlier stages contribute lower powers. By [Orbit.countable_bad_ratios](../checks/SpineOrbit.lean#L26773), only countably many ratios need exclusion across all finite prefixes. By [Orbit.typical_history](../checks/SpineOrbit.lean#L26854), almost every ratio under an atomless law gives the entropy limit for every fixed prefix. The ratio q stays fixed, while the separate phase parameter t varies between realizations.

There is also a deterministic choice. If each stage has span at most D and distinct levels are at least δ apart, [Orbit.bounded_ratio](../checks/SpineOrbit.lean#L26808) permits **0 < q ≤ δ/(δ + D)**. For b labels, number them from 0 to b − 1 and take q = 1/(1 + b). [Orbit.label_separated](../checks/SpineOrbit.lean#L26877) verifies this conservative choice even when the gates and assignments change. The number of labels can be much smaller than the dimension of the state space.

By [Orbit.shared_gain_limit](../checks/SpineOrbit.lean#L26920), the ensemble entropy change on a horizon pencil tends to the existing measured entropy. [Orbit.shared_ratio_field](../checks/SpineOrbit.lean#L26925) carries that limit into the field equivalence under the same geometry and saturation assumptions. No fresh draw is needed within a history. This does not select the spectrum physically or produce a durable record. The common repetition count tends to infinity for each fixed depth. Decreasing level spacings give no uniform bound on the repetitions needed for deeper histories.

### Can a single phase reproduce every finite measurement depth exactly?

Yes, with a specific preparation and growing frequency range. Draw t uniformly on (0,1] once per realization. Use it at every stage, including across arbitrary intervening unitary gates. Number the b labels from 0 to b − 1. At stage l the level for label j is j bˡ, so the phase angle is −2π t j bˡ. All internal states of a label receive the same phase.

By [Orbit.window_cancel](../checks/SpineOrbit.lean#L26953), averaging the final state over that one parameter removes every nonzero integer harmonic. The first m stages can contribute a total difference of at most bᵐ − 1. The next distinct labels differ by at least bᵐ. Consequently [Orbit.exact_radix](../checks/SpineOrbit.lean#L27067) gives the sequential nonselective measurement state with repetition count one, for every finite depth. The entire density matrix agrees. [Orbit.radix_gain](../checks/SpineOrbit.lean#L27091) transfers this identity to the horizon entropy difference, and [Orbit.radix_field](../checks/SpineOrbit.lean#L27096) uses the same geometry and saturation assumptions as the original field equivalence.

**What does exactness cost?** A binary alphabet uses weights 1, 2, 4, 8 and so on. Ten stages distinguish 1,024 possible words with total span 1,023. By [Orbit.integer_span_bound](../checks/SpineOrbit.lean#L27106), any additive nonnegative integer code distinguishing every length-m word needs total span at least bᵐ − 1. [Orbit.radix_distinct](../checks/SpineOrbit.lean#L27127) and [Orbit.radix_width](../checks/SpineOrbit.lean#L27115) attain it. This counting bound concerns codes for all words. It gives no universal energy or heat bound for a particular quantum process.

The [decreasing scale construction](#can-one-fixed-scaling-rule-work-at-every-finite-depth) allows arbitrary normalized densities and takes a repetition limit at fixed depth. The exact construction assumes a uniform phase and exponentially growing harmonics for b > 1. Neither proves that a physical oscillator generates this spectrum or that an observer obtains durable outcomes from the ensemble.

### Can a fixed reversible update generate the growing harmonics?

Use a two-sided sequence of phases with z(k + 1) = z(k)ᵇ. Shifting the sequence is invertible. Reading just the current coordinate gives the power map by [Orbit.shift_read](../checks/SpineOrbit.lean#L27176). At each stage a state labelled j receives the current phase raised to j. By [Orbit.driven_gate](../checks/SpineOrbit.lean#L27212), the resulting phase is the initial phase raised to j bᵐ at stage m. The power rule and label coupling are fixed. The quantum gates and the label assignments can still vary. With the same uniform initial phase, [Orbit.driven_exact](../checks/SpineOrbit.lean#L27241) reproduces the [exact ensemble state](#can-a-single-phase-reproduce-every-finite-measurement-depth-exactly).

**What must the hidden state retain?** Start with the bᵐ roots of unity. They all reach visible phase 1 after m steps. By [Orbit.hidden_branches](../checks/SpineOrbit.lean#L27256), any reversible implementation must still distinguish those starting points. For b > 1, [Orbit.no_finite_past](../checks/SpineOrbit.lean#L27283) rules out completing a surjective phase observation with a fixed finite alphabet for all depths. This bounds distinguishable states. It does not require infinitely many spatial dimensions or the creation of new information.

The actual shift stores the starting phase m positions behind the current one. [Orbit.past_decode](../checks/SpineOrbit.lean#L27329) recovers the root index from that coordinate. For a uniform draw among the roots, [Orbit.past_clear](../checks/SpineOrbit.lean#L27334) gives a minimum heat budget of kT m log b to clear a finite record of the index while retaining only a finite reading of the final phase. This discrete preparation is a memory test, separate from the continuous uniform phase used for the quantum average. The reversible shift itself requires no such reset in the proof. Access to the full past would change the side information.

The construction assumes the power rule, the initial phase law and access to a two-sided history. It explains how a fixed update generates the schedule, leaving its physical origin and any durable quantum outcomes open.

### Does the reversible shift need a uniform starting phase?

Let the [same reversible shift](#can-a-fixed-reversible-update-generate-the-growing-harmonics) run s times before the first quantum gate. This changes the initial condition seen by the gate sequence. No additional random draws occur. By [Orbit.advanced_run](../checks/SpineOrbit.lean#L27373), the shift multiplies every harmonic by bˢ for b labels.

For **any normalized density** of the starting real phase and b ≥ 2, [Orbit.prepared_limit](../checks/SpineOrbit.lean#L27395) gives convergence to the nonselective measurement state at each fixed finite depth. Every nonzero integer harmonic moves to higher frequency, where its average tends to zero. [Orbit.prepared_budget](../checks/SpineOrbit.lean#L27542) gives the corresponding asymptotic information and flux bounds. [Orbit.prepared_field](../checks/SpineOrbit.lean#L27552) carries the limiting entropy change to the field equivalence under the existing geometry and saturation assumptions.

For **finite mixtures of uniform intervals of width b⁻ˢ**, [Orbit.mixture_exact](../checks/SpineOrbit.lean#L27517) gives exact agreement after s preparatory shifts and every larger number, simultaneously for all finite depths. The intervals may start anywhere and have arbitrary mixture weights. With two labels, for example, any distribution constant on each of eight equal bins of a unit interval works after three shifts. Each bin covers a full phase turn after expansion.

This is a sufficient preparation count. The proof gives no common finite count for general densities. It excludes point masses from the density result. The full phase history remains reversible, and the density matrix describes an ensemble. The calculation does not derive an individual outcome, a preferred direction of the shift or the horizon geometry.

### Can the history grow while the phase is being prepared?

Yes. Fix a normalized starting density P, a finite state space and b ≥ 2 labels. For any positive error tolerance, [Orbit.uniform_depth](../checks/SpineOrbit.lean#L27724) gives one threshold for the number s of preparatory shifts. Beyond it every entry of the mean state agrees with its sequential measurement counterpart to that tolerance, **for every finite depth and every gate and label schedule**. The state space can contain many internal degrees of freedom per label.

For a concrete bound, compare P(t + h) with P(t). If the integral of their absolute difference is at most ε for every 0 < h ≤ b⁻ˢ, then each entry error is at most ε by [Orbit.depth_control](../checks/SpineOrbit.lean#L27708). Averaging over one such interval gives the [exact measured state](#does-the-reversible-shift-need-a-uniform-starting-phase) from every starting point. Translating the initial density by these small amounts changes the mean only slightly. The bound never sums an error per gate.

By [Orbit.uniform_depth_entropy](../checks/SpineOrbit.lean#L27777), the entropy error also tends to zero uniformly in history and depth at fixed finite dimension. [Orbit.moving_registration](../checks/SpineOrbit.lean#L27812) applies this to differences between two endpoints that may both grow with s. It is the discrepancy that vanishes. The target entropies may themselves vary.

This removes the fixed-depth restriction for the expanding phase rule. The threshold may depend on the starting density and the entropy estimate depends on dimension. This gives no finite universal preparation count for all densities and no single-run record. The growing harmonics and reversible shift remain inputs.

### What survives when the visible oscillator returns to the same phase?

For b labels and m steps, sample the coherent evolution at all b^m roots of unity. [Orbit.product_words](../checks/SpineOrbit.lean#L27883) expands the propagator by outcome sequence. Each sequence has its own frequency. [Orbit.readout_from_past](../checks/SpineOrbit.lean#L27993) uses the phase index retained in the reversible shift to separate these amplitudes even though the visible phase ends at one for every sample. The construction needs relative phases across samples. An averaged density matrix alone does not supply them.

[Orbit.readout_recover](../checks/SpineOrbit.lean#L27981) recovers the input from the full joint state. Reading only the word register gives exactly the successive measurement probabilities by [Orbit.readout_marginal](../checks/SpineOrbit.lean#L27987). This separates reversible encoding from the additional physical problem of selecting and stabilizing one record. The model supplies neither an energy source for the controls nor a derivation of their schedule from geometry.

### Can the same rotating source set the phase grid after it supplies energy?

Take two Kerr–Newman levels at angular momenta J and J − m, with entropy and charge fixed. Assume each energy E contributes phase exp(i t E), where t is an inverse-energy parameter. By [Orbit.beat_draw](../checks/SpineOrbit.lean#L28016) their relative phase advances by t d, where d is the finite energy difference. A permitted excitation exchange fixes d. For N samples, [Orbit.matched_beat_readout](../checks/SpineOrbit.lean#L28101) recovers the sequential operators using parameter increments 2π/(N d).

For N ≥ 2 the first harmonic has zero mean by [Orbit.beat_cancel](../checks/SpineOrbit.lean#L28053). Move the pair down by m and suppose the next gap is still positive. With the old spacing the same harmonic has nonzero mean by [Orbit.beat_leak](../checks/SpineOrbit.lean#L28075). It now contributes to the constant coefficient. This failure occurs even for arbitrarily large finite grids. [Orbit.grid_slows](../checks/SpineOrbit.lean#L28090) gives the direction of correction. Using the new, larger spacing restores cancellation by the same theorem at J − m.

This comparison uses a fresh pair of levels after the draw. It assumes coherent phase access and a choice of sampling schedule. It does not construct an autonomous controller, show a horizon produces coherent samples, or rule out other ways of separating the signals.

### Can a phase event replace recalculation of the sampling intervals?

On the [matched ladder](../checks/SpineOrbit.lean#L25302), use N positive-gap transitions with N m ≤ J. At each rung follow the relative phase from one until its Nth power first returns to one. The test only needs the phase and N. [Orbit.trigger_unique](../checks/SpineOrbit.lean#L28162) derives the interval 2π/(N d) for each local gap d. Multiplying the phase increments yields the root grid even as the gaps shrink. [Orbit.trigger_readout](../checks/SpineOrbit.lean#L28193) recovers each history operator for N equal to the number of possible label words.

This assumes ideal return detection, a rung advance at each event and coherent use of the accumulated phases. The event index orders changes. No detector, energetic cost for the controller or irreversible outcome selection has been derived.

### When is 3+1 the most efficient shadow?

The [efficiency conjecture](ONTOLOGY.md#the-folds) asks how cheaply a transfer mode can support the same distinctions. For a reversible phase shift, [Orbit.shadow_capacity](../checks/SpineOrbit.lean#L28259) counts the distinctions left over when all visible phases coincide. Retaining all b^n possible starts requires at least b^n joint record values. An observer willing to forget some starts faces a different requirement.

For K alternatives give each of d directions q distinguishable values per registration. [Orbit.serial_capacity](../checks/SpineOrbit.lean#L28269) gives exactly q^(d t) alternatives over t registrations. For example, 64 alternatives with four values per channel require three registrations in one direction, two in two directions and one in three directions. This counts symbols. It gives no distance between them and no cost in mass.

Combine this independent coding constraint with the [contact chart](#what-changes-when-the-spatial-dimension-varies). [Orbit.chart_minimum](../checks/SpineOrbit.lean#L28230) gives the minimum probe row count and spatial dimension for a single registration as **max(3, ⌈log_q K⌉)** for q ≥ 2 and K positive. [Orbit.three_rows_iff](../checks/SpineOrbit.lean#L28243) shows exactly when three rows suffice. The chart supplies one time coordinate, at least two spatial directions, the origin field test and unbounded comoving information growth with replenished probes. Coding alone does not select three. A two-dimensional horizon section and a universe with two spatial directions are different objects. Comparing their energy costs requires a separate physical law.

### Can a small record organise a relationship across many reversible modes?

Take one fair bit R. Prepare two groups, each with a blank target and any finite number of independent fair bits. In each group add R and the parity of that group's bits to its target modulo two. The operation retains R and the other bits and has an inverse on every input. Each complete group now has parity R. Either group alone looks uniformly random. Together their parities always agree.

[Orbit.paired_information](../checks/SpineOrbit.lean#L28495) gives the general statement for an arbitrary record distribution on a finite abelian group. The two groups share exactly H(R) nats. [Orbit.paired_partial](../checks/SpineOrbit.lean#L28516) proves independence from the entire second group for any observation of the first that ignores even one coordinate. The group sizes can differ. The order of the correlation can grow while the amount of shared information remains fixed.

For a single group, [Orbit.record_partition](../checks/SpineOrbit.lean#L28447) separates two quantities. The record and the full group share H(R). The target and all its masks share log(cardinality) − H(R). A fixed record imposes a definite internal relation but carries no random information between independently prepared groups. A uniform record reverses this allocation.

The thermodynamic distinction is observable in the reset budget. Keeping a full group permits conditional clearing at zero heat by [Orbit.collective_clear](../checks/SpineOrbit.lean#L28306). Keeping only a partial view costs at least kT H(R) by [Orbit.partial_price](../checks/SpineOrbit.lean#L28358). Clearing the controller leaves the encoded information elsewhere. [Orbit.quantum_record_control](../checks/SpineOrbit.lean#L28454) connects a losslessly encoded sequence of measurement outcomes to this classical control operation.

The model assumes independent uniform masks, a blank target in each group and access to a collective sum. It does not derive the interaction, pay for preparing the targets, or bound the number of local operations. The exact efficiency here is shared information per unit of record entropy for a nonconstant record. Energy efficiency and quantum entanglement require separate tests.

### What does it cost to prepare the groups that a record coordinates?

Start with target values U and V, possibly correlated. Add a uniform independent record R to each using the [same reversible coupling](#can-a-small-record-organise-a-relationship-across-many-reversible-modes). Each group also has independent uniform masks. By [Orbit.split_coupling](../checks/SpineOrbit.lean#L28640) and [Orbit.noisy_information](../checks/SpineOrbit.lean#L28657), for q possible record values the mutual information between the complete groups is

**I(out) = log q − H(V − U)** in nats.

Subtracting cancels R. The first shifted target is uniform and independent of the difference. Extending each group with its masks leaves the mutual information unchanged. With one independent uniform target, [Orbit.flat_target_blind](../checks/SpineOrbit.lean#L28711) gives zero. With equal random targets, [Orbit.matched_noise](../checks/SpineOrbit.lean#L28743) gives log q. Two identical uniform targets already share log q nats, so in that case none of the observed group information needs to be newly created.

Suppose preparation takes two independent uniform targets to the joint law of U and V. [Orbit.target_budget](../checks/SpineOrbit.lean#L28687) gives **Q ≥ kT (2 I(out) − I(U,V))**. For independent prepared targets [Orbit.independent_target_budget](../checks/SpineOrbit.lean#L28699) reduces this to **Q ≥ 2 kT I(out)**. Two blank targets attain equality by [Orbit.sharp_target_budget](../checks/SpineOrbit.lean#L28719). For a fair bit this is 2 kT log 2, regardless of how many masks participate.

This is a bound on heat exported in one specified preparation. It excludes the record supply, implementation of the reversible interaction, and any later recovery of the targets. The thermodynamic process here is specified by its endpoints and second law. Attaining equality in that model supplies no finite-rate physical protocol.

### Can the record act one mode at a time while conserving energy?

The simplest controlled addition leaves the control untouched and moves the target by the control value. [Orbit.bare_add_iff](../checks/SpineOrbit.lean#L28773) forces the target energy to be constant if this must conserve their additive energy on every input.

Instead give the target a source level and a complementary load level. On matching labels, add the current control to both labels modulo the alphabet size. Leave unmatched pairs fixed. For the finite Kerr–Newman ladder, [Orbit.local_rotor_gate](../checks/SpineOrbit.lean#L28807) proves that the resulting permutation is unitary and conserves both energy and angular momentum. A contact uses one control and the composite pair, hence three elementary labels. No spatial adjacency is assumed.

Pass the record once, then each of n masks once. [Orbit.local_record](../checks/SpineOrbit.lean#L28794) counts n+1 contacts and recovers the exact collective gate on the matched sector. The source debit depends on the final label by [Orbit.local_rotor_draw](../checks/SpineOrbit.lean#L28820). Modular wrap can return energy. [Orbit.local_information](../checks/SpineOrbit.lean#L28909) gives the [same group correlation](#can-a-small-record-organise-a-relationship-across-many-reversible-modes) when only the load and masks are read.

Even with arbitrary reuse of intermediate values, a binary scalar computation of this blank-target function needs at least ⌈log₂(n+1)⌉ layers by [Orbit.blank_depth](../checks/SpineOrbit.lean#L28886). This counts dependency layers. It imposes no duration on them and gives no general lower bound for all ways to correlate groups.

The compensating source carries a copy of the final load label. With at least one mask, [Orbit.matched_distribution](../checks/SpineOrbit.lean#L28919) gives a uniform common label even for a fixed controller. By [Orbit.matched_clear](../checks/SpineOrbit.lean#L28935) the minimum heat budget for jointly clearing the pair in isolation is kT log q, since there is just one random label. This accounting excludes the rest of the group, any recovery by running the contacts backwards and the work of restoring the physical source. It should not be added automatically to the [target preparation budget](#what-does-it-cost-to-prepare-the-groups-that-a-record-coordinates).

### Can one fixed update coordinate the modes and select a quantum measurement?

Arrange the controls in a ring. At each change, the control at the contact acts on the [matched pair](#can-the-record-act-one-mode-at-a-time-while-conserving-energy) and the ring shifts by one position. [Orbit.wheel_rotor](../checks/SpineOrbit.lean#L29007) proves unitarity and conservation of the model energy and angular momentum. The order and contents of the controls are prepared once. A circuit restores the control ring and adds its sum to both matched labels. [Orbit.wheel_phase](../checks/SpineOrbit.lean#L28990) makes the pair output independent of the starting offset at circuit boundaries.

Prepare two rings with a common record R and independent uniform masks. Read the load and masks of each after k of its own circuits, excluding the record slot. [Orbit.lap_information](../checks/SpineOrbit.lean#L29093) gives **I = H(k R)** where k R means repeated addition. For the cyclic alphabet of size N, [Orbit.lap_loss_return](../checks/SpineOrbit.lean#L29105) gives zero at N and H(R) at N+1. The underlying record survives throughout. For a fair binary record this alternates between one bit and zero. The two rings can have different lengths and the comparison uses equal circuit counts.

For a separate quantum readout, let s be the ring sum modulo N and start the pair at zero. Couple a probe label a to load z by the phase exp(2π i a z / N). By [Orbit.lap_dephase](../checks/SpineOrbit.lean#L29137), averaging uniformly over circuit counts 0 through N−1 preserves the matrix entry for a and b exactly when a s = b s modulo N. By [Orbit.lap_measurement_iff](../checks/SpineOrbit.lean#L29155) this gives the intended channel precisely when the multiplication distinguishes the labels used. For N = 4 and s = 2, labels 0 and 2 remain coherent. A zero sum preserves every entry.

The fixed update removes the need to choose each successive contact externally. It does not derive the ring architecture, the phase coupling or the uniform sampling law. The probe operation is separate from the conserved ring update. Recurrence alone cannot stabilise an irreversible record.

### Which observers recover dephasing without a uniform load assumption?

For the [contact ring](#can-one-fixed-update-coordinate-the-modes-and-select-a-quantum-measurement), let s be the sum of its controls modulo N. From any matched starting label b the load after k circuits is b + k s. Keep the specified phase coupling and suppose multiplication by s separates the labels used by the probe.

* **One trajectory.** For two different labels with difference a, put g = |exp(2π i a s/N) − 1|. By [Orbit.orbit_window](../checks/SpineOrbit.lean#L29322) the residual multiplier after averaging T consecutive circuits is at most 2/(T g) for positive T. [Orbit.orbit_channel_limit](../checks/SpineOrbit.lean#L29344) gives entrywise convergence from every b. Small gaps require longer windows for this guarantee.
* **No preferred starting circuit.** [Orbit.observer_measurement](../checks/SpineOrbit.lean#L29422) derives the same channel exactly for any normalized complex-linear readout unchanged by shifting N-periodic signals by one circuit. Averaging the first N entries gives an explicit example. Restricting shift invariance to periodic inputs matters because a linear ramp and its shift differ by a constant.
* **An ensemble.** [Orbit.steady_measurement](../checks/SpineOrbit.lean#L29282) applies whenever the load distribution is unchanged by a circuit. It can weight different orbits unequally. [Orbit.fixed_channel_iff](../checks/SpineOrbit.lean#L29264) gives a converse test with all cyclic labels. The channel output must already be unchanged by pinching according to the effective labels a s. [Orbit.load_residual](../checks/SpineOrbit.lean#L29237) bounds the error when stationarity is approximate.

The observer receives a sequence of conjugations of the same input matrix at successive load values. This differs from repeatedly applying the gates to one evolving probe. The ring supplies the phase progression. Why a physical observer uses a shift-invariant readout or retains a single outcome is a separate dynamical question.

### What happens if the same quantum probe remains attached?

At each [ring update](#can-one-fixed-update-coordinate-the-modes-and-select-a-quantum-measurement), multiply a probe basis amplitude with label a by exp(2π i a Δz/N), where Δz is the change in the load label. [Orbit.phase_power](../checks/SpineOrbit.lean#L29475) shows that intermediate phases cancel. [Orbit.probe_conservation](../checks/SpineOrbit.lean#L29587) verifies the joint unitary including the probe, with the assigned diagonal energy and angular momentum. The interaction law matters. For a three-level ring starting at zero and advancing by one, accumulating phases from the current load before each step yields multipliers 1, 1 and exp(2π i/3) at the first three sample counts. Their sum is nonzero by [Orbit.raw_survives_three](../checks/SpineOrbit.lean#L29719).

Prepare one control slot in an equal-amplitude superposition of the N labels, all other slots at zero, and the source and load in the same definite level. The joint input is normalized by [Orbit.seed_density](../checks/SpineOrbit.lean#L29697) and has the prescribed probe marginal by [Orbit.seed_input](../checks/SpineOrbit.lean#L29709). Keep the probe attached and evolve the entire state. [Orbit.persistent_reduction](../checks/SpineOrbit.lean#L29647) gives the exact rule after k circuits. An entry between labels a and b survives precisely when k a = k b modulo N.

* After one circuit [Orbit.probe_first_lap](../checks/SpineOrbit.lean#L29675) gives the measurement dephasing channel by taking the partial trace alone.
* After N circuits [Orbit.probe_revival](../checks/SpineOrbit.lean#L29679) returns the complete joint state, including all the original coherences.

The uniform weights now enter through the prepared ring state. There is no random observation time or replacement of the probe. The model still supplies the preparation and phase coupling. It gives a reversible first distinction. It does not derive a durable outcome, a preparation cost or a horizon geometry.

### Which distinctions survive the return of the ring?

After the [first circuit](#what-happens-if-the-same-quantum-probe-remains-attached), choose a grouping g of the labels. For example, on four labels group 0 with 2 and 1 with 3. A Fourier readout on the ring can write g(a) into a separate memory. [Orbit.projection_local](../checks/SpineOrbit.lean#L29788) shows that the projectors act identically on every probe coordinate. [Orbit.archive_norm](../checks/SpineOrbit.lean#L30002) verifies the write on the prepared subspace and [Orbit.archive_probability](../checks/SpineOrbit.lean#L29978) gives its Born probabilities.

Leave the memory alone while the ring and probe keep interacting. By [Orbit.held_probe_entry](../checks/SpineOrbit.lean#L29953), after r total circuits including the first, the original entry between labels a and b is retained when **g(a) = g(b) and r a = r b modulo N**, and is zero otherwise. At r = N the second test always passes. [Orbit.held_return](../checks/SpineOrbit.lean#L29948) restores the original ring preparation with only the grouping left on the probe. For the four-label example, 0 and 2 can interfere again while 0 and 1 remain separated.

The full coherent state after the write still determines the input by [Orbit.archived_recovery](../checks/SpineOrbit.lean#L30041). Persistence here relies on keeping the memory outside the returning interaction. This construction supplies neither a physical reason for that isolation nor a selection of one outcome. Energy conservation of the original ring update does not establish energy conservation of this extra write.

If the stored value is used as a classical record, [Orbit.archive_price](../checks/SpineOrbit.lean#L30024) gives the heat threshold for resetting it without side information. [Orbit.archive_full_price](../checks/SpineOrbit.lean#L30034) shows that grouping lowers the entropy strictly when it merges distinct outcomes of positive probability.

### How long does a moving record protect a distinction?

**Finite quantum line.** Write the [grouped Fourier label](#which-distinctions-survive-the-return-of-the-ring) at slot zero of M slots. Each step moves every slot forward by one. Only the returning symbol can be rewritten. The transfer rule constrains which matrix entries can be nonzero. It allows arbitrary step-dependent phases and interactions at the port.

For t < M, [Orbit.sent_distribution](../checks/SpineOrbit.lean#L30173) locates the original Born distribution at slot t. By [Orbit.sent_protected](../checks/SpineOrbit.lean#L30167), after tracing out the line the entire remaining system has the same state whether or not the input was first pinched by the retained grouping. This excludes sensitivity to the original cross-group coherences. Later controls can still create fresh coherence. At step M the guarantee can fail. [Orbit.port_recovery](../checks/SpineOrbit.lean#L30290) gives a unitary exchange that transfers the complete quantum state of an initially occupied symbol to a blank receiver. This is a sharp example for the transport rule, not a claim that every Fourier archive spontaneously recoheres.

**Infinite classical line.** Put a reversible collision at the origin and move all symbols one position to the right. The whole update has an explicit inverse. Keep the port state and all symbols at positions at most zero. [Orbit.incoming_step](../checks/SpineOrbit.lean#L30338) proves this view evolves autonomously. An emitted symbol never reaches the port again. [Orbit.emitted_location](../checks/SpineOrbit.lean#L30393) locates the ith emission at position t − i after t contacts, counting emissions from zero.

[Orbit.open_history_count](../checks/SpineOrbit.lean#L30406) identifies the possible local pasts of each present state with all length-t words over the alphabet. With q labels there are q^t such pasts. The outgoing word restores the missing distinctions. [Orbit.emitted_price](../checks/SpineOrbit.lean#L30428) prices clearing that word given a sufficient later record, using the actual distribution. The count alone implies no positive heat per step. No clearing takes place in the reversible transport itself.

Directed transport and the choice of accessible side supply the asymmetry. The [infinite quantum line](#what-can-an-observer-see-after-a-quantum-record-escapes) lifts this classical collision rule to a unitary. The origin of the direction and individual outcome selection remain open.

### What can an observer see after a quantum record escapes?

Give each configuration of the [two-sided line](#how-long-does-a-moving-record-protect-a-distinction) an orthogonal basis vector. The Hilbert space consists of square-summable complex amplitudes over all configurations. The basis permutation lifts to a unitary by [Orbit.line_basis](../checks/SpineOrbit.lean#L30511). An incoming observable is a bounded linear operator acting on the port and incoming half-line with the identity on the outgoing side. Its matrix elements vanish between different outgoing strings and otherwise depend only on the two incoming states.

**A visible distinction disappears locally.** Start with a blank line and two port labels a and b. The normalized sum and difference of their basis vectors are orthogonal. Swapping the labels at the port is a symmetric observable with eigenvalues +1 and −1 by [Orbit.port_distinguishes](../checks/SpineOrbit.lean#L30660). After exchanging the port with the incoming symbol and moving the line by one place, [Orbit.pair_hidden](../checks/SpineOrbit.lean#L30668) gives identical expectations for both states for every incoming observable at every later step.

**How much can escape?** For any bijective basis collision, fix a contact count t and a common local endpoint. The inverse collision reconstructs one starting configuration for each possible emitted word. All start with the same blank outgoing side. For an alphabet of size q these vectors span q^t dimensions. [Orbit.hidden_superpositions](../checks/SpineOrbit.lean#L30753) shows that every normalized superposition in this space has the same later incoming expectations. More generally, [Orbit.packet_pinching](../checks/SpineOrbit.lean#L30588) removes cross terms between distinct emitted words for finite packets, while allowing interference within each word class.

No sampling law is needed. The direction, unlimited outgoing line and access restriction are assumptions. This result concerns a permutation unitary on configuration amplitudes. It does not derive a general quantum collision Hamiltonian or tie the line to a gravitational horizon. [Orbit.line_readback](../checks/SpineOrbit.lean#L30790) restores the original predictions with global inverse access. Local indistinguishability supplies no selection of a single outcome and incurs no reset heat by itself.

### What can one record coordinate?

A central port controls a reversible swap on each of two outgoing lanes. After n iterations each side carries n copies of the same label. For a random input let H be the entropy of its label. Each copy carries H and the joint record on one side also carries H. Their difference in aggregate, (n − 1) H, is the total correlation proved in [Orbit.ray_redundancy](../checks/SpineOrbit.lean#L31084). This measures repetition. It gives no evidence that the correlations require all n sites to detect.

**What does it cost?** With no side information the ideal joint clearing threshold for that side is kT H by [Orbit.copies_price](../checks/SpineOrbit.lean#L31031). Keep one opposite copy and the conditional threshold falls to zero by [Orbit.copy_side_price](../checks/SpineOrbit.lean#L31042). The prepared blank links are a resource. For a given symbol with excess energy ΔE above blank, the two sides store 2n ΔE by [Orbit.ray_energy](../checks/SpineOrbit.lean#L31057). At positive gap a fixed budget limits propagation. The model supplies neither an energy source nor a reset protocol.

**What becomes invisible?** For two port inputs with distinct labels, [Orbit.ray_threshold](../checks/SpineOrbit.lean#L30977) constructs an interference observable exactly when the accessible links include the entire interval [−n,n). For a window [−r,r), all such cross terms vanish when n exceeds r by [Orbit.rail_dephase](../checks/SpineOrbit.lean#L31003). This happens under both the update and its inverse from the same blank preparation. The global dynamics remain reversible. The preparation picks a special state and leaves the orientation of time open.

### Can a rotating source pay for local loss of interference?

Hold entropy S > 0 and charge Q fixed. Start at angular momentum J ≥ 0. Write D = E(S,J,Q) − E(S,0,Q) for the available drop on the nonnegative branch of the Kerr–Newman energy curve. One iteration fills two more links at excess energy ΔE ≥ 0 each. Require the source energy plus the actual accumulated link energy to stay constant at every index.

**The schedule is determined.** By [Orbit.rail_supply_iff](../checks/SpineOrbit.lean#L31125), a unique sequence of spins in [0,J] exists exactly when 2N ΔE ≤ D. Continuity supplies each intermediate spin and strict monotonicity fixes it. At positive gap, [Orbit.funded_spin_accelerates](../checks/SpineOrbit.lean#L31173) forces each angular withdrawal to exceed the previous one. Thus a repeated fixed angular transfer cannot pay even two equal positive bills exactly. The comparison concerns consecutive copying steps in the model and uses no elapsed time.

**The visibility threshold is sharp.** Take two distinct labels of equal energy. A common schedule can carry their records beyond the window [−r,r) exactly when 2(r + 1) ΔE ≤ D by [Orbit.funded_visibility](../checks/SpineOrbit.lean#L31207). The first missing link suffices. At zero gap energy alone imposes no limit. The entropy cost of clearing the record remains a separate question.

[Orbit.funded_gate](../checks/SpineOrbit.lean#L31195) uses the resulting levels in the finite unitary of [Orbit.track_unit](../checks/SpineOrbit.lean#L25209). Its cyclic return undoes the net energy transfer. This checks conservation on the level indices. The calculation does not construct a local Hamiltonian coupling the source to the links, account for where the angular momentum goes, or derive the horizon geometry.

### Can a small record require many physical states?

Yes, if the same carrier must also transport angular momentum. Use the schedule in [Orbit.rail_supply_iff](../checks/SpineOrbit.lean#L31125). At index i the source keeps its label b, moves to i + 1 and writes (i,b) onto both blank tokens. The reverse input restores the original state. All unmatched inputs stay fixed. This is one local permutation for all steps. [Orbit.draw_unitary](../checks/SpineOrbit.lean#L31306) and [Orbit.draw_commutes](../checks/SpineOrbit.lean#L31310) verify unitarity and conservation on the whole finite contact space.

Give each token half the change in source energy and half the angular withdrawal. The existing reversible line carries each pair away together. [Orbit.spin_receipt](../checks/SpineOrbit.lean#L31397) checks the values on the actual emitted symbols. [Orbit.spin_pinches](../checks/SpineOrbit.lean#L31340) rules out interference between distinct labels for observers confined to incoming modes and the source after the first emission.

**Capacity and information separate.** For a positive energy gap the angular withdrawals increase strictly. If each token alone reveals both its label and its angular contribution, [Orbit.spin_alphabet](../checks/SpineOrbit.lean#L31373) requires at least N times the number of labels in the carrier alphabet. Our occupied symbols attain that count, with a separate blank. At a fixed positive length the index sequence is deterministic. By [Orbit.spin_word_entropy](../checks/SpineOrbit.lean#L31389) the entire word has only the entropy of the initial label. For example, ten equal-energy emissions of a fair binary label require at least twenty occupied token states while the word contains one bit of uncertainty.

The model assumes an equal split, engineered token levels and a fresh incoming line. It uses a single line of pairs, without a derivation of opposite spatial propagation. The conserved angular quantity is one scalar component. The construction leaves the microscopic Hamiltonian and horizon geometry open.

### Which transition does the rotating source allow?

Keep a definite label and ask which pair of identical occupied tokens can replace two blanks. Every occupied token has the same positive energy ΔE. The source must fall by one level to supply 2ΔE. Its angular withdrawals increase strictly along the funded path, so only one token index balances angular momentum. [Orbit.mode_select](../checks/SpineOrbit.lean#L31552) proves both directions. It leaves asymmetric outputs and changes of label outside the comparison.

**Continuous interaction.** Let U exchange the matched states. The projection P = (I − U)/2 isolates the component that changes sign. Choose the interaction Hamiltonian dP. Its evolution I + (exp(−itd) − 1)P satisfies the Schrödinger equation by [Orbit.mode_evolution](../checks/SpineOrbit.lean#L31484). It preserves both charges throughout the turn by [Orbit.mode_conserves](../checks/SpineOrbit.lean#L31461). The probability of writing the pair is (1 − cos(td))/2 by [Orbit.mode_probability](../checks/SpineOrbit.lean#L31539). At phase π, [Orbit.mode_half](../checks/SpineOrbit.lean#L31500) recovers the exact gate used in the transport proof. Continuing the same isolated interaction to phase 2π would undo it.

**What sets the phase?** Every consecutive pair of funded source levels has the same energy difference d = 2ΔE despite unequal angular withdrawals. [Orbit.mode_rotor](../checks/SpineOrbit.lean#L31578) identifies the rotor beat at each step and proves the first exact transfer at π/d when that relative phase drives P. The parameter t measures action in inverse energy units. The identification of the interaction strength with the level gap is a choice. Conservation alone would also permit a different strength or zero coupling. A mechanism moving fresh blanks into contact at the right phase remains open.

### Does a record need a precisely timed half turn?

For loss of label coherence, no. Feed the same oscillator a fresh blank pair at each contact and trace out the pair afterwards. Let tₖ be any prescribed sequence of contact parameters. At every active level the write probability is pₖ = (1 − cos(d tₖ))/2 by [Orbit.chance_actual](../checks/SpineOrbit.lean#L31749). Only the blank outcome can leave a cross term between different labels, since any occupied pair distinguishes them.

**The exact residual.** Trace out the source index too. Split the initial off-diagonal entry between two labels into A from active levels and T from the terminal level. After n contacts the entry equals T + A ∏ₖ₌₀ⁿ⁻¹ (1 − pₖ) by [Orbit.series_cross](../checks/SpineOrbit.lean#L31724). Even an unlimited supply of fresh pairs leaves T intact. The proof uses the partial trace of the continuous unitary on each input, with no assumption that an outcome is sampled.

**The threshold.** If T = 0 and A is nonzero, [Orbit.series_dephase_iff](../checks/SpineOrbit.lean#L31821) gives an equivalence. The entry tends to zero exactly when some pₖ equals one or the sum of pₖ diverges. A fixed probability of one half gives a factor of 2⁻ⁿ. Probabilities 1/(k + 2)² leave a nonzero residual. The sum here is over the conditional chances while the source remains active. A finite source need never emit infinitely many pairs.

This removes the requirement for an exact half turn for asymptotic loss of local interference. It still assumes fresh blanks and inaccessible output. It does not derive transport, a selected outcome or a unique time direction.

### Can one reversible phase history drive dephasing?

The two-sided history shifts reversibly. Its visible phase z squares on each shift, so one initial history fixes every contact. [Orbit.history_gate](../checks/SpineOrbit.lean#L31863) uses the inverse visible phase on the odd mode of the contact. The principal argument is a signed parameter for this rotation. No distribution over phases or independently specified sequence of durations enters.

Let pₙ be the write probability at the next active contact after n shifts. By [Orbit.history_product](../checks/SpineOrbit.lean#L31890), 4ⁿ p₀ times the remaining coherence multiplier equals pₙ. For z ≠ 1 this bounds the multiplier by 4⁻ⁿ / p₀. Convergence can be slow near identity. Exact extinction by n contacts occurs exactly when z raised to 2ⁿ equals one by [Orbit.history_finite](../checks/SpineOrbit.lean#L31941). At z = 1 all write probabilities vanish and the initial coherence survives.

**One source of a nonidentity phase.** Compare two positive gaps g and e on the fixed-entropy rotating source curve for consecutive equal angular withdrawals. At one full return of g the reference phase is one. The second phase is exp(2πi e/g). The strict taper 0 < e < g rules out identity. [Orbit.rotor_history](../checks/SpineOrbit.lean#L31980) connects this difference to decay of the reduced label cross term, with zero initial contribution on the exhausted level.

These gaps initialize the controller. They are distinct from the constant energy bills on a funded record path, which require unequal angular withdrawals. The choice of return event, doubling rule and coupling to fresh pairs are inputs. This construction does not show that the source spontaneously generates the controller or transports the outgoing records.

### Do ordinary oscillator returns suffice?

Yes, in the fresh-pair model. Take two fixed positive energy gaps g and e with e < g. At each return of the first phase to one, read the other phase. [Orbit.return_clock](../checks/SpineOrbit.lean#L32097) proves these events skip no intervening return. The second phase advances by z = exp(2πi e/g) at each event. Starting at offset a, the contact uses the inverse of a zⁿ on its odd mode. [Orbit.rotor_returns](../checks/SpineOrbit.lean#L32147) derives this sequence and local decay from the two fixed gaps given by consecutive equal angular withdrawals. This proof uses neither doubling nor a random phase law.

**What is averaged?** The write probability conditional on an active level is (1 − Re(a zⁿ))/2. A finite geometric sum gives the error bound in [Orbit.orbit_discrepancy](../checks/SpineOrbit.lean#L32025). For every z ≠ 1 the mean tends to one half, including for periodic rotations. This counts opportunities while active. It gives no claim of unbounded emissions from a finite source or a uniform distribution of all phases.

**When does coherence survive?** With an initially visible cross term and no terminal contribution, only z = 1 together with a = 1 prevents decay. At equal frequencies a fixed nonzero offset can still produce repeated partial writes. For z ≠ 1 the multiplier is at most exp(1/‖z − 1‖ − n/2). Near synchronisation this estimate may take many events to become informative.

The reference return selects the contact event and the relative phase controls its unitary. Both are model assumptions. The signed argument divided by the coupling represents a rotation. It need not measure elapsed duration. The model still needs fresh carriers and inaccessible output. The two gaps parameterise the controller and are not recalculated as a source discharges.

### What does the label gain when a rotating source drives dephasing?

Let ρ be any input label density matrix and Δρ its diagonal part. Prepare the source at any one active level. Trace out each outgoing pair and finally the source index. [Orbit.spin_mixture](../checks/SpineOrbit.lean#L32241) gives the entire reduced matrix after n contacts,

ρₙ = qₙ ρ + (1 − qₙ) Δρ,

where qₙ is the product of the conditional no-write probabilities. This holds for arbitrary contact parameters. The population proof in [Orbit.channel_population](../checks/SpineOrbit.lean#L32214) uses the isometry of a blank contact and the fact that its local gate preserves the label.

**Entropy accounting.** At every finite stage [Orbit.label_residual](../checks/SpineOrbit.lean#L32296) gives S(ρₙ) − S(ρ) + D(ρₙ ∥ Δρ) = D(ρ ∥ Δρ). For any energy diagonal in this basis, [Orbit.label_gibbs](../checks/SpineOrbit.lean#L32318) proves that the mean label energy is unchanged and the entropy gain equals D(ρ ∥ γ) − D(ρₙ ∥ γ) for the corresponding Gibbs reference γ. The identity concerns the reduced label. It does not measure exported heat or pay for the carriers.

**The limit.** With the ordinary returns of the two fixed controller gaps, [Orbit.rotor_entropy](../checks/SpineOrbit.lean#L32338) gives a limiting gain of D(ρ ∥ Δρ) for every initial phase offset. This is positive precisely when some off-diagonal entry was nonzero. The result requires no input purity or thermal population assumption. Initial coherence already on the exhausted source level is outside this preparation and can survive by [Orbit.terminal_cross](../checks/SpineOrbit.lean#L31711).

### Where does the source energy go during partial registration?

Trace the source and label out of the joint quantum state immediately after each contact. Evaluate the pair’s energy on this reduced matrix and sum over outgoing pairs. [Orbit.carrier_total](../checks/SpineOrbit.lean#L32419) equates this sum to the decrease in mean source energy for every finite ladder and contact sequence. Using source angular momentum in the same proof accounts for that scalar charge too.

**One available transition.** Write g for its positive energy drop, Qₙ for cumulative mean energy in the outgoing pairs and Δρ for the diagonal part of the input label state. Then [Orbit.paid_mixture](../checks/SpineOrbit.lean#L32524) gives

ρₙ = (1 − Qₙ/g) ρ + (Qₙ/g) Δρ.

For example, after transferring half the gap in expectation, each off-diagonal entry is half its original value. The entropy gain need not be half its limiting value. A diagonal input has zero gain even while energy leaves the source. With the two fixed controller frequencies, [Orbit.rotor_pair_limit](../checks/SpineOrbit.lean#L32548) gives simultaneous limits Qₙ → g and S(ρₙ) − S(ρ) → D(ρ ∥ Δρ).

**More levels.** [Orbit.first_sent](../checks/SpineOrbit.lean#L32489) uses the indicator of source level zero as the charge. The outgoing carriers then count the first transition only. Its expectation is the pinching weight 1 − qₙ. Later transitions can carry additional energy. The calculation tracks energy in the emitted pairs and makes no assumption that they thermalise. Identifying this energy with heat or a memory reset cost would require further dynamics.

### What information leaves in one outgoing pair?

Start with a definite active source level, any label density matrix ρ and a fresh pair. Trace out the source and the label after the interaction. [Orbit.pair_diagonal](../checks/SpineOrbit.lean#L32695) gives the whole remaining matrix. It has a blank outcome of weight 1 − p and a matching pair for each label b of weight p ρᵦᵦ. Here p = (1 − cos(td))/2. There are no off-diagonal entries even if ρ had coherence.

**One joint record.** [Orbit.emitted_entropy](../checks/SpineOrbit.lean#L32724) gives S(pair) = h(p) + p H(diag ρ), with binary entropy h and natural logarithms. For a fair binary label and p = 1/2, the probabilities are 1/2, 1/4 and 1/4. The pair carries 1.5 bits. The write flag accounts for one bit and the conditional label accounts for half a bit on average. The two tokens repeat the label.

**Reset accounting.** In the classical clearing criterion, [Orbit.pair_reset](../checks/SpineOrbit.lean#L32738) gives kT S(pair) without side information. Keeping a separate write flag reduces the threshold to kT p H(diag ρ) by [Orbit.pair_flag_reset](../checks/SpineOrbit.lean#L32747). The flag is still present. Neither result identifies the energy already on the pair with heat. They concern an ideal clearing task on the observed distribution. They supply no bath dynamics or recycling protocol. Entropies of successive pairs cannot in general be added because their labels can be correlated.

### Has the order of writing become a classical record?

Retain both outgoing pairs from two contacts. Start with one available transition and a definite label. The early history writes in the first slot and leaves the second blank. The late history leaves the first blank and writes in the second. Both end with the same exhausted source and the same label. Tracing them out leaves interference between the two histories.

By [Orbit.slot_strength](../checks/SpineOrbit.lean#L32880) the squared magnitude of this matrix entry is p₁(1 − p₁)p₂, with p₂ the second write probability conditional on the first attempt leaving the source active. The early slot alone is diagonal by [Orbit.first_diagonal](../checks/SpineOrbit.lean#L32916). Dephasing the joint state across the two values of the early flag preserves both individual density matrices by [Orbit.slot_marginals](../checks/SpineOrbit.lean#L32931). Yet [Orbit.slot_entropy_rise](../checks/SpineOrbit.lean#L32886) proves a strict increase in joint von Neumann entropy whenever both histories are possible.

**A concrete test.** At a quarter turn followed by a half turn, p₁ = 1/2 and p₂ = 1. [Orbit.slot_witness](../checks/SpineOrbit.lean#L32947) gives a squared cross term of 1/4 before flag pinching and positive relative entropy to the pinched state. No measurement confined to either individual slot can distinguish these two states. Their difference lies in correlations.

The slot indices order two interactions. They do not measure elapsed time. The flag pinching is an additional registration operation in this comparison. The reversible contacts alone have left the write location coherent. This limits what one can infer about an arrow of time from the single-pair result in [Orbit.emitted_entropy](../checks/SpineOrbit.lean#L32724).

### Can an oscillator register which contact wrote the record?

Take the coherent pair of slots in [Orbit.slot_witness](../checks/SpineOrbit.lean#L32947). Reversibly encode whether the first slot is occupied into a blank auxiliary flag. Let the spin contact act on that flag, retaining the two slots as spectators. Apply the inverse encoding. [Orbit.flag_reuse](../checks/SpineOrbit.lean#L33128) proves that the flag returns to its blank state in product with the observed output. This makes the flag reusable. The outgoing carriers are still excluded from observation.

**What changes?** The calculation keeps every cross term in the encoding. By [Orbit.flag_mixture](../checks/SpineOrbit.lean#L33014) the channel on the two slots is qₙ times the identity channel plus (1 − qₙ) times pinching across the early flag. It preserves coherence within each class. A half turn implements the full operation by [Orbit.flag_half_turn](../checks/SpineOrbit.lean#L33118). At any intermediate stage, the squared interference between an early and a late write is qₙ² p₁(1 − p₁)p₂.

**What becomes durable locally?** For ordinary returns of the two fixed rotating-source gaps, [Orbit.slot_read_rotor](../checks/SpineOrbit.lean#L33085) proves that this interference tends to zero while both individual slot states stay unchanged at every step. If both histories have positive weight, the joint entropy gain tends to the strictly positive relative entropy to the flag-pinched state. This changes correlations even when neither local state reveals the change.

The flag observable and its reversible encoding are chosen. The model requires a separate active source for the probe, fresh pairs, return-triggered coupling and restricted access to the emitted carriers. It supplies no irreversible global collapse, unique outcome or preferred time orientation.

### Which physical coupling can read the write location?

Consider one available transition with level drop g. Let each slot carry the charge of its two emitted tokens. A balanced two-state probe accumulates phase u(l E₁ + r E₂) on one of its components. Here l and r are its sensitivities to the two slot energies. The gate is unitary and preserves every diagonal carrier energy. The probe preparation is given in [Orbit.pointer_ready](../checks/SpineOrbit.lean#L33373) and its action in [Orbit.pointer_action](../checks/SpineOrbit.lean#L33368).

**Equal sensitivities.** The two-slot state connects only configurations of equal total emitted charge by [Orbit.supported_charge](../checks/SpineOrbit.lean#L33196). Consequently a probe of the total energy alone leaves the entire state unchanged for every u by [Orbit.equal_blind](../checks/SpineOrbit.lean#L33222). This covers all its entries, including the early/late interference.

**Unequal sensitivities.** The relative phase is θ = u(l − r)g. With the probe discarded, the squared cross term acquires the factor (1 + cos θ)/2. At θ = π the two pointer states are orthogonal. [Orbit.contrast_read](../checks/SpineOrbit.lean#L33242) derives exactly the operation used in [Orbit.slot_entropy_rise](../checks/SpineOrbit.lean#L32886) by coupling to the carrier energies. The local case l = 1, r = 0 needs access only to the first slot. For cos θ < 1, repeated fresh probes converge to the same reduced state by [Orbit.contrast_limit](../checks/SpineOrbit.lean#L33311).

The different sensitivities are a physical input. The calculation does not derive locality or supply fresh coherent probes. The full interaction remains reversible. It explains how the write location becomes accessible to a probe while the individual slot states can stay unchanged.

### Does dephasing imply that a probe holds a readable record?

No. Fix the two-slot input and the same interaction at relative phase π. Compare a pure balanced probe with the Gibbs state of two equal-energy levels. Both have control probabilities 1/2 and 1/2. By [Orbit.flat_slot](../checks/SpineOrbit.lean#L33491) their reduced action on the slots is identical. Both remove the early/late cross term.

**What can the probe tell us?** By [Orbit.readable_iff](../checks/SpineOrbit.lean#L33453) two basis inputs give distinct probe states exactly when the phase factors differ and the probe initially has coherence between its control states. For a pure balanced probe the two conditional vectors at π are orthogonal by [Orbit.charge_pointer](../checks/SpineOrbit.lean#L33355). For the flat Gibbs probe, [Orbit.flat_blind](../checks/SpineOrbit.lean#L33429) gives the same output state for every input. An observer confined to that probe cannot infer the write location.

**Where did the entropy go?** The flat probe and system begin in a product state. The joint entropy is conserved and the probe entropy stays fixed. The system’s entropy gain therefore equals the final quantum mutual information by [Orbit.flat_information](../checks/SpineOrbit.lean#L33481). This is strictly positive when both write locations are possible. The correlations permit joint recovery even after pinching the control bit by [Orbit.flat_recover](../checks/SpineOrbit.lean#L33523). The bit identifies the applied phase operation. It carries no readable distinction between the two definite write locations.

This separates three tests for the proposed arrow of time. Local loss of interference, a readable record elsewhere and permanent loss of joint recovery each require their own evidence.

### Where can a record be hidden when the probe alone is blind?

Give the probe a reference partner that purifies its initial mixed state. Only the probe interacts with the system. [Orbit.bell_flat](../checks/SpineOrbit.lean#L33591) constructs a two-state example. The main result holds for every finite reference and every pure extension with the specified probe marginal.

**The overlap test.** By [Orbit.purified_channel](../checks/SpineOrbit.lean#L33610), the factor multiplying a system cross term equals the overlap of the two conditional probe-reference vectors. At differential phase π the maximally mixed probe yields orthogonal joint states for definite early and late inputs. The probe alone has the same density matrix in both cases, as does the reference alone. The record is accessible through a joint measurement by [Orbit.hidden_location](../checks/SpineOrbit.lean#L33778).

**What control pinching removes.** Pinching the probe control bit makes the two conditional joint states identical. Each starts pure and its entropy rises by log 2 nats, one bit. This is a conditional entropy increase, independent of how often the early and late alternatives occur. It is not a claim about a bit of heat or about unconditional information for an arbitrary prior.

This complements [Orbit.flat_recover](../checks/SpineOrbit.lean#L33523). With the reference ignored, the probe and system still allow phase correction after control pinching. With the system excluded, the probe and reference have lost their ability to report the write location. Different access sets support different tasks. A physical reference and joint access must be specified before attributing a readable record to these correlations.

### Can an entire distinction disappear while the average state stays fixed?

Yes. Couple the purified probe to the energy of the first slot. Its two possible inputs are occupied and blank. In the two-contact experiment the first write has probability p = (1 − cos(td))/2 by [Orbit.attempt_push](../checks/SpineOrbit.lean#L33818). When the second write is certain if the source remains active, the two alternatives correspond to early and late. Otherwise blank also includes the possibility that neither contact wrote.

**Conditional and unconditional accounting.** At differential phase π the two conditional probe-reference states are pure and orthogonal. Their average has entropy h(p) by [Orbit.unknown_entropy](../checks/SpineOrbit.lean#L33881). Pinching the control bit takes both to the same state of entropy log 2. Thus the entropy increase is log 2 for either known input, and log 2 − h(p) for the average. Here h is binary entropy in nats.

**The fair case.** For a quarter turn, p = 1/2. By [Orbit.fair_hidden](../checks/SpineOrbit.lean#L33976) the average density matrix stays exactly fixed even as the two distinguishable states become identical. Distinguishability concerns the association between the input and the conditional records. An observer confined to the average has no test for that change.

The classical flag decoded before pinching has ideal clearing threshold kT h(p) without side information by [Orbit.unknown_reset](../checks/SpineOrbit.lean#L33963). In the fair case that is kT log 2 even though pinching produces zero entropy change in the average state. These are different operations. No heat bath or physical erasure protocol is derived.

### Can the controller be cleared while the relationship survives?

Read the first slot as a bit C with write probability p. For each of two groups draw independent uniform bits and add C and their sum modulo two into a blank target. The target together with its masks forms one group. For example, with two masks U and V the group is (C + U + V, U, V). Summing those three bits recovers C.

By [Orbit.drive_gain](../checks/SpineOrbit.lean#L34020) the groups share h(p) nats regardless of their sizes. Increasing the number of masks spreads the dependence across more coordinates without increasing the amount shared. At phase π this is exactly the complement of the averaged probe dephasing gain in log 2 by [Orbit.drive_balance](../checks/SpineOrbit.lean#L34025). The comparison uses the same slot law in two constructions and assumes the reversible gates and prepared auxiliaries.

With access to the first group, subtract its decoded value from C. The permutation in [Orbit.drive_release](../checks/SpineOrbit.lean#L34052) leaves both groups intact. Their correlation survives because the information still resides there. If only a view that ignores one coordinate is available and the other group is inaccessible, [Orbit.missing_obstruction](../checks/SpineOrbit.lean#L34074) rules out such a permutation for all inputs. The ideal threshold for clearing the flag is then kT h(p) by [Orbit.drive_access](../checks/SpineOrbit.lean#L34033). For a deterministic flag this distributional threshold vanishes even though a single permutation that works for every possible flag is still impossible. These bounds exclude preparing and restoring the groups and implementing the gates.

### Where does the bit go when both groups are reused?

After the controller is blank, the two groups still encode the same write C. Decode each group by subtracting its masks, then subtract the first target from the second. The permutation in [Orbit.gather_output](../checks/SpineOrbit.lean#L34101) gives (C, 0) on the targets and leaves every mask untouched. Only C remains to be cleared.

For the first-slot law with write probability p, joint restoration of both targets has ideal threshold kT h(p) by [Orbit.drive_reuse](../checks/SpineOrbit.lean#L34177) and [Orbit.drive_gain](../checks/SpineOrbit.lean#L34020). The two separate marginal budgets in [Orbit.isolated_reuse](../checks/SpineOrbit.lean#L34134) sum to at least 2 kT h(p), with equality attainable in that model. The saving is kT times the mutual information of the groups. Counting two marginal budgets assumes isolated operations and excludes any shared memory that could coordinate them.

**Can rearranging the masks do better?** Let M be the final masks of unchanged capacity and R all other outputs. For any injective processing of the initial flag and independent uniform masks, [Orbit.residual_budget](../checks/SpineOrbit.lean#L34146) gives

    H(R) = H(C) + I(R; M) + log |M| − H(M).

Both corrections are nonnegative. The permutation above attains equality H(R) = H(C) by [Orbit.residual_tight](../checks/SpineOrbit.lean#L34170). Reversible processing can return the bit to a source or export it to another memory. A closed operation that blanks every other output with positive H(C) is impossible. The ideal clearing budgets assume no surviving external copy as side information and exclude the costs of gates, source preparation and a physical bath.

### Can thermal cells approach the joint reset budget?

After [Orbit.gather_output](../checks/SpineOrbit.lean#L34101) the remaining target carries the write. Use its Boolean law with 0 < p < 1. For N swaps set r = p/(N+1). At step i from 1 through N, prepare a fresh independent two-level cell at occupation q = p − i r. Its signed energy difference is kT b(q), where b(q) = log((1−q)/q). The occupied level lies lower when q > 1/2. Swapping sends the previous target distribution into that cell and leaves the target with occupation q. The cell gains mean energy kT r b(q).

Writing Q for the sum of those gains, [Orbit.cell_bounds](../checks/SpineOrbit.lean#L34226) gives

    h(p) − h(r) ≤ Q/(kT) ≤ h(p) − h(r) + r [b(r) − b(p)].

The final error r tends to zero and Q tends to kT times the group mutual information by [Orbit.drive_swaps](../checks/SpineOrbit.lean#L34330). This is the numerical threshold from [Orbit.drive_reuse](../checks/SpineOrbit.lean#L34177) for exact ideal clearing. No nonempty finite run of these swaps clears exactly by [Orbit.swap_residual](../checks/SpineOrbit.lean#L34323). The last prescribed energy difference grows without bound by [Orbit.swap_gap_limit](../checks/SpineOrbit.lean#L34345).

The swaps are permutations. The outgoing cells carry the displaced distributions. Heat here means the change of mean energy in the supplied cells at fixed levels. The schedule, fresh cells and external control are inputs. This calculation does not price the work of implementing swaps or restoring the bath, or derive an autonomous interaction.

### Can one fixed update execute the swaps, and how much reserve does it need?

Load the flag followed by N independent thermal bits. At each step swap the flag with the addressed cell, debit the reservoir by the change in tape energy, then advance the cursor. The inverse backs up the cursor and repeats the exchange with the opposite debit. For a fixed gap profile this is one permutation. The interaction order counts visits and requires no external time variable.

By [Orbit.motor_trace](../checks/SpineOrbit.lean#L34410) the word (x₀, …, xₙ) leaves xₙ in the flag and (x₀, …, xₙ₋₁) in the cells. With gaps g₀ through gₙ₋₁, [Orbit.motor_draw](../checks/SpineOrbit.lean#L34430) gives the exact draw

    W = Σⱼ gⱼ (xⱼ − xⱼ₊₁).

For the thermal inputs in [Orbit.motor_product](../checks/SpineOrbit.lean#L34487), the mean tends to kT times the group mutual information by [Orbit.motor_limit](../checks/SpineOrbit.lean#L34529). Yet a string of ones ending in a single zero draws the entire final gap. By [Orbit.motor_overdraw](../checks/SpineOrbit.lean#L34540), for any fixed reserve, all sufficiently long versions of this protocol have a positive probability of exceeding it. This gives no uniform lower bound on that probability.

The real reservoir balance permits overdrafts and can become correlated with the tape. Its mean energy loss alone does not establish a supply of pure work. The model assigns zero energy to the cursor and flag. It supplies the initial cursor position, thermal preparation and spatial profile of gaps. It leaves the generation of that profile and the restoration of these resources open.

### Can a finite reserve run the reset safely?

The unrestricted cursor can overdraw on a possible input by [Orbit.motor_overdraw](../checks/SpineOrbit.lean#L34540). Guard each exchange by checking that the current and proposed balances are both nonnegative. Otherwise leave the cell and flag alone. Advance the cursor either way. The guard is symmetric under exchange, so the step remains reversible. By [Orbit.funded_safe](../checks/SpineOrbit.lean#L34737) every prefix conserves energy and keeps a nonnegative initial balance nonnegative.

For initial write probability p strictly between zero and one, let r = p/(N+1), b(p) = log((1−p)/p), and c = max(0, −b(p)). Let S be the event that the unrestricted cursor would exceed the starting reserve w at any visit. By [Orbit.short_bound](../checks/SpineOrbit.lean#L34673) and [Orbit.funded_error](../checks/SpineOrbit.lean#L34773),

    w Pr(S) ≤ kT [h(p) + h(r) + 2c]
    Pr(guarded final bit is one) ≤ r + Pr(S).

The proof adds the current bit times its current energy gap to the cumulative draw. This sum increases or stays fixed as the gaps increase. Its terminal value plus kT c therefore bounds every prefix draw. The probability estimate uses only the individual occupations.

For the product preparation, [Orbit.funded_accuracy](../checks/SpineOrbit.lean#L34786) gives error below ε for all sufficiently large N whenever w > 0 and w ε > kT [h(p) + 2c]. At p = 1/2 a reserve above kT log(2)/ε suffices. This conservative guarantee leaves the minimum reserve open. The guard changes some trajectories, so the earlier mean draw limit applies only to the unrestricted motor. The gap profile still grows with N and the preparation, cursor and reservoir remain supplied resources.

### How much energy must be available to execute every swap?

Write g₁ and gₙ for the first and last signed gaps on a nonempty tape. By [Orbit.reserve_exact](../checks/SpineOrbit.lean#L34872) the least starting balance that covers every visit on every input word is

    W = gₙ + max(0, −g₁).

If the first gap is nonnegative, start with a one. Otherwise start with a zero. Set the intermediate bits to one and the final bit to zero. This word draws W by [Orbit.reserve_witness](../checks/SpineOrbit.lean#L34843). Every word has positive probability under the product law, so a smaller reserve gives positive overdraft risk for the unrestricted process. The guard prevents an actual overdraft by skipping an exchange.

**Fair input.** For N cells the nominal error is r = 1/(2(N+1)). By [Orbit.fair_guarded](../checks/SpineOrbit.lean#L34936) the exact reserve for zero skips is kT log(2N+1) = kT log((1−r)/r). With 49 cells this gives 1% error and a reserve of kT log 99. This is a threshold for following the entire prescribed trajectory. A protocol allowed to skip swaps could meet a target error with less.

**Mean draw.** With this length-dependent reserve, [Orbit.reserve_operation](../checks/SpineOrbit.lean#L34903) recovers the finite heat formula for the guarded process. By [Orbit.guarded_mean_limit](../checks/SpineOrbit.lean#L34914) mean draw approaches kT times the shared information, or kT log 2 for a fair bit. The growing reserve is available energy. Only the draw is debited. This does not account for restoring the cells and reservoir to their original joint state.

### Can one oscillator emission supply the entire occupation profile?

Prepare one coherent label with equal amplitudes on N+1 alternatives. The spin contact emits a blank with probability 1−p, or a label k from 0 through N with probability r = p/(N+1) each. A controlled XOR writes a one at positions 0 through k and zeros thereafter. A blank writes all zeros. The gate retains its control. See [Orbit.ramp_emission](../checks/SpineOrbit.lean#L35022).

Position zero is the incoming flag. For each cell i from 1 through N, counting labels gives occupation p − i r by [Orbit.ramp_load](../checks/SpineOrbit.lean#L34985). These are exactly the individual Gibbs occupations at the programmed gaps. A later one forces every earlier bit to be one. The joint state is therefore correlated, and a single observation of a zero rules out all later ones. Its word entropy is h(p) + p log(N+1) by [Orbit.ramp_entropy](../checks/SpineOrbit.lean#L35034).

**What the mean misses.** The unrestricted motor has the same mean draw and final error r as for independent bits by [Orbit.ramp_operation](../checks/SpineOrbit.lean#L35052). Yet each word now pays at most one gap. The probability of any overdraft equals r times the number of gaps exceeding reserve w by [Orbit.ramp_risk](../checks/SpineOrbit.lean#L35104). For 0 < p < 1 and w ≥ 0, [Orbit.ramp_accuracy](../checks/SpineOrbit.lean#L35159) gives

    Pr(guarded final bit is one) ≤ r + 1/(1 + exp(w/(kT))).

This construction supplies occupations from one contact using a prepared source, blank registers and a chosen encoding. The source dimension grows with N. Correlations with the flag and the retained control matter for thermodynamic accounting. The mean draw describes energy transfer for the specified gaps. It does not establish an independent thermal bath, the cost of loading the word or complete erasure of the original record.

### Can more cells compensate for a fixed energy reserve?

For the single-emission word, a refused exchange leaves the flag at one. Every remaining cell contains zero and every later exchange costs at least as much. By [Orbit.ramp_refused](../checks/SpineOrbit.lean#L35172) the cursor advances while the flag, tape and reserve remain unchanged throughout that run. Reversibility still holds on the full state.

Let p be the write probability with 0 < p < 1, N the number of cells, r = p/(N+1), w ≥ 0 the starting reserve and M the count of gaps strictly greater than w. The nominal error and refused words are disjoint. By [Orbit.ramp_exact_error](../checks/SpineOrbit.lean#L35215) and [Orbit.ramp_risk](../checks/SpineOrbit.lean#L35104) the guarded final error E is exactly (1+M)r. Define

    L = min(p, 1/(1+exp(w/(kT)))).

Then L ≤ E ≤ L+r by [Orbit.ramp_floor](../checks/SpineOrbit.lean#L35257) and [Orbit.ramp_window](../checks/SpineOrbit.lean#L35285). In particular E tends to L with w held fixed. The same Gibbs formula used for the cell occupations reappears here because the guard selects a cutoff in that prescribed sequence.

For a strict target 0 < ε ≤ p, [Orbit.ramp_target](../checks/SpineOrbit.lean#L35310) proves that all sufficiently long tapes beat ε exactly when w > kT log((1−ε)/ε). At equality no length beats ε. For a fair flag and ε = 1%, w = kT log 99 permits exactly 1% at 49 cells and never less. This is specific to the prepared correlated words and the rule that skips unaffordable swaps. It gives no universal lower bound for other reset mechanisms.

### How much energy moves when the reserve stays fixed?

For the single-emission tape, take write probability 0 < p < 1 and starting reserve w ≥ 0. Stop the unrestricted tape after the last gap no greater than w, or before the first visit if none qualify. By [Orbit.ramp_prefix_state](../checks/SpineOrbit.lean#L35351) the resulting flag and reservoir balance match the full guarded run on every supported word. Only those two outputs are compared.

Let D be the mean decrease in the reservoir balance, E the final probability of a one, r = p/(N+1), b(p) = log((1−p)/p) and h binary entropy in nats. By [Orbit.ramp_dissipation](../checks/SpineOrbit.lean#L35440),

    0 ≤ D − kT [h(p) − h(E)] ≤ r max(0, w − kT b(p)).

As the number of cells grows at fixed w, E tends to L = min(p, 1/(1+exp(w/(kT)))). Thus D tends to kT [h(p) − h(L)] by [Orbit.ramp_energy_limit](../checks/SpineOrbit.lean#L35459). For p > 1/2 and w = 0 the flag tends to a fair bit and the reservoir gains kT [log 2 − h(p)] in the limit. The prepared tape loses this energy through exchanges at negative signed gaps. The calculation does not price preparation or establish cyclic work extraction.

**Quantum comparison.** For the probe at differential phase π, the averaged dephasing gain is log 2 − h(p). By [Orbit.ramp_probe_balance](../checks/SpineOrbit.lean#L35489) this gain, h(L) and the limiting draw divided by kT sum to log 2. The two constructions use the same write law. This identity does not make the probe a power source. The controller and tape can retain information even when the flag entropy decreases.

### Can the quantum probe and reset use the same emission?

Start with the reduced emitted slot and a purified flat probe. A diagonal unitary lets the slot charge control the probe phase. By [Orbit.signal_blocks](../checks/SpineOrbit.lean#L35534) the resulting joint density matrix has one block per slot outcome. The slot marginal survives exactly by [Orbit.signal_kept](../checks/SpineOrbit.lean#L35550). Its label drives the reversible word encoder and guarded motor. Tracing out the slot instead gives the previously analysed probe-reference mixture by [Orbit.signal_probe](../checks/SpineOrbit.lean#L35568).

**Where the bit goes.** At relative phase π the mutual information I between the slot and the probe-reference pair is h(p). Pinching the probe control leaves a product state by [Orbit.signal_separated](../checks/SpineOrbit.lean#L35608). By [Orbit.signal_split](../checks/SpineOrbit.lean#L35680) the full gain of log 2 nats splits into I and the local probe-reference gain. For p = 1/2 the local gain vanishes. The entire increase comes from losing the correlation while the slot still carries the write.

For nonnegative starting reserve w and 0 < p < 1 let D be the signed mean debit, E the final flag occupation and r = p/(N+1). The finite result [Orbit.signal_cost](../checks/SpineOrbit.lean#L35648) gives

    0 ≤ D − kT [I − h(E)] ≤ r max(0, w − kT log((1−p)/p)).

At fixed w the discrepancy vanishes as N grows. By [Orbit.signal_balance](../checks/SpineOrbit.lean#L35658) the limiting debit divided by kT, local dephasing gain and limiting flag entropy sum to log 2. This replaces the comparison of separate preparations with a common slot. Dephasing probes the correlations and the motor acts on the classical slot label. The source vector, coupling, phase choice, word encoding, gaps and control resources are supplied. The identity does not derive their preparation or make dephasing the energy supply.

### Can one rotor increment both write a bit and select its readout?

Use the finite Kerr–Newman level difference d at fixed entropy and charge for the oscillator contact and the slot charge difference. For positive d the earliest positive action giving a balanced write is a = π/(2d). By [Orbit.rotor_fair_beat](../checks/SpineOrbit.lean#L35788) this also makes the fourth power of the relative phase return to one for the first time.

For a purified flat meter at arbitrary common increment, write p for the occupation probability. One read pass leaves squared branch overlap 1−p. Two identical passes leave (1−2p)². Thus a single pass separates the branches only at a deterministic write, whereas two separate them exactly at maximum binary entropy. At the balanced action two is the minimum repeat count by [Orbit.read_minimum](../checks/SpineOrbit.lean#L35737).

**Reduced channel.** Start with any qubit and finite reference, independent of the emitted slot. Apply the same phase gate twice to that slot and the qubit. A blank acts trivially and an occupied slot reverses the relative sign. Their weights are equal by the contact dynamics. Tracing the slot cancels the off-diagonal qubit blocks exactly by [Orbit.rotor_channel](../checks/SpineOrbit.lean#L35892). This derivation uses no time average. It keeps both diagonal blocks, including the reference correlations inside each.

For the purified flat input, the slot and probe-reference pair now share log 2 nats. Feeding the surviving label to the guarded tape gives limiting error L = 1/(1+exp(w/(kT))) and signed mean draw kT [log 2 − h(L)] by [Orbit.rotor_guarded_balance](../checks/SpineOrbit.lean#L35827).

The earliest balanced event is a selection criterion. The model supplies the rotor levels, common coupling, two visits and the decision to trace out the slot. It does not derive autonomous stopping, irreversible global evolution, the thermal gap profile or the geometry.

### What determines whether dephasing lasts?

At the first balanced rotor setting, group two identical phase interactions into one block. The reduced probe and its finite reference are dephased after the first block. The next block tests whether the slot returns with its correlations intact.

- **Return the original slot.** Four visits restore the full joint input. Later blocks alternate between dephasing and recovery.
- **Supply a fresh independent slot for each block.** The reduced state stays dephased at every subsequent block boundary.

By [Orbit.rotor_revisit](../checks/SpineOrbit.lean#L36095) these statements hold at every finite block count. The return proof uses the support of the emitted state. It makes no claim that four gates act as the identity on arbitrary unused slot configurations.

**Where the memory sits.** After one block the slot still has its original density matrix. By [Orbit.visit_correlation](../checks/SpineOrbit.lean#L35994) its mutual information with the probe and reference equals the entropy gained by that subsystem. Start once with a Bell pair and once with its dephased version. The two resulting probe-reference states agree and the two slot states agree. Yet one joint state has one bit of mutual information across that cut and the other has zero. Another block on the original slot gives different outputs by [Orbit.rotor_hidden_memory](../checks/SpineOrbit.lean#L36046).

Thus [Orbit.rotor_no_local_rule](../checks/SpineOrbit.lean#L36080) excludes any exact update using only those two marginals on all these inputs. Correlations supply the missing information. Persistence in the fresh-slot construction assumes a supply of independent emissions and loss of access to earlier ones. It does not derive a permanent global arrow of time.

### Can one outgoing record keep the local state dephased?

Take one original emitted slot. Its position is a classical coordinate. A reversible update applies two identical rotor gates when the slot is at position zero, then advances the position by one. The inverse first backs up and then undoes the gates at the port. No fresh slots enter.

**Integer line.** The slot leaves after the first update and never revisits the port. The reduced probe and reference stay dephased. By [Orbit.routed_line](../checks/SpineOrbit.lean#L36175) the joint state still holds the entire entropy increase as mutual information. Direct access to the displaced slot and one more two-gate interaction would restore the input.

**Ring of L positions.** The carrier arrives back at the port after L updates. The next update interacts with it. For a state changed by dephasing, [Orbit.routed_first_echo](../checks/SpineOrbit.lean#L36213) gives L+1 as the first positive update restoring that state. Both the position and the joint state return after 2L updates.

**What a local history can establish.** In the Bell example [Orbit.rotor_finite_history](../checks/SpineOrbit.lean#L36250), the reduced density matrices on the two paths agree from preparation through update L for every positive L. Yet the line never restores the probe and the ring does. The line keeps one bit in correlations throughout. No finite list of these reduced states alone certifies permanent loss when the path length is unknown.

The test compares unperturbed reduced states at update boundaries. It assumes port-only coupling and a chosen translation topology. It does not derive the topology, rule out active interventions, or imply global irreversible evolution.

### Can two detuned rotor phases keep the record away?

Use the finite rotational energy differences g and e at successive angular momenta J and J−m. Hold these two gaps fixed. Sample the second phase at each full return of the first. Its increment is exp(2πi e/g). At each sample the phase controls whether the same slot receives the complete two-visit interaction before advancing. The update is invertible.

For an input changed by dephasing, [Orbit.phase_echo_iff](../checks/SpineOrbit.lean#L36381) equates recovery with a positive return to the accepted set. By [Orbit.rotor_phase_recovery](../checks/SpineOrbit.lean#L36422) the answer depends on how the port recognises alignment.

- **Exact equality.** The input never recovers precisely when e/g is irrational. Detuning alone does not establish irrationality.
- **Any fixed neighbourhood of alignment.** A return is guaranteed. Once accepted, the second interaction restores the input exactly because the operation is identical across the window.
- **Finite observation.** For an irrational ratio and any proposed observation length, some positive window keeps the reduced state dephased throughout that length and gives recovery later. A different length can require a different window.

The recurrence argument in [Orbit.turn_recurrent](../checks/SpineOrbit.lean#L36283) also applies to a fixed rotation on any finite collection of phase circles. Increasing the number of such phases cannot by itself rule out return to an open window. This result uses a binary gate with constant strength inside the window. It does not settle continuously varying interactions, changing gaps or access to a record carried away through an open boundary.

### Does infinite dimensionality prevent a record from returning?

Take the positive rotor gap g and prescribe modes at g/2, g/4, g/8 and so on. Sample at full returns of the primary rotor. At alignment the port applies the same two-visit interaction as before. Each monitored mode accepts phase +1 and rejects phase −1. Its behaviour at intermediate phases can be arbitrary.

**Finite depth.** At sample r the first k modes all pass exactly when 2^k divides r by [Orbit.prefix_hit](../checks/SpineOrbit.lean#L36473). Starting with an interaction at sample zero, the first recovery of a reduced state changed by dephasing is at update 2^k+1. Adding a mode doubles the wait between interactions. This counts monitored frequencies, independently of the size of the emitted label space.

**Infinite depth.** At every positive sample some mode is exactly opposite alignment. Allowing any coordinate to veto the interaction therefore keeps the probe dephased forever. Yet at samples 2^k every fixed coordinate eventually equals +1. The phase vectors converge to alignment in the product topology by [Orbit.half_limit](../checks/SpineOrbit.lean#L36508). The all-mode test contains no neighbourhood of alignment in that topology.

**Detector dependence.** Replace the simultaneous veto with a real readout continuous at alignment in the product topology. Accept within any fixed positive tolerance of its aligned value. By [Orbit.sensor_echo](../checks/SpineOrbit.lean#L36578) an echo must then occur. This covers detectors sensitive to infinitely many modes when their aggregate readout has the stated continuity.

[Orbit.rotor_depth_test](../checks/SpineOrbit.lean#L36587) compares all three cases on the same phase family. Permanent local dephasing here depends on the access rule. The model assumes the divided spectrum and the complete interaction on acceptance. It does not derive a detector with unrestricted sensitivity to distant modes.

### Can a finite test at each visit sustain dephasing forever?

Keep the divided frequencies and let a register k select the first k+1 modes. At each visit, interact only if all selected modes pass. If mode j is the first rejection, interchange register values j and j+1, leaving other values fixed. Then rotate the phases. At fixed phase the register update is an involution by [Orbit.depth_inverse](../checks/SpineOrbit.lean#L36624). The inverse backs up the phases, restores the old register, then reverses the interaction if it occurred.

**Local decision.** At register value k only a first rejection at k or k−1 can change the register. The update of the register and probe therefore uses only the first k+1 modes by [Orbit.adaptive_local](../checks/SpineOrbit.lean#L36700). It takes no external sample number. The phase family itself remains infinite.

**Memory growth.** Start aligned at depth zero. The first interaction dephases the probe. At positive sample r the register obeys r ≤ 2^k < 2r and the port rejects. At r = 2^j the rule checks j+1 modes, exactly the minimum needed at that sample by [Orbit.depth_required](../checks/SpineOrbit.lean#L36711) and [Orbit.adaptive_power](../checks/SpineOrbit.lean#L36724). Tracking this register through that sample requires at least j+1 distinguishable states by [Orbit.depth_capacity](../checks/SpineOrbit.lean#L36739). The unit here is a distinguishable state.

**Persistence and recovery.** By [Orbit.adaptive_rotor](../checks/SpineOrbit.lean#L36751) the original correlation survives and direct access would undo the dephasing. By [Orbit.finite_depth_echo](../checks/SpineOrbit.lean#L36776) any policy restricted to a finite set of prefix lengths eventually admits a second interaction. The conclusion assumes the same acceptance rule and mandatory interaction on a pass. It does not cover arbitrary devices that can disable the interaction.

The model trades simultaneous access to infinitely many modes for a growing register and access to ever slower modes. It supplies the spectrum, reversible comparison and unbounded register. No energetic cost of maintaining them follows from the state count alone.

### How much information does the growing controller carry?

Sample the reversible controller once, uniformly over positive updates 1 through 2^k. The k+1 possible register values are very unevenly occupied. Each doubling adds a new depth that occupies the entire second half of the enlarged interval. The older probabilities halve. Thus [Orbit.depth_entropy_closed](../checks/SpineOrbit.lean#L36887) gives 2(1−2^(−k)) bits for the depth alone, strictly below two even as the required state count grows.

The phases retain finer detail. Test each of the first k phases with one bit indicating the right half-plane, including the positive imaginary boundary and excluding the negative one. Two different updates within the interval differ by a half turn in at least one of those modes. Hence [Orbit.phase_sample_injective](../checks/SpineOrbit.lean#L36945) identifies the update from the k bits. This exact comparison has no noise margin guarantee.

The ideal clearing thresholds in units of kT depend on what was sampled and retained.

- Uniform visits, depth alone and no side information give 2(1−2^(−k)) log 2 by [Orbit.depth_clear](../checks/SpineOrbit.lean#L36899).
- Uniform selection from updates 1, 2, 4, …, 2^k gives log(k+1) by [Orbit.doubling_clear](../checks/SpineOrbit.lean#L36921).
- For any sampling law, retaining the depth decoded from the phase bits gives zero conditional cost by [Orbit.phase_clear](../checks/SpineOrbit.lean#L36971).
- Uniform visits with the depth and the entire binary phase record cleared together give k log 2 by [Orbit.depth_with_phases](../checks/SpineOrbit.lean#L36984).

These are ensemble costs of one ideal reset. They do not measure energy spent per visit, establish a natural sampling law or include the physical implementation of the detector and decoder. Clearing sampled bits leaves the underlying oscillators outside the clearing operation.

### Can a single bit of an oscillator readout organise many reversible targets?

Take k balanced two-level modes with gaps g/2, g/4, …, g/2^k. At each reference return, [Orbit.split_evolution](../checks/SpineOrbit.lean#L37082) gives the state from the summed energies. Among the first 2^k visits, any two differ by a half turn in some mode by [Orbit.column_zero](../checks/SpineOrbit.lean#L37028). The columns form a complete orthonormal basis by [Orbit.column_orthogonal](../checks/SpineOrbit.lean#L37045) and [Orbit.column_complete](../checks/SpineOrbit.lean#L37059). This supplies one joint quantum readout for the entire visit label. It does not require resolving an arbitrary continuous phase in each mode.

Keep the label and use any function of it to select a permutation by [Orbit.decoded_action](../checks/SpineOrbit.lean#L37135). In [Orbit.decoded_fanout](../checks/SpineOrbit.lean#L37154) a single Boolean choice acts on an initially blank array. For a finite array of size n and a fair choice, only the all-zero and all-one strings occur, each with probability one half. Each target has one bit of entropy and the whole array has one bit. The n−1 bits of total correlation for n positive measure their shared dependence. Independent fair targets would stay uniform under either permutation. The preparation matters.

The spectral width is g(1−2^(−k)) by [Orbit.split_range](../checks/SpineOrbit.lean#L37109) and [Orbit.split_top](../checks/SpineOrbit.lean#L37097). Increasing k buys more distinguishable visits at the price of smaller gaps, more modes and a longer observation interval. This width does not price the joint decoder, the controlled interactions, the blank targets or their restoration. The construction retains the full label. For the distinct ideal clearing budgets of the coarse depth and the detailed phase sample see [Orbit.depth_clear](../checks/SpineOrbit.lean#L36899) and [Orbit.depth_with_phases](../checks/SpineOrbit.lean#L36984). The target preparation section proves the correlation count for the corresponding classical ensemble.

### Where does the correlation gain from one decoded bit come from?

Take the classical distribution over decoded labels L and binary target arrays X. A coarse function of L selects a permutation of the array, as in [Orbit.decoded_action](../checks/SpineOrbit.lean#L37135). The label remains available. Write TC(X) for the sum of the individual entropies minus their joint entropy. The following equality holds before and after the operation by [Orbit.target_identity](../checks/SpineOrbit.lean#L37187) and [Orbit.control_balance](../checks/SpineOrbit.lean#L37195).

    TC(X) + I(L; X) + ∑ⱼ [log 2 − H(Xⱼ)] = n log 2 − H(X given L)

The right side is invariant. Every increase in the first two terms together uses up some of the local entropy deficit. A preparation process starting with uniform independent targets and preserving the label marginal must export heat at least kT times the entire right side by [Orbit.control_heat](../checks/SpineOrbit.lean#L37205). This bound allows the preparation to create correlations with the label.

For the shared flip in [Orbit.decoded_fanout](../checks/SpineOrbit.lean#L37154), let B be the selected bit. Write I₀ and I₁ for the mutual information between B and the entire array before and after the flip. By [Orbit.bit_gain](../checks/SpineOrbit.lean#L37255) the array entropy changes by I₁−I₀. By [Orbit.one_gain](../checks/SpineOrbit.lean#L37291) each individual entropy rises by at most I₁. Thus [Orbit.flip_gain](../checks/SpineOrbit.lean#L37313) gives

    TC(after) − TC(before) ≤ (n−1) I₁ + I₀.

With I₀ zero and n positive, [Orbit.flip_ceiling](../checks/SpineOrbit.lean#L37322) bounds the gain by (n−1) H(B). Blank targets attain this for every label law by [Orbit.flip_attain](../checks/SpineOrbit.lean#L37333). For a fair bit the gain is n−1 bits and the full array reveals one bit. Preparing those blanks from uniform noise costs at least n kT log 2 in exported heat by [Orbit.ready_cost](../checks/SpineOrbit.lean#L37359) and the preparation bound. Reversing the controlled operation while retaining the label restores the input array. A fresh preparation charge per use would require a separate argument that the array actually lost its preparation.

This accounts for classical ensembles of the decoded basis inputs. The bound assumes the stated preparation process. It leaves open how the interaction is selected, how expensive its gates are and which records persist after the label becomes inaccessible.

### Can occupied targets relay a record and still return to their initial state?

After the basis change in [Orbit.split_decode](../checks/SpineOrbit.lean#L37122), let B be a Boolean function of the visit label. XOR one target into a separate memory, then flip every target by B. Repeat these two operations. The two samples of the target differ by exactly B. The unknown initial target cancels, leaving the memory toggled by B and every target restored by [Orbit.relay_action](../checks/SpineOrbit.lean#L37393). The memory starts independent. The label and array can start in an arbitrary joint state. By [Orbit.relay_targets](../checks/SpineOrbit.lean#L37429) the complete array marginal returns, although its correlations with the label can change.

Two initial memories give the same reduced label dynamics and very different records.

- A blank memory stores B exactly by [Orbit.blank_witness](../checks/SpineOrbit.lean#L37462). Under the isolated clearing contract, [Orbit.blank_heat](../checks/SpineOrbit.lean#L37493) bounds the label entropy rise times kT by the allowed reset heat. The contract excludes access to the label during reset.
- A maximally mixed memory stays maximally mixed. Even keeping all the targets beside a classically resolved visit label gives a product with the memory by [Orbit.random_decoupled](../checks/SpineOrbit.lean#L37521). It carries no readable information about that classical label.

Both give the same pinching by [Orbit.seeded_dephase](../checks/SpineOrbit.lean#L37455). For a general independent memory the factor on cross-block entries is its Pauli X expectation by [Orbit.relay_visibility](../checks/SpineOrbit.lean#L37421). The diagonal formula holds algebraically for complex p and describes a density matrix for real p between zero and one.

With joint access, repeating the cycle undoes the write by [Orbit.relay_undo](../checks/SpineOrbit.lean#L37415). Alternatively, for either diagonal preparation measure memory in the plus/minus basis. On the minus outcome reverse the sign on the B = 1 sector. Each corrected unnormalised branch equals half the initial joint label-array matrix by [Orbit.relay_eraser](../checks/SpineOrbit.lean#L37513). Their sum restores the input by [Orbit.relay_reassembled](../checks/SpineOrbit.lean#L37531). This procedure gives up the bit read. It assumes no extra inaccessible copy and does not price the correction or outcome register.

Reduced dephasing alone therefore certifies neither a readable classical record nor permanent loss of coherence. A claim of durable registration needs an explicit account of retained copies and access to reversal.

### When can an observer recover the relative sign after copies leave?

Consider the two equal-amplitude superpositions of distinct rail configurations differing only in the relative plus or minus sign. They are globally orthogonal by [Orbit.rail_overlap](../checks/SpineOrbit.lean#L37550). Give the observer the central system and links from −r through r−1. Even the complete list of expectation values of bounded self-adjoint operators on that region fails to distinguish the signs exactly when the written symbols differ and the number n of updates exceeds r, by [Orbit.sign_threshold](../checks/SpineOrbit.lean#L37603). The converse in [Orbit.sign_recovery](../checks/SpineOrbit.lean#L37614) is a decoder from exact expectation values. It makes no claim about single-shot access or finite precision.

For distinct symbols [Orbit.sign_persistent](../checks/SpineOrbit.lean#L37631) covers the entire sequence of later snapshots in uninterrupted forward evolution. It does not cover interventions, multi-time experiments or a widening window. The same threshold holds for iteration of the inverse update starting from the quiet rail. The quiet boundary condition and access restriction matter for an arrow of time.

A common spin history prevents the scalar spin ledger itself from labelling the branches. At fixed positive entropy and fixed charge let ΔE be the excess energy of one written symbol over a blank. By [Orbit.funded_escape](../checks/SpineOrbit.lean#L37675) the two branches can reach the indistinguishable regime on one history exactly when they write different symbols of equal energy and

    2(r+1) ΔE ≤ E_KN(S,J,Q) − E_KN(S,0,Q).

The factor two counts both directions of propagation. The first inaccessible link appears on update r+1. For a fixed finite source and nonnegative gap, [Orbit.common_unbounded](../checks/SpineOrbit.lean#L37696) requires both symbols to be degenerate with the blank to fund arbitrarily long runs. This is a stored-energy ledger. It supplies neither a microscopic coupling nor a proof that a quantum rotor remains disentangled. A zero gap places no charge on storage in this ledger and leaves control and preparation costs open.

In contrast to the growing energy stored at positive gap, [Orbit.escaped_clear](../checks/SpineOrbit.lean#L37717) prices the entire escaped right-moving block at kT times the Shannon entropy of one written symbol under the ideal joint clearing contract. This is a conditional calculation for an agent who can gather the block without other side information. The observer restricted to the window cannot perform that reset.

### Can an active observer recover a sign after the first copy escapes?

Let the two branches write distinct symbols on a quiet rail. Begin interventions after n forward updates. At intervention t the outermost right-moving copy is at link n−1+t. The observer can act on the centre and the window of radius r(t), with r(t) < n+t. This allows the window to grow one link per update starting just behind the copy.

A fixed outcome history specifies one bounded linear operator at each intervention, with one forward rail update between operators. The operator can change the central system and all accessible links. Its kernel must act trivially outside its support in the sense of OnLinks. By [Orbit.tag_survives](../checks/SpineOrbit.lean#L37811) a single omitted trajectory suffices to keep the original symbols distinct, even if the centre subsequently changes what it writes. Orthogonality then eliminates the cross term separately on each history by [Orbit.escaped_cross](../checks/SpineOrbit.lean#L37819).

For opposite signs and a fair prior, [Orbit.transcript_chance](../checks/SpineOrbit.lean#L37893) gives exactly one-half success for every guess based on a finite normalised family of outcome histories. Different histories may have different operators, accessible windows and stopping depths. A physical adaptive protocol in this class supplies its own consistent branches and normalisation. The theorem does not construct an instrument from arbitrary operators. It compares the same protocol under the two hypotheses. The all-update support condition can be maintained beyond a finite stopping depth by extending the branch with identities.

There is a stronger statement for a finite set of input labels. The quadratic expression for a branch agrees with its Born weight on pure packets by [Orbit.path_born](../checks/SpineOrbit.lean#L37852). For every input matrix, inserting the existing block pinching by written symbol leaves the expression unchanged by [Orbit.path_pinched](../checks/SpineOrbit.lean#L37870). Different symbols lose their interference contribution while terms within a symbol sector remain in the formula. Thus this measurement rule follows from propagation and restricted access for this family of experiments.

The spin budget in [Orbit.funded_blind](../checks/SpineOrbit.lean#L37908) covers reaching escape on a shared history. Continued forward updates and the interventions themselves have no funding guarantee here. A fixed finite rotor with positive storage gap cannot fund arbitrarily long runs by [Orbit.common_unbounded](../checks/SpineOrbit.lean#L37696). Neither interception of all outgoing records nor reversal of the global dynamics is included in this local obstruction.

### Must a source keep writing to maintain local phase loss?

No continual writing is required in this infinite rail model. Give the existing reversible update three kinds of states to act on. An empty lane carries no particle. A blank carrier is present and writable. A carrier bearing a symbol can take it away. The centre exchanges the blank and the selected symbol, leaving empty lanes unchanged. With just two incident carriers there is exactly one writing collision. The same update then propagates both records without a switch or further emissions by [Orbit.pulse_forward](../checks/SpineOrbit.lean#L37938) and [Orbit.pulse_out](../checks/SpineOrbit.lean#L37957).

For two distinct branch codes compare the balanced plus and minus superpositions. Put the incident pair immediately before the collision at update zero. At t+1 the outgoing carriers occupy links t and −1−t.

- For incoming blanks, [Orbit.pulse_past](../checks/SpineOrbit.lean#L38000) distinguishes the two signs from local expectations throughout the past. By [Orbit.pulse_future](../checks/SpineOrbit.lean#L38010) they are indistinguishable after the collision exactly when t ≥ r for a window of radius r. By [Orbit.pulse_intervention](../checks/SpineOrbit.lean#L38054) local operations starting at escape cannot restore the cross term while the window expands one link per update behind the carriers.
- For incoming carriers already matched to their branch, [Orbit.matched_hidden](../checks/SpineOrbit.lean#L38117) hides the sign when the carriers are distant in the past. The very same collision clears both carriers, restoring local distinguishability by [Orbit.matched_revival](../checks/SpineOrbit.lean#L38098). This demonstrates the role of initial correlations. It leaves the origin of the low-correlation preparation open.

By [Orbit.pulse_energy](../checks/SpineOrbit.lean#L37977) the stored energy on the entire rail is twice the current carrier energy. A common final rotor spin balances both branches at every subsequent distance by [Orbit.pulse_supply](../checks/SpineOrbit.lean#L38065) precisely when written energies agree and twice the nonnegative writing gap fits the available rotational energy. Unlike the sustained stream in [Orbit.common_unbounded](../checks/SpineOrbit.lean#L37696), this pulse can escape any fixed window with a finite positive writing gap. If both carriers can later be collected, [Orbit.pulse_clear](../checks/SpineOrbit.lean#L38133) gives a joint ideal clearing threshold of kT times one symbol entropy without side information.

The ledger counts the change from an already prepared incident pair. The spin value balances the scalar energy equation. A microscopic rotor interaction, transport losses, the cost of interventions and preparation of the infinite empty line remain outside this calculation. Indefinite escape uses unbounded space and the specified propagation law. Global inversion still restores the original blanks by [Orbit.pulse_unwrite](../checks/SpineOrbit.lean#L38039).

## What actually gets smaller

[complete](../checks/SpineCompact.lean#L99) builds the interaction and registrar from a budget, leaving 89 inputs. [completeFlow](../checks/SpineCompact.lean#L203) also selects the channel count and recorder, leaving 87. [completeOrbit](../checks/SpineCompact.lean#L291) uses unit settings for a bounded orbit and leaves 75. These counts describe the inputs of successive existence constructions. The construction may replace a microscopic implementation. Sharing a channel count does not establish that the registrar receives the flow signal.

Two places where the compact checks directly use the indexed record theory are worth tracking.

- [controller_decodes](../checks/SpineInvariant.lean#L32) uses [decodes_iff_unique](../lean/mathlib/Unification/RegistrationHeat/RecordRecovery.lean#L229) and [unique_iff](../lean/mathlib/Unification/RegistrationHeat/RecordRecovery.lean#L209) to tell when different completed requests hide earlier commands.
- [revisit_cost](../checks/SpineInvariant.lean#L6891) uses [clear_given_iff](../lean/mathlib/Unification/RegistrationHeat/RecordRecovery.lean#L38) to price the axes visible to an earlier scan and lost to a later one. [depth_separation](../checks/SpineFlowSignal.lean#L817) explains why allowing a variable observation window can matter even for the same recorder.

### Which proofs actually meet?

Run `--common revisit_cost ContactRecovery.reset_budget` to see both uses of the same conditional reset theorem. The scan retains a later record. The probe calculation gives the reset process no side information. The shared theorem makes that difference explicit. For a second comparison, `--common replay_zero ContactRecovery.reset_with_copy` traces both zero heat claims to prediction on the support.

The query follows statement and body references and excludes the starting declarations from the candidates. It minimizes the total number of edges, then the longer path, then the theorem name. A shared theorem can be a general lemma. Check the two paths before inferring that the models describe the same physical process.

### Which results have reached the compact spine?

Before SpineOrbit, the five original checks had 255 direct references into registration theory. Following references reached 27 declarations in RecordRecovery and none in PhaseOrbit or ContactRecovery. SpineOrbit now connects to both through its funding and reset results. The main entry theorem does not import this check. For instance, the scan and pointer calculations use a common theorem without either proof invoking the other. The query below counts declarations reachable within the export. An omitted intermediate module can also break a path.

```sql
WITH RECURSIVE reach(id) AS (
  SELECT id FROM item WHERE module LIKE 'Spine%'
  UNION
  SELECT dst FROM edge JOIN reach ON src = reach.id
)
SELECT module, count(reach.id) AS reached, count(*) AS indexed
FROM item LEFT JOIN reach USING(id)
WHERE module IN ('Unification.RegistrationHeat.RecordRecovery',
                 'Unification.RegistrationHeat.PhaseOrbit',
                 'Unification.RegistrationHeat.ContactRecovery')
GROUP BY module;
```

## Reading guide

Each row names a conditional Lean theorem. The last column highlights selected assumptions or limitations. Follow the theorem link for the complete statement. Row order is a reading route. The database records actual declaration references independently.

| Topic | Lean result | What follows | Inputs and limits |
| --- | --- | --- | --- |
| Single collision | [Orbit.pulse_forward](../checks/SpineOrbit.lean#L37938) | A pair of occupied lanes translates, exchanging blank and code only at the central crossing. | Empty lanes are distinct from carriers in their blank state. |
| Single collision | [Orbit.pulse_out](../checks/SpineOrbit.lean#L37957) | One collision writes the code and both carriers subsequently travel outwards. | Two incoming blanks. |
| Single collision | [Orbit.pulse_in](../checks/SpineOrbit.lean#L37965) | The incident carriers were blank throughout the earlier trajectory. | Backward iteration from the prepared incident pair. |
| Single collision | [Orbit.pulse_energy](../checks/SpineOrbit.lean#L37977) | Total rail energy is twice the single carrier energy at any separation. | Vacuum energy zero and exactly two occupied lanes. |
| Single collision | [Orbit.pulse_cost](../checks/SpineOrbit.lean#L37993) | The change in stored energy is twice the writing gap, independent of propagation distance. | Unperturbed two-carrier trajectory. |
| Single collision | [Orbit.pulse_past](../checks/SpineOrbit.lean#L38000) | The sign is locally distinguishable everywhere along the incoming history. | Blank incident pair and access to the central system. |
| Single collision | [Orbit.pulse_future](../checks/SpineOrbit.lean#L38010) | The two signs give identical local statistics precisely once different codes escape. | Observation window of radius r after the collision. |
| Single collision | [Orbit.pulse_unwrite](../checks/SpineOrbit.lean#L38039) | Inverse dynamics recover both incident blanks. | Access to the global rail. |
| Single collision | [Orbit.pulse_tag](../checks/SpineOrbit.lean#L38045) | The outward carrier at the edge holds the branch symbol. | A single prepared collision. |
| Single collision | [Orbit.pulse_intervention](../checks/SpineOrbit.lean#L38054) | The cross term stays zero after repeated bounded local operations. | A window that expands one link per update while missing the outgoing carrier. |
| Single collision | [Orbit.pulse_supply](../checks/SpineOrbit.lean#L38065) | One common post-collision spin balances both branches at every later distance exactly for equal written energies within budget. | Fixed Kerr–Newman entropy and charge, nonnegative spin and gap. |
| Single collision | [Orbit.matched_incoming](../checks/SpineOrbit.lean#L38089) | Precorrelated incoming symbols become blank at the crossing. | Each carrier initially matches its branch code. |
| Single collision | [Orbit.matched_revival](../checks/SpineOrbit.lean#L38098) | The sign becomes locally distinguishable after the matched collision. | Access to the centre suffices. |
| Single collision | [Orbit.matched_past](../checks/SpineOrbit.lean#L38108) | Branch-dependent symbols propagate inwards on the earlier trajectory. | Matched initial preparation. |
| Single collision | [Orbit.matched_hidden](../checks/SpineOrbit.lean#L38117) | Incoming matched copies outside reach conceal the sign before the collision. | Distinct codes and sufficiently distant carriers. |
| Single collision | [Orbit.pulse_clear](../checks/SpineOrbit.lean#L38133) | Joint ideal clearing of both outgoing symbols costs one code entropy times kT. | The gathered carriers are cleared without side information. |
| Active observations | [Orbit.rail_expand](../checks/SpineOrbit.lean#L37743) | A square-summable rail state is the convergent sum of its weighted basis states. | The configuration index can be infinite. |
| Active observations | [Orbit.rail_coeff](../checks/SpineOrbit.lean#L37748) | Overlap with a basis state reads its coefficient. | Unit coordinate ket. |
| Active observations | [Orbit.untouched_link](../checks/SpineOrbit.lean#L37752) | A bounded operation supported elsewhere preserves a fixed outgoing symbol. | The operation obeys the OnLinks kernel condition. |
| Active observations | [Orbit.tag_orthogonal](../checks/SpineOrbit.lean#L37771) | Different fixed symbols at one link force orthogonality. | The two states may otherwise be arbitrary. |
| Active observations | [Orbit.tag_outward](../checks/SpineOrbit.lean#L37784) | The outgoing symbol moves one link to the right in a forward update. | A right-moving lane at a nonnegative link. |
| Active observations | [Orbit.tag_written](../checks/SpineOrbit.lean#L37794) | Each occupied outgoing link carries the branch code. | Quiet initial rail. |
| Active observations | [Orbit.tag_survives](../checks/SpineOrbit.lean#L37811) | A moving copy survives interleaved local operations. | The support at every intervention omits that copy. |
| Active observations | [Orbit.escaped_cross](../checks/SpineOrbit.lean#L37819) | Two differently labelled states stay orthogonal on each history. | At least one written outgoing trajectory remains untouched. |
| Active observations | [Orbit.branch_blind](../checks/SpineOrbit.lean#L37831) | Opposite signs give identical squared norms after a sequence of interventions. | One distinguishing trajectory stays outside the operations. |
| Active observations | [Orbit.path_born](../checks/SpineOrbit.lean#L37852) | The finite matrix expression reproduces the Born weight of a pure packet. | Unnormalised coefficients allowed. |
| Active observations | [Orbit.path_pinched](../checks/SpineOrbit.lean#L37870) | The path expression factors through exact block dephasing. | Any finite input matrix and an untouched written trajectory. |
| Active observations | [Orbit.moving_window](../checks/SpineOrbit.lean#L37883) | The sign cannot change the path weight while the accessible radius stays behind the front. | The radius may vary with the update. |
| Active observations | [Orbit.transcript_chance](../checks/SpineOrbit.lean#L37893) | Every binary guess from the transcript succeeds with probability one half under a fair prior. | Finite normalised branch family, possibly different operations and stopping depths by transcript. |
| Active observations | [Orbit.funded_blind](../checks/SpineOrbit.lean#L37908) | A common spin history reaches a state blind to later interventions in a window growing one link per update. | Distinct equal-energy symbols and sufficient energy to reach escape. Subsequent dynamics are stipulated. |
| Phase escape | [Orbit.rail_overlap](../checks/SpineOrbit.lean#L37550) | Opposite relative signs give orthogonal unit states. | Two distinct global configurations. |
| Phase escape | [Orbit.rail_difference](../checks/SpineOrbit.lean#L37564) | The sign contrast of a local expectation is the sum of its two cross terms. | Balanced pair of branches. |
| Phase escape | [Orbit.rail_hidden](../checks/SpineOrbit.lean#L37577) | All local self-adjoint expectations agree exactly when the two branches cannot interfere on the selected links. | Access includes the central system. |
| Phase escape | [Orbit.sign_threshold](../checks/SpineOrbit.lean#L37603) | Distinct written symbols hide the relative sign precisely when the front passes the window. | Quiet initial rail, forward or inverse iteration. |
| Phase escape | [Orbit.sign_recovery](../checks/SpineOrbit.lean#L37614) | A decoder of the exact expectation data exists precisely for equal symbols or complete reach. | Only the relative sign of the specified pair is unknown. |
| Phase escape | [Orbit.sign_persistent](../checks/SpineOrbit.lean#L37631) | All later local expectation snapshots agree between signs after escape. | Fixed finite window and uninterrupted forward dynamics. |
| Phase escape | [Orbit.shared_spin](../checks/SpineOrbit.lean#L37639) | A positive-length spin history funding one branch also funds the other exactly for equal written energies. | Common initial spin, entropy and charge. |
| Phase escape | [Orbit.common_budget](../checks/SpineOrbit.lean#L37657) | Equal energies and sufficient available rotational energy are necessary and sufficient for a common history. | Nonnegative spin and gap, positive entropy and length. |
| Phase escape | [Orbit.funded_escape](../checks/SpineOrbit.lean#L37675) | A common history can hide the sign precisely for distinct equal-energy symbols with sufficient energy for r+1 steps. | Fixed observation window and the Kerr–Newman rail accounting model. |
| Phase escape | [Orbit.common_unbounded](../checks/SpineOrbit.lean#L37696) | A fixed rotor can fund every finite length on both branches exactly when each written symbol has blank energy. | The ledger counts only excess stored energy. |
| Phase escape | [Orbit.escaped_clear](../checks/SpineOrbit.lean#L37717) | The jointly cleared right-moving copies outside the window cost one symbol entropy times kT. | At least one copy has escaped and no side information is used. |
| Two-pass memory | [Orbit.relay_action](../checks/SpineOrbit.lean#L37393) | Two passes write the control bit by XOR while restoring the entire target array. | Each pass taps the same target into memory and then applies the same shared flip. |
| Two-pass memory | [Orbit.relay_inverse](../checks/SpineOrbit.lean#L37398) | Repeating the full cycle undoes the write. | All registers remain accessible. |
| Two-pass memory | [Orbit.relay_entry](../checks/SpineOrbit.lean#L37410) | The memory indices shift by the two label bits on each matrix entry. | Initially independent memory. |
| Two-pass memory | [Orbit.relay_undo](../checks/SpineOrbit.lean#L37415) | The joint density matrix is recovered by the repeated cycle. | Coherent access to the original registers. |
| Two-pass memory | [Orbit.relay_visibility](../checks/SpineOrbit.lean#L37421) | Off-block coherence is multiplied by the sum of the memory off-diagonals. | Unit-trace memory independent of the label and array. |
| Two-pass memory | [Orbit.relay_targets](../checks/SpineOrbit.lean#L37429) | The complete target marginal returns exactly. | Targets may be correlated with the label. |
| Two-pass memory | [Orbit.relay_pinch](../checks/SpineOrbit.lean#L37438) | Ignoring a memory with zero X expectation pinches the label-array state. | Independent unit-trace memory. |
| Two-pass memory | [Orbit.relay_label](../checks/SpineOrbit.lean#L37445) | The label alone undergoes the corresponding block measurement channel. | Memory has zero X expectation. |
| Two-pass memory | [Orbit.seeded_dephase](../checks/SpineOrbit.lean#L37455) | Every diagonal memory gives identical dephasing of the label. | Physical diagonal populations 1−p and p. |
| Two-pass memory | [Orbit.blank_witness](../checks/SpineOrbit.lean#L37462) | A blank memory records the bit with certainty on each basis input. | Initial memory zero. |
| Two-pass memory | [Orbit.random_witness](../checks/SpineOrbit.lean#L37468) | Each fixed label leaves the maximally mixed memory independent of the target block. | Independent fair memory. |
| Two-pass memory | [Orbit.random_marginal](../checks/SpineOrbit.lean#L37474) | The fair memory stays maximally mixed. | Unit-trace joint input. |
| Two-pass memory | [Orbit.relay_clear](../checks/SpineOrbit.lean#L37482) | Isolated ideal clearing costs the entropy of the written bit times kT. | No side information and a faithful write. |
| Two-pass memory | [Orbit.blank_heat](../checks/SpineOrbit.lean#L37493) | The ideal isolated clearing budget covers the reduced label entropy gain times kT. | Blank memory, specified density marginals and the clearing contract. |
| Two-pass memory | [Orbit.relay_eraser](../checks/SpineOrbit.lean#L37513) | Each complementary-basis memory outcome yields half the input matrix after sign correction. | Independent diagonal memory and access to the label. |
| Two-pass memory | [Orbit.random_decoupled](../checks/SpineOrbit.lean#L37521) | Resolving the classical label gives an exact product with the fair memory. | The unmeasured joint state can still contain phase correlations. |
| Two-pass memory | [Orbit.relay_reassembled](../checks/SpineOrbit.lean#L37531) | Combining the corrected outcomes restores the entire joint label-array state. | The complementary measurement replaces a bit read. |
| Target preparation | [Orbit.local_nonneg](../checks/SpineOrbit.lean#L37178) | The sum of single-target entropy deficits is nonnegative. | Finite binary targets. |
| Target preparation | [Orbit.target_identity](../checks/SpineOrbit.lean#L37187) | Total correlation plus label information plus local deficits equals capacity minus conditional entropy. | Any joint law of visit label and targets. |
| Target preparation | [Orbit.control_balance](../checks/SpineOrbit.lean#L37195) | The three terms have invariant sum under decoded control. | The full label stays fixed and each target action is a permutation. |
| Target preparation | [Orbit.control_heat](../checks/SpineOrbit.lean#L37205) | Preparation heat bounds the complete sum after reversible control in units of kT. | Initially uniform independent targets and unchanged label marginal. |
| Target preparation | [Orbit.control_preparation](../checks/SpineOrbit.lean#L37216) | Preparation heat covers both internal target correlation and information about the label. | The process obeys the second law and starts with independent uniform targets. |
| Target preparation | [Orbit.bit_entropy](../checks/SpineOrbit.lean#L37232) | The shared flip preserves joint entropy of array and controlling bit. | Any initial law. |
| Target preparation | [Orbit.bit_marginal](../checks/SpineOrbit.lean#L37243) | Keeping the coarse bit beside the targets preserves the target marginal. | The coarse bit is a function of the label. |
| Target preparation | [Orbit.bit_read](../checks/SpineOrbit.lean#L37248) | Information recovered from the array equals initial bit entropy less residual uncertainty. | The controlling bit is retained. |
| Target preparation | [Orbit.bit_gain](../checks/SpineOrbit.lean#L37255) | The change in joint target entropy equals the change in information about the controlling bit. | Shared reversible flip. |
| Target preparation | [Orbit.bit_projection](../checks/SpineOrbit.lean#L37268) | Entropy gain of one target is bounded by the information the array carries about the bit. | Bit marginal and joint entropy of the bit and that target are conserved. |
| Target preparation | [Orbit.one_gain](../checks/SpineOrbit.lean#L37291) | Each flipped target gains at most the information the final array carries about the bit. | Same bit controls all flips. |
| Target preparation | [Orbit.flip_gain](../checks/SpineOrbit.lean#L37313) | Total correlation gain is bounded by (n−1) times final bit information plus initial bit information. | Arbitrarily correlated inputs allowed. |
| Target preparation | [Orbit.flip_ceiling](../checks/SpineOrbit.lean#L37322) | Gain is at most (n−1) times the entropy of the bit. | At least one target and zero initial mutual information with the bit. |
| Target preparation | [Orbit.flip_attain](../checks/SpineOrbit.lean#L37333) | Blank targets achieve exactly (n−1) times the bit entropy. | Any visit distribution and a nonempty array. |
| Target preparation | [Orbit.ready_cost](../checks/SpineOrbit.lean#L37359) | Prepared blanks have n log 2 of conditional entropy deficit even after the flip. | Any label law and any Boolean function of the label. |
| Divided phase readout | [Orbit.leg_overlap](../checks/SpineOrbit.lean#L37012) | One binary mode contributes the average of unity and the relative phase. | Equal amplitudes. |
| Divided phase readout | [Orbit.column_overlap](../checks/SpineOrbit.lean#L37021) | The joint overlap factors over the binary modes. | Product preparation. |
| Divided phase readout | [Orbit.column_zero](../checks/SpineOrbit.lean#L37028) | Distinct visits have a vanishing overlap factor. | Visits within the first 2^k positive updates. |
| Divided phase readout | [Orbit.column_orthogonal](../checks/SpineOrbit.lean#L37045) | The phase columns have identity Gram matrix. | Exact dyadic phases. |
| Divided phase readout | [Orbit.column_complete](../checks/SpineOrbit.lean#L37059) | The phase columns span the binary register. | The register has k two-level modes. |
| Divided phase readout | [Orbit.split_turn](../checks/SpineOrbit.lean#L37068) | One update factors into the selected half-frequency turns. | Positive reference gap g. |
| Divided phase readout | [Orbit.split_evolution](../checks/SpineOrbit.lean#L37082) | The additive energy spectrum generates the phase columns. | Positive exponential convention and a uniform initial amplitude. |
| Divided phase readout | [Orbit.split_top](../checks/SpineOrbit.lean#L37097) | The all-on configuration has energy g(1−2^(−k)). | Dyadically divided gaps. |
| Divided phase readout | [Orbit.split_range](../checks/SpineOrbit.lean#L37109) | All energies lie between zero and the all-on energy below g. | Positive reference gap. |
| Divided phase readout | [Orbit.split_decode](../checks/SpineOrbit.lean#L37122) | The adjoint sends each column to its own label with unit amplitude. | Exact joint readout. |
| Divided phase readout | [Orbit.decoded_action](../checks/SpineOrbit.lean#L37135) | A coarse function of the decoded label controls a reversible target operation. | The label is retained and each action is a permutation. |
| Divided phase readout | [Orbit.decoded_fanout](../checks/SpineOrbit.lean#L37154) | A Boolean function of the update aligns every prepared target with that bit. | All targets initially false and shared controlled flips available. |
| Depth entropy | [Orbit.sampled_bound](../checks/SpineOrbit.lean#L36811) | The register stays at or below k over the first 2^k positive updates. | Start aligned with register zero. |
| Depth entropy | [Orbit.sampled_top](../checks/SpineOrbit.lean#L36821) | The second half of a doubled observation range has constant new depth. | The depth follows the reversible phase rule. |
| Depth entropy | [Orbit.depth_split](../checks/SpineOrbit.lean#L36842) | Doubling the range halves the old probabilities and places half the mass at the new depth. | Uniform sampling over positive update counts. |
| Depth entropy | [Orbit.depth_entropy_step](../checks/SpineOrbit.lean#L36875) | The new depth entropy is log 2 plus half the old entropy. | The two halves have disjoint depth supports. |
| Depth entropy | [Orbit.depth_entropy_closed](../checks/SpineOrbit.lean#L36887) | The depth entropy is 2(1−2^(−k)) log 2 nats. | Uniform sample from 1 through 2^k. |
| Depth entropy | [Orbit.depth_ceiling](../checks/SpineOrbit.lean#L36994) | The depth alone has strictly less than two bits of entropy. | The uniform update ensemble excludes the initial state. |
| Depth entropy | [Orbit.depth_clear](../checks/SpineOrbit.lean#L36899) | Ideal clearing of depth alone costs kT times its entropy. | No readable side information. |
| Depth entropy | [Orbit.doubling_id](../checks/SpineOrbit.lean#L36916) | At update 2^i the controller is at depth i. | All k+1 states occur within the same horizon. |
| Depth entropy | [Orbit.doubling_clear](../checks/SpineOrbit.lean#L36921) | The ideal threshold is kT log(k+1) for equal weight on the doubling events. | The sampling distribution changes while the dynamics stay fixed. |
| Depth entropy | [Orbit.opposite_read](../checks/SpineOrbit.lean#L36935) | A half-plane test with a boundary convention separates antipodal phases. | Exact binary phase classification. |
| Depth entropy | [Orbit.phase_sample_injective](../checks/SpineOrbit.lean#L36945) | One binary test on each of the first k modes identifies the visit within the first 2^k positive updates. | The divided frequencies and aligned start are known. |
| Depth entropy | [Orbit.phase_clear](../checks/SpineOrbit.lean#L36971) | With depth decoded from the phase readings the ideal conditional clearing threshold is zero. | Any sampling law on the finite horizon. The decoded side information is retained. |
| Depth entropy | [Orbit.depth_with_phases](../checks/SpineOrbit.lean#L36984) | Clearing the depth and all k sampled phase bits together costs kT k log 2. | Uniform visits and no further side information. |
| Adaptive depth | [Orbit.edge_unique](../checks/SpineOrbit.lean#L36613) | At most one coordinate can be the first rejected mode. | The port uses a common acceptance set. |
| Adaptive depth | [Orbit.depth_inverse](../checks/SpineOrbit.lean#L36624) | The phase-controlled register update is its own inverse at a fixed phase vector. | Swap adjacent register values at the first rejection. |
| Adaptive depth | [Orbit.depth_advance](../checks/SpineOrbit.lean#L36656) | The register advances at a power of two and keeps the probe interaction disabled. | The phase vector follows the divided spectrum. |
| Adaptive depth | [Orbit.adaptive_path](../checks/SpineOrbit.lean#L36685) | At positive sample r the depth register k satisfies r ≤ 2^k < 2r and exactly one interaction has occurred. | The register starts at zero with all phases aligned. |
| Adaptive depth | [Orbit.adaptive_local](../checks/SpineOrbit.lean#L36700) | Register and probe updates depend only on coordinates zero through k. | This concerns the decision at the current visit. The full phase vector still evolves. |
| Adaptive depth | [Orbit.depth_required](../checks/SpineOrbit.lean#L36711) | At sample 2^j any prefix policy avoiding re-entry must check more than j modes. | The condition holds even for an externally chosen sequence of prefix lengths. |
| Adaptive depth | [Orbit.finite_depth_hit](../checks/SpineOrbit.lean#L36717) | Any finite set of available prefix lengths permits a positive return. | The state selecting the length can vary arbitrarily. |
| Adaptive depth | [Orbit.adaptive_power](../checks/SpineOrbit.lean#L36724) | The adaptive register is j at sample 2^j and the test checks j+1 modes. | The depth requirement is attained at these samples. |
| Adaptive depth | [Orbit.depth_capacity](../checks/SpineOrbit.lean#L36739) | Tracking this register through sample 2^j requires at least j+1 distinguishable controller states. | An exact decoder must recover the register at every sample. |
| Adaptive depth | [Orbit.adaptive_rotor](../checks/SpineOrbit.lean#L36751) | The local state stays dephased and the slot retains the full entropy gain as mutual information at every positive update. | One extra two-visit interaction would restore the joint input. |
| Adaptive depth | [Orbit.finite_depth_echo](../checks/SpineOrbit.lean#L36776) | Every finite controller choosing prefix lengths eventually restores the initial interaction state. | The same operation twice restores the input. Acceptance always applies it. |
| Depth and access | [Orbit.half_base](../checks/SpineOrbit.lean#L36458) | The first divided mode advances by half a turn. | Sample at full returns of the main rotor. |
| Depth and access | [Orbit.half_mode_square](../checks/SpineOrbit.lean#L36462) | Two increments of each slower mode give one increment of its predecessor. | The frequency halves at every level. |
| Depth and access | [Orbit.prefix_hit](../checks/SpineOrbit.lean#L36473) | The first k phases pass the alignment test exactly at multiples of 2^k. | The same acceptance set contains +1 and excludes −1. |
| Depth and access | [Orbit.all_miss](../checks/SpineOrbit.lean#L36502) | Every positive sample fails the simultaneous test across all modes. | The detector can reject on the basis of any coordinate. |
| Depth and access | [Orbit.half_limit](../checks/SpineOrbit.lean#L36508) | At sample numbers 2^k the entire phase vector tends to alignment in the product topology. | Every fixed coordinate is eventually exactly aligned. |
| Depth and access | [Orbit.all_not_open](../checks/SpineOrbit.lean#L36521) | The all-mode test contains no product neighbourhood of alignment. | It can reject an arbitrarily distant mode. |
| Depth and access | [Orbit.depth_echo](../checks/SpineOrbit.lean#L36531) | The earliest reduced recovery with k monitored modes is at update 2^k+1. | The initial state is changed by dephasing. |
| Depth and access | [Orbit.divided_return](../checks/SpineOrbit.lean#L36560) | The phase increments come from frequencies g/2, g/4 and so on at successive primary returns. | The primary gap g is positive. Division is prescribed. |
| Depth and access | [Orbit.depth_lock](../checks/SpineOrbit.lean#L36567) | Checking every mode keeps the reduced state dephased at every positive update. | All infinitely many coordinates can veto a visit. |
| Depth and access | [Orbit.sensor_echo](../checks/SpineOrbit.lean#L36578) | A real sensor continuous at alignment in the product topology permits recovery at every positive tolerance. | An accepted sample triggers the full interaction. |
| Depth and access | [Orbit.rotor_depth_test](../checks/SpineOrbit.lean#L36587) | The same rotor model exhibits finite-depth echoes, infinite veto and continuous-sensor recovery. | The phase ladder and detector are inputs. |
| Phase recurrence | [Orbit.turn_recurrent](../checks/SpineOrbit.lean#L36283) | Powers of a fixed group element enter every identity neighbourhood arbitrarily late. | Compact first-countable topological group. This includes any finite product of circles. |
| Phase recurrence | [Orbit.exact_turn_iff](../checks/SpineOrbit.lean#L36300) | The second phase never realigns exactly at a positive primary return iff the gap ratio is irrational. | A positive primary gap defines the return grid. |
| Phase recurrence | [Orbit.phase_away](../checks/SpineOrbit.lean#L36334) | The first interaction is retained until the phase revisits the active set. | The phase translates reversibly and controls a fixed reversible operation. |
| Phase recurrence | [Orbit.phase_first_return](../checks/SpineOrbit.lean#L36344) | The update at the first positive re-entry applies the same operation a second time. | Membership is tested before advancing the phase. |
| Phase recurrence | [Orbit.narrow_phase](../checks/SpineOrbit.lean#L36362) | Any finite list of nonzero phase offsets can be excluded by a sufficiently small positive window. | No exact return occurs during the specified orbit. |
| Phase recurrence | [Orbit.phase_echo_iff](../checks/SpineOrbit.lean#L36381) | A reduced input changed by dephasing recovers exactly iff the phase re-enters the interaction set. | Every accepted visit executes the full identical two-gate block. |
| Phase recurrence | [Orbit.phase_finite_delay](../checks/SpineOrbit.lean#L36402) | A positive window can hide an eventual echo beyond any prescribed finite history. | The window may shrink as the requested history length grows. |
| Phase recurrence | [Orbit.rotor_phase_recovery](../checks/SpineOrbit.lean#L36422) | Successive rotor gaps select exact recurrence by their ratio. Every neighbourhood of alignment yields an echo. | The two gaps are fixed for the sampled evolution. Irrationality is conditional. |
| Transport and return | [Orbit.route_out](../checks/SpineOrbit.lean#L36148) | The carrier advances by one position per update and interacts once before any return. | The conditional port operation is an equivalence. |
| Transport and return | [Orbit.route_line](../checks/SpineOrbit.lean#L36160) | On integer translation the carrier leaves the port after one interaction. | The path has no wraparound. |
| Transport and return | [Orbit.route_lap](../checks/SpineOrbit.lean#L36165) | One lap on a ring brings the same carrier back to the port with one interaction completed. | The ring has positive length. |
| Transport and return | [Orbit.routed_line](../checks/SpineOrbit.lean#L36175) | The qubit remains dephased at every positive update while the original slot keeps exactly the gained entropy as mutual information. | An additional interaction with that displaced slot would recover the joint input. |
| Transport and return | [Orbit.routed_ring](../checks/SpineOrbit.lean#L36188) | A ring of length L keeps the reduced state dephased through update L and restores the joint input at L+1. | The position and quantum state both return after 2L updates. |
| Transport and return | [Orbit.routed_first_echo](../checks/SpineOrbit.lean#L36213) | The first positive return of a coherent reduced input occurs exactly at L+1. | A coherent input differs from its pinched state. |
| Transport and return | [Orbit.port_agreement](../checks/SpineOrbit.lean#L36230) | Line and ring produce the same reduced states through update L and disagree at L+1. | Only the probe and reference are observed. |
| Transport and return | [Orbit.rotor_finite_history](../checks/SpineOrbit.lean#L36250) | For every finite observation length there is an exact rotor example with matching local histories and different recovery behaviour. | The line retains one bit of mutual information at every positive update. |
| Returning correlations | [Orbit.visit_double](../checks/SpineOrbit.lean#L35922) | Two equal visits act as one gate with twice the phase increment. | The same joint state is carried into the second visit. |
| Returning correlations | [Orbit.visit_slot](../checks/SpineOrbit.lean#L35936) | The slot marginal is unchanged after two visits for arbitrary probe-reference input. | The initial joint state is a product with the diagonal emission. |
| Returning correlations | [Orbit.visit_return](../checks/SpineOrbit.lean#L35964) | Four visits restore the entire prepared joint input. | Two visits give relative phase π on occupied slots. Only emitted configurations are required. |
| Returning correlations | [Orbit.visit_correlation](../checks/SpineOrbit.lean#L35994) | Quantum mutual information after two visits equals the local entropy gained in dephasing. | Any qubit with finite reference and the fair independent emission. |
| Returning correlations | [Orbit.fresh_persists](../checks/SpineOrbit.lean#L36005) | The reduced probe stays dephased for any positive number of two-visit blocks. | Each block starts with a fresh independent slot. |
| Returning correlations | [Orbit.same_returns](../checks/SpineOrbit.lean#L36019) | Retaining the original slot restores the input after every multiple of four visits. | The joint state remains available between visits. |
| Returning correlations | [Orbit.marginal_ambiguity](../checks/SpineOrbit.lean#L36027) | Two reachable states can have equal marginals and distinct next probe outputs. | Compare a coherent input with its dephased version. |
| Returning correlations | [Orbit.rotor_hidden_memory](../checks/SpineOrbit.lean#L36046) | At the rotor setting the two reachable states share one bit and zero bits respectively, with identical marginal states. | The example starts from a Bell pair or its dephased version. |
| Returning correlations | [Orbit.rotor_no_local_rule](../checks/SpineOrbit.lean#L36080) | No function of both current marginals predicts the next probe state for all these preparations. | The update reuses the same physical slot. |
| Returning correlations | [Orbit.rotor_revisit](../checks/SpineOrbit.lean#L36095) | The same-slot model alternates between recovery and dephasing while fresh slots preserve dephasing. | One block consists of two identical visits at the first balanced rotor increment. |
| Repeated rotor readout | [Orbit.read_complement](../checks/SpineOrbit.lean#L35702) | The squared conditional probe overlap after one pass is 1−p. | Emission and readout share the same phase increment. The probe purifies a flat meter. |
| Repeated rotor readout | [Orbit.read_once_iff](../checks/SpineOrbit.lean#L35712) | One pass gives orthogonal branches exactly when writing is certain. | One of the two branches then has zero probability. |
| Repeated rotor readout | [Orbit.read_twice_square](../checks/SpineOrbit.lean#L35720) | After two equal passes the squared overlap is (1−2p)². | The same charge controls both passes. |
| Repeated rotor readout | [Orbit.read_twice_iff](../checks/SpineOrbit.lean#L35729) | Perfect two-pass separation is equivalent to maximum binary write entropy. | The equivalence holds for any common phase increment. |
| Repeated rotor readout | [Orbit.read_minimum](../checks/SpineOrbit.lean#L35737) | Two is the least number of repeated increments separating the branches at a fair write. | The count is over nonnegative integers. |
| Repeated rotor readout | [Orbit.signal_repeat](../checks/SpineOrbit.lean#L35751) | Squaring the full phase gate doubles the action parameter. | This is a matrix identity on the complete probe, reference and slot space. |
| Repeated rotor readout | [Orbit.earliest_fair](../checks/SpineOrbit.lean#L35761) | The first positive balanced emission is at π/(2d). | Positive oscillator gap d. |
| Repeated rotor readout | [Orbit.rotor_difference](../checks/SpineOrbit.lean#L35784) | The level difference is the finite Kerr–Newman rotational energy draw. | Fixed entropy and charge parameters in the supplied energy model. |
| Repeated rotor readout | [Orbit.rotor_fair_beat](../checks/SpineOrbit.lean#L35788) | The earliest balanced write is the first positive return of the fourth power of the rotor phase. | The positive energy difference is shared by the contact and the readout. |
| Repeated rotor readout | [Orbit.rotor_read_depth](../checks/SpineOrbit.lean#L35807) | Two copies of the same gate create log 2 nats of slot mutual information at the earliest balanced write. | The probe starts as a purification of the flat meter. |
| Repeated rotor readout | [Orbit.rotor_guarded_balance](../checks/SpineOrbit.lean#L35827) | The common rotor setting gives the fixed-reserve error and mean draw limits for the guarded motor. | The ramp source and thermal gaps are still prepared. |
| Repeated rotor readout | [Orbit.emission_channel](../checks/SpineOrbit.lean#L35854) | Tracing the emitted slot after a balanced contact and π readout dephases the probe qubit exactly. | The input qubit may be entangled with any finite reference. |
| Repeated rotor readout | [Orbit.rotor_channel](../checks/SpineOrbit.lean#L35892) | Two identical gates at the earliest balanced rotor action implement exact reduced dephasing. | The emitted slot starts independent of the probe-reference input. |
| Shared emission | [Orbit.signal_unit](../checks/SpineOrbit.lean#L35521) | The slot charge controls a unitary phase on the probe with a spectator reference. | The coupling is diagonal in the emitted slot basis. |
| Shared emission | [Orbit.signal_blocks](../checks/SpineOrbit.lean#L35534) | The joint output has classical slot blocks with pure conditional probe-reference states. | The emitted state is diagonal after tracing out the source. |
| Shared emission | [Orbit.signal_kept](../checks/SpineOrbit.lean#L35550) | The entire reduced slot density matrix survives the interaction unchanged. | The probe starts in a purification of the flat meter. |
| Shared emission | [Orbit.signal_load](../checks/SpineOrbit.lean#L35563) | The post-interaction slot drives the same reversible word encoder as the single-emission construction. | The word and the probe use the same emission. |
| Shared emission | [Orbit.signal_probe](../checks/SpineOrbit.lean#L35568) | Tracing out the slot gives the earlier binary probe mixture exactly. | Every occupied label has the same charge. |
| Shared emission | [Orbit.signal_information](../checks/SpineOrbit.lean#L35602) | The probe-reference pair and emitted slot share h(p) nats of quantum mutual information. | The relative phase is π. |
| Shared emission | [Orbit.signal_separated](../checks/SpineOrbit.lean#L35608) | Pinching the control bit factors the joint output into the dephased probe-reference state and the original emitted state. | The conclusion holds at every phase. |
| Shared emission | [Orbit.signal_law](../checks/SpineOrbit.lean#L35629) | The label read from the surviving slot has the reset input distribution. | The label includes the blank outcome. |
| Shared emission | [Orbit.signal_cost](../checks/SpineOrbit.lean#L35648) | The finite mean debit equals kT times shared information minus residual flag entropy in energy units, up to a bounded excess. | The same joint state supplies the label and the mutual information at phase π. |
| Shared emission | [Orbit.signal_balance](../checks/SpineOrbit.lean#L35658) | The limiting relation between normalised debit, local dephasing gain and residual entropy uses one joint preparation at each length. | The reserve is fixed and the source dimension grows with tape length. |
| Shared emission | [Orbit.signal_whole](../checks/SpineOrbit.lean#L35667) | Pinching the probe control increases the full joint entropy by log 2. | The slot is retained in the entropy calculation. |
| Shared emission | [Orbit.signal_split](../checks/SpineOrbit.lean#L35680) | The whole dephasing gain equals the local probe-reference gain plus the original slot mutual information. | At phase π the latter is exactly the write entropy. |
| Guarded energy | [Orbit.paid_prefix_exists](../checks/SpineOrbit.lean#L35337) | All affordable gaps form an initial segment of the tape. | The gap profile is increasing. |
| Guarded energy | [Orbit.ramp_prefix_state](../checks/SpineOrbit.lean#L35351) | The guarded final flag and draw match the unrestricted values at the affordable cutoff on each word. | The preparation uses leading ones followed by zeros. |
| Guarded energy | [Orbit.ramp_prefix_mean](../checks/SpineOrbit.lean#L35385) | The guarded mean draw and error reduce to one common cutoff. | The cutoff is determined by the starting balance. |
| Guarded energy | [Orbit.prefix_step](../checks/SpineOrbit.lean#L35396) | One more visit changes mean draw by the occupation step times the new gap. | The single emission supplies the required marginals. |
| Guarded energy | [Orbit.prefix_entropy](../checks/SpineOrbit.lean#L35411) | The entropy decrease bounds the mean draw in units of kT from below at every prefix. | The endpoint gap difference controls the finite discrepancy. |
| Guarded energy | [Orbit.ramp_dissipation](../checks/SpineOrbit.lean#L35440) | Mean draw exceeds or equals kT times the flag entropy decrease with an explicit finite upper bound on the difference. | This concerns marginal flag entropy and signed reservoir draw. |
| Guarded energy | [Orbit.ramp_energy_limit](../checks/SpineOrbit.lean#L35459) | At fixed reserve the limiting mean draw equals kT times the limiting flag entropy decrease. | Correlated single-emission words and guarded swaps. |
| Guarded energy | [Orbit.ramp_zero_gain](../checks/SpineOrbit.lean#L35477) | For p above one half the initially empty reservoir gains a strictly positive limiting mean energy. | The early signed gaps are negative for sufficiently long tapes. |
| Guarded energy | [Orbit.ramp_probe_balance](../checks/SpineOrbit.lean#L35489) | Normalised limiting draw plus residual flag entropy plus probe dephasing gain equals log 2. | Two constructions with the same write probability. The probe requires differential phase π. |
| Refused exchanges | [Orbit.ramp_refused](../checks/SpineOrbit.lean#L35172) | A label selecting an unaffordable gap leaves the entire loaded state unchanged except for cursor position at every prefix. | All later gaps are at least as large and every later cell is zero. |
| Refused exchanges | [Orbit.ramp_exact_error](../checks/SpineOrbit.lean#L35215) | Guarded error equals nominal error plus the full unrestricted overdraft probability. | A refused word would have ended with a zero under unrestricted exchange. |
| Refused exchanges | [Orbit.ramp_count_error](../checks/SpineOrbit.lean#L35238) | The final occupation is the scheduled occupation after discounting the unaffordable cells. | The gaps increase and the nonblank labels have equal weight. |
| Refused exchanges | [Orbit.ramp_floor](../checks/SpineOrbit.lean#L35257) | Every tape length has error at least the smaller of the original occupation and the Gibbs occupation at the reserve. | Nonnegative reserve and both write outcomes possible. |
| Refused exchanges | [Orbit.ramp_window](../checks/SpineOrbit.lean#L35285) | The finite error is within one occupation step above the floor. | The step size is p/(N+1). |
| Refused exchanges | [Orbit.ramp_limit](../checks/SpineOrbit.lean#L35300) | At fixed reserve the error converges to the exact floor as the number of cells increases. | One emission supplies the correlated word. |
| Refused exchanges | [Orbit.ramp_target](../checks/SpineOrbit.lean#L35310) | To beat ε eventually requires and suffices to have w greater than kT log((1−ε)/ε). | Strict target with 0 < ε ≤ p. Applies to this guard and preparation. |
| Single emission | [Orbit.emission_flat](../checks/SpineOrbit.lean#L34974) | A pure equal-amplitude source gives a uniform label on N+1 values. | The label basis and source vector are prepared. |
| Single emission | [Orbit.ramp_emission](../checks/SpineOrbit.lean#L35022) | A reversible controlled addition into blank bits reads the emitted pair as a word of leading ones followed by zeros. | The diagonal pair output of a single spin contact supplies the control. |
| Single emission | [Orbit.ramp_load](../checks/SpineOrbit.lean#L34985) | The probability of a one at position i equals p − i p/(N+1). | Position zero is the controller. Positions 1 through N supply the cells. |
| Single emission | [Orbit.ramp_entropy](../checks/SpineOrbit.lean#L35034) | The full word entropy is h(p) + p log(N+1). | The word uniquely determines the emission outcome. |
| Single emission | [Orbit.ramp_forbidden](../checks/SpineOrbit.lean#L35042) | A later one implies every earlier bit was one. | The joint law excludes all transitions from zero to one. |
| Single emission | [Orbit.ramp_operation](../checks/SpineOrbit.lean#L35052) | Mean draw and nominal final error match the independent preparation. | The comparison runs the unrestricted motor on the same gaps. |
| Single emission | [Orbit.ramp_spent](../checks/SpineOrbit.lean#L35060) | Each input incurs at most one nonzero debit at the end of its run of ones. | A constant word incurs zero draw. |
| Single emission | [Orbit.ramp_short](../checks/SpineOrbit.lean#L35082) | Overdraft occurs precisely when the emission label selects a gap above the reserve. | Nonnegative initial balance. |
| Single emission | [Orbit.ramp_risk](../checks/SpineOrbit.lean#L35104) | The exact overdraft probability is p/(N+1) times the number of unaffordable gaps. | The emission supplies equal probability for every nonblank label. |
| Single emission | [Orbit.ramp_guarded](../checks/SpineOrbit.lean#L35115) | The guarded error is bounded by the nominal error plus the exact overdraft probability. | The guarded motor skips unaffordable swaps. |
| Single emission | [Orbit.ramp_tail](../checks/SpineOrbit.lean#L35125) | The probability of any unrestricted overdraft is at most 1/(1+exp(w/kT)). | The first unaffordable gap bounds the number of possible offending labels. |
| Single emission | [Orbit.ramp_accuracy](../checks/SpineOrbit.lean#L35159) | The guarded error is at most p/(N+1) + 1/(1+exp(w/kT)). | This bound applies to the correlated word from one emission. |
| Exact reserve | [Orbit.final_gap_pos](../checks/SpineOrbit.lean#L34803) | The last cell has positive gap for every nonempty run. | The initial occupation lies strictly between zero and one. |
| Exact reserve | [Orbit.reserve_ceiling](../checks/SpineOrbit.lean#L34813) | The last gap plus the negative part of the first bounds every cumulative draw. | The bound covers every word and visit. |
| Exact reserve | [Orbit.reserve_witness](../checks/SpineOrbit.lean#L34843) | One word draws the full bound at the last visit. | The initial bit depends on the sign of the first gap. |
| Exact reserve | [Orbit.reserve_exact](../checks/SpineOrbit.lean#L34872) | All words avoid overdraft exactly when the starting balance covers that bound. | The comparison concerns the unrestricted run on the programmed tape. |
| Exact reserve | [Orbit.reserve_fair](../checks/SpineOrbit.lean#L34882) | For a fair write the exact reserve is kT log(2N+1). | N is the positive number of thermal cells. |
| Exact reserve | [Orbit.reserve_operation](../checks/SpineOrbit.lean#L34903) | With sufficient reserve the guarded motor has exactly the original final error and mean draw. | The input word follows the independent thermal law. |
| Exact reserve | [Orbit.guarded_mean_limit](../checks/SpineOrbit.lean#L34914) | With the exact reserve at each length the guarded mean draw approaches kT times the collective mutual information. | The initial write follows the first-slot law with both outcomes possible. |
| Exact reserve | [Orbit.reserve_risk_zero](../checks/SpineOrbit.lean#L34922) | Zero probability of any unrestricted overdraft is equivalent to covering the worst-case reserve. | Every finite input word has positive probability. |
| Exact reserve | [Orbit.fair_guarded](../checks/SpineOrbit.lean#L34936) | At nominal error r the exact fair-bit reserve for zero overdraft risk is kT log((1−r)/r). | The attainable r values are 1/(2(N+1)). |
| Finite reserve | [Orbit.spent_step](../checks/SpineOrbit.lean#L34566) | A single visit changes cumulative draw by the gap times the occupation difference. | All prefixes use the same loaded tape and gap profile. |
| Finite reserve | [Orbit.path_cap](../checks/SpineOrbit.lean#L34609) | A corrected terminal draw bounds every prefix draw on the same word. | Successive programmed gaps increase. |
| Finite reserve | [Orbit.cap_mean](../checks/SpineOrbit.lean#L34656) | The mean of the path bound is controlled by initial and residual entropy plus a signed-gap correction. | Only individual occupations are prescribed. |
| Finite reserve | [Orbit.short_bound](../checks/SpineOrbit.lean#L34673) | Bound the probability that any prefix of the unrestricted run overdraws. | The bound includes temporary overdrafts even when the final balance recovers. |
| Finite reserve | [Orbit.reserve_sufficient](../checks/SpineOrbit.lean#L34689) | A single sufficient reserve bounds shortfall probability at every length. | The residual entropy is at most log 2. |
| Finite reserve | [Orbit.reserve_eventual](../checks/SpineOrbit.lean#L34697) | For long independent tapes the sufficient reserve loses the residual entropy term. | Occupation tends to zero as the tape grows. |
| Finite reserve | [Orbit.funded_twice](../checks/SpineOrbit.lean#L34713) | A guarded swap at a fixed address is an involution. | Exchange only if both endpoint balances are nonnegative. |
| Finite reserve | [Orbit.funded_safe](../checks/SpineOrbit.lean#L34737) | Every guarded trajectory preserves energy and a nonnegative reservoir balance. | The cursor advances on a skipped exchange too. |
| Finite reserve | [Orbit.funded_agrees](../checks/SpineOrbit.lean#L34750) | The guarded and original trajectories coincide throughout a run with no overdraft. | The condition tests the unrestricted trajectory. |
| Finite reserve | [Orbit.funded_error](../checks/SpineOrbit.lean#L34773) | Final error is at most nominal error plus the probability of any unrestricted overdraft. | The guarded process uses the same initial input. |
| Finite reserve | [Orbit.funded_accuracy](../checks/SpineOrbit.lean#L34786) | For any positive tolerance a sufficient finite reserve gives error below tolerance on all sufficiently long tapes. | Independent thermal preparation and programmed gap profile. The bound is sufficient only. |
| Reversible cursor | [Orbit.motor_conserves](../checks/SpineOrbit.lean#L34401) | Every iterate preserves tape energy plus the reservoir balance. | The flag and cursor have zero assigned energy. The real balance can become negative. |
| Reversible cursor | [Orbit.motor_trace](../checks/SpineOrbit.lean#L34410) | The cursor visits successive cells, moving the preceding bit into each visited cell. | The initial flag is coordinate zero of the input word. |
| Reversible cursor | [Orbit.motor_draw](../checks/SpineOrbit.lean#L34430) | The reservoir draw on a word sums each gap times the change in occupation of its cell. | The cursor starts at zero and traverses the loaded window once. |
| Reversible cursor | [Orbit.motor_thermal](../checks/SpineOrbit.lean#L34448) | The programmed gaps give the prescribed thermal occupations. | The gap profile depends on the initial probability and run length. |
| Reversible cursor | [Orbit.motor_mean](../checks/SpineOrbit.lean#L34459) | Mean reservoir draw equals the earlier sum of mean energy gains. | Only the individual occupations enter this expectation. |
| Reversible cursor | [Orbit.motor_error](../checks/SpineOrbit.lean#L34473) | The final occupation is p/(N+1). | The input marginals follow the prescribed ladder. |
| Reversible cursor | [Orbit.motor_product](../checks/SpineOrbit.lean#L34487) | Independent thermal bits realise the required input marginals. | The first bit is the incoming write. |
| Reversible cursor | [Orbit.motor_peak](../checks/SpineOrbit.lean#L34508) | A word of ones followed by zero draws the full last gap. | This supplies a lower bound on worst-case draw. |
| Reversible cursor | [Orbit.motor_support](../checks/SpineOrbit.lean#L34520) | Every finite word has positive probability. | The independent preparation has initial occupation strictly between zero and one. |
| Reversible cursor | [Orbit.motor_limit](../checks/SpineOrbit.lean#L34529) | Mean reservoir draw approaches kT times the collective mutual information. | Independent thermal preparation and the first-slot write law. |
| Reversible cursor | [Orbit.motor_overdraw](../checks/SpineOrbit.lean#L34540) | Every fixed finite balance is exceeded with positive probability for all sufficiently long runs. | Applies to this family of gap profiles and preparations. |
| Thermal swaps | [Orbit.cell_gibbs](../checks/SpineOrbit.lean#L34189) | A two-level cell with signed energy difference kT log((1−q)/q) has thermal occupation q. | Both occupations are positive. |
| Thermal swaps | [Orbit.cell_exchange](../checks/SpineOrbit.lean#L34286) | Swapping a bit with a fresh cell exchanges their laws and preserves independence. | The input law is a product. |
| Thermal swaps | [Orbit.swap_prefix](../checks/SpineOrbit.lean#L34300) | Each prefix realises the prescribed occupation and accumulated mean energy delivered to the cells. | The protocol supplies fresh Gibbs cells and externally controlled swaps. |
| Thermal swaps | [Orbit.cell_bounds](../checks/SpineOrbit.lean#L34226) | The finite heat in units of kT lies between the entropy decrease and that decrease plus an explicit endpoint correction. | Equal steps in occupation with 0 < p < 1. |
| Thermal swaps | [Orbit.cell_limit](../checks/SpineOrbit.lean#L34267) | The normalised heat approaches binary entropy as the residual tends to zero. | The number of fresh cells increases. |
| Thermal swaps | [Orbit.swap_residual](../checks/SpineOrbit.lean#L34323) | Every nonempty finite run leaves both bit values possible. | Finite signed energy differences at positive temperature. |
| Thermal swaps | [Orbit.drive_swaps](../checks/SpineOrbit.lean#L34330) | The limiting cell energy gain equals kT times the shared information in the two groups. | The decoded write law is used as input with no side information. |
| Thermal swaps | [Orbit.swap_gap_limit](../checks/SpineOrbit.lean#L34345) | The prescribed final energy difference diverges as the error tends to zero. | Fixed positive temperature and initial occupation. |
| Restoring the groups | [Orbit.gather_output](../checks/SpineOrbit.lean#L34101) | A permutation of both groups returns the write to one target and blanks the second while preserving every mask. | The two outputs encode the same flag. |
| Restoring the groups | [Orbit.one_reuse](../checks/SpineOrbit.lean#L34108) | Restoring one target with its own masks available costs kT H(C) in the ideal clearing model. | The other group and original flag are unavailable. |
| Restoring the groups | [Orbit.joint_reuse](../checks/SpineOrbit.lean#L34120) | Restoring both targets jointly has the same threshold as restoring one. | Both sets of masks are retained. |
| Restoring the groups | [Orbit.isolated_reuse](../checks/SpineOrbit.lean#L34134) | The minimum sum of two separate marginal clearing budgets is twice the joint threshold. | Two separate clearings with no joint side information or shared ledger. |
| Restoring the groups | [Orbit.residual_budget](../checks/SpineOrbit.lean#L34146) | Residual entropy equals flag entropy plus final residual-mask mutual information and the mask entropy deficit. | Injective deterministic processing with unchanged mask capacity and initially independent uniform masks. |
| Restoring the groups | [Orbit.reuse_residual_floor](../checks/SpineOrbit.lean#L34162) | The residual must carry at least the initial flag entropy even if the masks are rearranged. | Include all additional outputs in the residual. |
| Restoring the groups | [Orbit.residual_tight](../checks/SpineOrbit.lean#L34170) | The first target after joint decoding attains the residual lower bound. | The other target is blank and the masks are unchanged. |
| Restoring the groups | [Orbit.drive_reuse](../checks/SpineOrbit.lean#L34177) | The ideal joint restoration threshold is kT times the mutual information originally shared by the groups. | First-slot occupation supplies the flag distribution. |
| Collective control | [Orbit.drive_read](../checks/SpineOrbit.lean#L34010) | Occupancy of the first slot supplies a binary control with the actual write law. | Definite incoming label and one transition. Read in the slot basis. |
| Collective control | [Orbit.drive_gain](../checks/SpineOrbit.lean#L34020) | The two groups share h(p) nats for every pair of mask counts. | A common control drives two reversible additions with independent uniform masks and blank targets. |
| Collective control | [Orbit.drive_balance](../checks/SpineOrbit.lean#L34025) | The averaged dephasing entropy gain plus the group mutual information is log 2. | Two uses of the same preparation law. The probe requires differential phase π. |
| Collective control | [Orbit.drive_access](../checks/SpineOrbit.lean#L34033) | The ideal flag clearing threshold rises from zero to kT times the group mutual information if one coordinate is inaccessible. | Only the first group is available as side information. |
| Collective control | [Orbit.drive_release](../checks/SpineOrbit.lean#L34052) | A reversible subtraction clears the flag and preserves both complete outputs. | The first group is fully readable. |
| Collective control | [Orbit.missing_collision](../checks/SpineOrbit.lean#L34059) | Different flag values can give the same incomplete view. | The readout ignores the sum coordinate or any one mask. |
| Collective control | [Orbit.missing_obstruction](../checks/SpineOrbit.lean#L34074) | No permutation of flag and incomplete view clears every input while preserving that view. | Nontrivial additive alphabet. Universal guarantee over inputs, independent of weights. |
| Conditioning on a write | [Orbit.attempt_push](../checks/SpineOrbit.lean#L33818) | The first slot is occupied with probability p and blank with probability 1 − p, independently of the second contact parameter. | The source starts with a definite label and one available transition. |
| Conditioning on a write | [Orbit.unknown_mix](../checks/SpineOrbit.lean#L33850) | The unconditional probe-reference state is the binary mixture induced by the first slot populations. | The local probe couples to first-slot energy. The other slot is ignored. |
| Conditioning on a write | [Orbit.unknown_entropy](../checks/SpineOrbit.lean#L33881) | At relative phase π the unconditional joint entropy is h(p). | The two pure conditional records are orthogonal. |
| Conditioning on a write | [Orbit.unknown_balance](../checks/SpineOrbit.lean#L33937) | Control dephasing adds log 2 − h(p) nats to the unconditional state. | The corresponding increase for a definite input is log 2 nats. |
| Conditioning on a write | [Orbit.unknown_fixed](../checks/SpineOrbit.lean#L33951) | The unconditional state is unchanged by control dephasing exactly when p equals one half. | Balanced mixed probe with a purifying reference and a π phase difference. |
| Conditioning on a write | [Orbit.unknown_reset](../checks/SpineOrbit.lean#L33963) | The ideal clearing threshold for the decoded classical flag without side information is kT h(p). | Applies to the decoded flag. It gives no heat estimate for dephasing the probe. |
| Conditioning on a write | [Orbit.fair_hidden](../checks/SpineOrbit.lean#L33976) | At a quarter turn the two orthogonal conditional records both map to their original average under control pinching. | No change in the unconditional probe-reference density matrix. |
| Reference access | [Orbit.bell_flat](../checks/SpineOrbit.lean#L33591) | A two-state reference suffices to purify the equal-energy Gibbs probe. | The probe and reference begin in a coherent entangled state. |
| Reference access | [Orbit.purified_channel](../checks/SpineOrbit.lean#L33610) | Each input matrix element is multiplied by the overlap of its two conditional probe-reference vectors. | Any finite purification of the initial probe state. |
| Reference access | [Orbit.branch_left](../checks/SpineOrbit.lean#L33639) | Ignoring the reference gives the original conditional probe state. | The interaction acts on the probe and system only. |
| Reference access | [Orbit.branch_right](../checks/SpineOrbit.lean#L33667) | The reference by itself is independent of the basis input. | No interaction acts on the reference. |
| Reference access | [Orbit.reference_orthogonal](../checks/SpineOrbit.lean#L33687) | At relative phase π the two joint conditional states have orthogonal supports. | The probe marginal is maximally mixed. |
| Reference access | [Orbit.branch_classical](../checks/SpineOrbit.lean#L33647) | Pinching the control bit makes the joint conditional states identical for every basis input. | This statement concerns the probe and its reference. |
| Reference access | [Orbit.branch_pinched_entropy](../checks/SpineOrbit.lean#L33727) | The entropy after control pinching equals the Shannon entropy of the probe’s initial control probabilities. | Condition on a definite system basis input and keep the purification. |
| Reference access | [Orbit.hidden_location](../checks/SpineOrbit.lean#L33778) | At phase π the write location is perfectly distinguishable jointly, invisible to either part alone and lost after control pinching. | Any finite purification of the flat probe. The conditional entropy gain is log 2 nats. |
| Probe readability | [Orbit.balanced_view](../checks/SpineOrbit.lean#L33421) | All probe inputs with equal control populations induce the same reduced system channel. | The unitary is diagonal in the probe control basis. |
| Probe readability | [Orbit.readable_iff](../checks/SpineOrbit.lean#L33453) | Two definite inputs give different probe outputs exactly when the probe has initial coherence and their phase factors differ. | Different output states can still overlap. |
| Probe readability | [Orbit.readable_slot](../checks/SpineOrbit.lean#L33551) | At differential phase π, the probe can distinguish the histories statistically exactly when its input has nonzero off-diagonal amplitude. | The pure balanced probe gives perfect discrimination. |
| Probe readability | [Orbit.flat_blind](../checks/SpineOrbit.lean#L33429) | The probe with two equal Gibbs energies retains its initial state for every system input. | The initial joint state is a product. |
| Probe readability | [Orbit.flat_information](../checks/SpineOrbit.lean#L33481) | The entropy gained by the observed system equals its final quantum mutual information with the flat probe. | The probe entropy is unchanged and the joint evolution is unitary. |
| Probe readability | [Orbit.flat_slot](../checks/SpineOrbit.lean#L33491) | The coherent and maximally mixed probes give identical early-flag pinching and the same reduced entropy gain. | Differential phase π. |
| Probe readability | [Orbit.flat_correlation](../checks/SpineOrbit.lean#L33534) | Strictly positive mutual information coexists with identical probe output for every definite history. | Both early and late histories have positive weight. |
| Probe readability | [Orbit.flat_recover](../checks/SpineOrbit.lean#L33523) | After dephasing the probe in the control basis, joint inverse access restores the entire input product. | The flat probe is retained. |
| Local energy probe | [Orbit.meter_unit](../checks/SpineOrbit.lean#L33148) | The two-state phase probe is unitary. | A balanced coherent input and a diagonal coupling to the carriers. |
| Local energy probe | [Orbit.meter_conserved](../checks/SpineOrbit.lean#L33278) | The probe commutes with every diagonal carrier energy. | The model does not account for preparation and replacement of probes. |
| Local energy probe | [Orbit.supported_charge](../checks/SpineOrbit.lean#L33196) | Every nonzero joint matrix entry connects histories of equal total emitted charge. | The one-transition source starts at a fixed level and is traced out after both slots. |
| Local energy probe | [Orbit.equal_blind](../checks/SpineOrbit.lean#L33222) | Equal coupling to both slots leaves the joint state unchanged for every interaction parameter. | Both slots carry the same type of conserved charge. |
| Local energy probe | [Orbit.contrast_cross](../checks/SpineOrbit.lean#L33263) | The squared early/late cross term is scaled by (1 + cos θ)/2. | θ is the coupling difference times the level drop and the interaction parameter. |
| Local energy probe | [Orbit.charge_pointer](../checks/SpineOrbit.lean#L33355) | The probe states for early and late writes are orthogonal at relative phase π. | Two possible write locations and balanced input amplitudes. |
| Local energy probe | [Orbit.contrast_read](../checks/SpineOrbit.lean#L33242) | At relative phase π the reduced channel on the prepared state is exactly early-flag pinching. | No flag encoder is used. |
| Local energy probe | [Orbit.contrast_limit](../checks/SpineOrbit.lean#L33311) | Repeated identical probes converge entrywise to the same pinching when cos θ < 1. | Fresh probe at each interaction. Probe outputs are ignored. |
| Registration of the write location | [Orbit.flag_encoded](../checks/SpineOrbit.lean#L32992) | The oscillator acts on the coherently encoded flag while the original system is a spectator. | Apply the fresh contact channel to every matrix block, including cross terms. |
| Registration of the write location | [Orbit.flag_reuse](../checks/SpineOrbit.lean#L33128) | The inverse encoding restores a blank flag in product with the output state. | The outgoing oscillator carriers remain outside the observed system. |
| Registration of the write location | [Orbit.flag_mixture](../checks/SpineOrbit.lean#L33014) | For any finite label map the reduced system mixes the identity and pinching across its label classes. | The mixing weight of the identity is the no-write product. |
| Registration of the write location | [Orbit.flag_half_turn](../checks/SpineOrbit.lean#L33118) | A single half turn implements the exact label pinching. | Positive coupling, a fresh pair and an active probe source. |
| Registration of the write location | [Orbit.slot_read_local](../checks/SpineOrbit.lean#L33048) | Both individual slot marginals remain fixed during partial registration. | One available transition in the original two-slot experiment and a definite input label. |
| Registration of the write location | [Orbit.slot_read_strength](../checks/SpineOrbit.lean#L33074) | The squared early/late cross term is multiplied by qₙ². | qₙ is the auxiliary contact sequence’s no-write product. |
| Registration of the write location | [Orbit.slot_read_rotor](../checks/SpineOrbit.lean#L33085) | Ordinary rotor returns suppress the write-location cross term and produce a strictly positive joint entropy gain in the limit. | Both write locations must be possible. Two fixed gaps drive the auxiliary contacts. |
| Joint record of two contacts | [Orbit.second_marginal](../checks/SpineOrbit.lean#L32773) | Keeping the first pair and interacting with a fresh second pair preserves the first pair’s reduced state. | One available source transition and a definite input label. |
| Joint record of two contacts | [Orbit.slot_cross](../checks/SpineOrbit.lean#L32869) | The early and late histories have a joint off-diagonal entry given by the overlap of their amplitudes. | The source and label are traced out only after both contacts. |
| Joint record of two contacts | [Orbit.slot_strength](../checks/SpineOrbit.lean#L32880) | The squared magnitude of the cross term equals p₁(1 − p₁)p₂. | p₂ is conditional on the source still being active. |
| Joint record of two contacts | [Orbit.slot_entropy_rise](../checks/SpineOrbit.lean#L32886) | Pinching on whether the first slot was occupied strictly increases joint entropy if both histories have positive weight. | The output pairs were retained coherently. |
| Joint record of two contacts | [Orbit.slot_marginals](../checks/SpineOrbit.lean#L32931) | Registering the early flag by pinching leaves both single-slot density matrices unchanged. | The early slot is already locally diagonal. |
| Joint record of two contacts | [Orbit.slot_witness](../checks/SpineOrbit.lean#L32947) | Quarter and half turns give squared interference amplitude 1/4 and positive relative entropy of registration with identical marginals. | Positive coupling, two fresh blank pairs and one fixed label. |
| Pair entropy | [Orbit.pair_entry](../checks/SpineOrbit.lean#L32619) | The outgoing pair matrix after the source and label are traced out depends only on input label populations. | One active source level and a fresh blank pair. |
| Pair entropy | [Orbit.pair_diagonal](../checks/SpineOrbit.lean#L32695) | The pair state is diagonal. Its outcomes are blank or two matching tokens with a common label. | A definite initial source index. The partial contact may stop at any phase. |
| Pair entropy | [Orbit.emitted_entropy](../checks/SpineOrbit.lean#L32724) | Pair entropy is h(p) + p H(label), where p is the active write probability. | The two copies form one joint record. |
| Pair entropy | [Orbit.written_flag](../checks/SpineOrbit.lean#L32732) | Knowing only whether a write occurred gives entropy h(p). | The flag is a deterministic function of the emitted record. |
| Pair entropy | [Orbit.pair_reset](../checks/SpineOrbit.lean#L32738) | The ideal clearing threshold without side information is kT times the pair entropy. | Classical clearing criterion applied to the diagonal pair law. |
| Pair entropy | [Orbit.pair_flag_reset](../checks/SpineOrbit.lean#L32747) | Retaining the write flag leaves a clearing threshold kT p H(label). | The flag remains available after the pair is reset. |
| Outgoing quantum carriers | [Orbit.carrier_balance](../checks/SpineOrbit.lean#L32383) | The outgoing pair’s mean charge plus the remaining source mean equals the initial source mean. | Partial trace over the source and label gives the actual pair matrix. Each token takes half of the source level difference. |
| Outgoing quantum carriers | [Orbit.carrier_total](../checks/SpineOrbit.lean#L32419) | Cumulative outgoing mean equals the decrease in the source mean. | Any finite ladder, any sequence of partial contacts, fresh pairs. |
| Outgoing quantum carriers | [Orbit.first_sent](../checks/SpineOrbit.lean#L32489) | The outgoing first-transition count has expectation 1 − qₙ. | Start at index zero with at least one transition available. |
| Outgoing quantum carriers | [Orbit.two_sent](../checks/SpineOrbit.lean#L32515) | One available transition transfers the fraction 1 − qₙ of its gap in expectation. | Applies to energy and to scalar angular momentum. |
| Outgoing quantum carriers | [Orbit.paid_mixture](../checks/SpineOrbit.lean#L32524) | Cumulative transfer divided by a nonzero gap gives the exact weight of complete dephasing in the label channel. | Two-level source. The theorem uses a cross-multiplied identity. |
| Outgoing quantum carriers | [Orbit.paid_limit](../checks/SpineOrbit.lean#L32534) | The pair charge and label entropy gain converge jointly to the level drop and input relative entropy of coherence. | Nonidentity phase increment, arbitrary starting offset. |
| Outgoing quantum carriers | [Orbit.rotor_pair_limit](../checks/SpineOrbit.lean#L32548) | The limiting mean energy carried away is the first rotational energy gap while label entropy gain tends to D(ρ ∥ Δρ). | Single transition with two fixed rotor frequencies controlling the contacts. |
| Label thermodynamics | [Orbit.fresh_iso](../checks/SpineOrbit.lean#L32181) | The contact with blank inputs is an isometry. | The underlying oscillator evolution is unitary. |
| Label thermodynamics | [Orbit.channel_population](../checks/SpineOrbit.lean#L32214) | The reduced label populations are invariant at each contact. | Arbitrary source and label input matrix, blank pair. |
| Label thermodynamics | [Orbit.spin_mixture](../checks/SpineOrbit.lean#L32241) | After n contacts the full label channel mixes the identity and complete label pinching with weights q and 1 − q. | A definite active initial source level. q is the product of no-write probabilities. |
| Label thermodynamics | [Orbit.label_target](../checks/SpineOrbit.lean#L32288) | Pinching the output gives the same target at every stage. | Pinching uses the individual label basis. |
| Label thermodynamics | [Orbit.label_residual](../checks/SpineOrbit.lean#L32296) | Entropy gained plus residual relative entropy to the pinched state equals initial relative entropy to that state. | Reduced label entropy in nats. |
| Label thermodynamics | [Orbit.label_gibbs](../checks/SpineOrbit.lean#L32318) | Label energy stays fixed and the entropy gain equals the drop in relative entropy to any corresponding Gibbs state. | The energy operator is diagonal in the label basis. |
| Label thermodynamics | [Orbit.rotor_entropy](../checks/SpineOrbit.lean#L32338) | Two fixed positive consecutive spin gaps give limiting entropy gain equal to relative entropy of coherence, positive exactly for input coherence. | An active starting level, fresh pairs, return-triggered phase coupling and discarded outputs. |
| Two rotating phases | [Orbit.return_clock](../checks/SpineOrbit.lean#L32097) | Each sampled event is the first subsequent return of the positive reference phase. | The reference gap stays fixed. |
| Two rotating phases | [Orbit.return_readout](../checks/SpineOrbit.lean#L32115) | The second rotor at these events follows powers of one ordinary circle rotation. | Fixed second gap. No phase doubling. |
| Two rotating phases | [Orbit.orbit_discrepancy](../checks/SpineOrbit.lean#L32025) | The sum of n active write probabilities differs from n/2 by at most 1/‖z − 1‖. | Nonidentity phase increment z and arbitrary initial offset. |
| Two rotating phases | [Orbit.orbit_average](../checks/SpineOrbit.lean#L32120) | The active write probability averages one half for every nonidentity increment. | Averages over contacts. A finite source can become exhausted. |
| Two rotating phases | [Orbit.orbit_envelope](../checks/SpineOrbit.lean#L32043) | The residual multiplier is bounded above by exp(1/‖z − 1‖ − n/2). | The bound weakens near an identity increment. |
| Two rotating phases | [Orbit.orbit_lock](../checks/SpineOrbit.lean#L32070) | With identity increment the residual multiplier is ((1 + Re a)/2)ⁿ. | Initial phase offset a may still drive writes. |
| Two rotating phases | [Orbit.return_dephase](../checks/SpineOrbit.lean#L32139) | A visible cross term decays exactly when the increment or the initial offset differs from one. | Zero initial terminal contribution and a fresh pair at each contact. |
| Two rotating phases | [Orbit.rotor_returns](../checks/SpineOrbit.lean#L32147) | Two consecutive positive fixed-angular-step gaps on the rotating energy curve yield local dephasing at reference returns for every initial offset. | The two gaps are fixed controller frequencies and the contact reads their relative phase. |
| Reversible phase drive | [Orbit.history_gate](../checks/SpineOrbit.lean#L31863) | The observed phase of the reversible history sets the unitary at each contact. | A signed phase representative divided by the nonzero coupling serves as an action parameter. |
| Reversible phase drive | [Orbit.history_product](../checks/SpineOrbit.lean#L31890) | The no-write product times 4ⁿ times the initial write probability equals the next write probability. | The observed phase squares at every shift. |
| Reversible phase drive | [Orbit.history_bound](../checks/SpineOrbit.lean#L31908) | Residual active coherence has multiplier at most 4⁻ⁿ divided by the initial write probability. | Initially nonidentity visible phase. The bound depends on that phase. |
| Reversible phase drive | [Orbit.history_finite](../checks/SpineOrbit.lean#L31941) | The multiplier reaches zero by n contacts exactly when the initial phase raised to 2ⁿ is one. | Excludes the identity seed, which never writes. |
| Reversible phase drive | [Orbit.history_dephase](../checks/SpineOrbit.lean#L31972) | A visible cross term decays exactly when the initial observed phase differs from one. | Zero initial terminal contribution, fresh blank carriers and inaccessible output. |
| Reversible phase drive | [Orbit.rotor_history](../checks/SpineOrbit.lean#L31980) | The smaller of two consecutive fixed-angular-step gaps seeds decay at one reference return. Equal gaps give no decay. | Positive draws on the fixed-entropy Kerr–Newman curve. The pair of gaps initializes the phase history. |
| Partial contacts | [Orbit.chance_actual](../checks/SpineOrbit.lean#L31749) | Each active source level writes a matched pair with probability (1 − cos(td))/2. | Fresh blank input and the continuous contact Hamiltonian. |
| Partial contacts | [Orbit.fresh_cross](../checks/SpineOrbit.lean#L31669) | Only the blank output contributes to a cross term between distinct labels after tracing the outgoing pair. | Emitted pairs individually identify the label. |
| Partial contacts | [Orbit.active_cross](../checks/SpineOrbit.lean#L31701) | One partial contact multiplies an active level’s cross term by the no-write probability. | The oscillator may stop at any phase. |
| Partial contacts | [Orbit.terminal_cross](../checks/SpineOrbit.lean#L31711) | Coherence initially on the exhausted level survives every blank contact. | There is no lower source level. |
| Partial contacts | [Orbit.series_cross](../checks/SpineOrbit.lean#L31724) | The active contribution to label coherence acquires the product of no-write probabilities. The terminal contribution stays fixed. | The source index and all outgoing pairs are traced out. |
| Partial contacts | [Orbit.noWrite_iff](../checks/SpineOrbit.lean#L31760) | The product vanishes in the limit exactly for a certain write or divergent cumulative write probability. | Deterministic sequence of arbitrary real contact parameters. |
| Partial contacts | [Orbit.series_dephase_iff](../checks/SpineOrbit.lean#L31821) | Exact criterion for loss of an initially visible label cross term. | Zero initial terminal contribution and fresh blank pairs. |
| Continuous spin contact | [Orbit.mode_select](../checks/SpineOrbit.lean#L31552) | Joint energy and angular balance select the next source level and the matching token index. | Fixed label, two identical occupied tokens, positive gap and a funded nonnegative spin path. |
| Continuous spin contact | [Orbit.mode_projection](../checks/SpineOrbit.lean#L31435) | The odd part of the contact permutation is an orthogonal projection. | Finite label set and the specified reversible contact. |
| Continuous spin contact | [Orbit.mode_evolution](../checks/SpineOrbit.lean#L31484) | The continuous family satisfies the Schrödinger equation entry by entry with a fixed Hermitian generator. | Action parameter in inverse energy units and a chosen interaction strength. |
| Continuous spin contact | [Orbit.mode_unitary](../checks/SpineOrbit.lean#L31453) | The contact is unitary for every phase. | The odd component takes the phase and the even component stays fixed. |
| Continuous spin contact | [Orbit.mode_conserves](../checks/SpineOrbit.lean#L31461) | Both assigned charges commute with every partial turn. | Set the level function to source energy or scalar angular momentum. |
| Continuous spin contact | [Orbit.mode_probability](../checks/SpineOrbit.lean#L31539) | A matched pair is written with probability (1 − cos(td))/2. | Initially blank tokens and a definite source level. |
| Continuous spin contact | [Orbit.mode_half](../checks/SpineOrbit.lean#L31500) | At the half turn the entire contact matrix equals the discrete permutation. | Positive interaction strength d. |
| Continuous spin contact | [Orbit.mode_rotor](../checks/SpineOrbit.lean#L31578) | The same relative rotor phase works at every funded step and its first half turn gives complete transfer. | The phase drives the odd mode with unit relative coupling. |
| Spin transfer | [Orbit.draw_twice](../checks/SpineOrbit.lean#L31282) | A local contact exchanges a blank pair and a matched tagged pair reversibly. | Mismatched inputs stay fixed. |
| Spin transfer | [Orbit.draw_unitary](../checks/SpineOrbit.lean#L31306) | The local contact gives a unitary permutation matrix. | Finite label set. |
| Spin transfer | [Orbit.draw_commutes](../checks/SpineOrbit.lean#L31310) | The same unitary conserves the sum of source and two token values for energy and for angular momentum. | Each token takes half of the source level difference for the selected observable. |
| Spin transfer | [Orbit.spin_transport](../checks/SpineOrbit.lean#L31335) | After N contacts the pair from step i occupies line position N − i. | Fresh blank pairs on the incoming line. Both outputs travel as a pair. |
| Spin transfer | [Orbit.spin_receipt](../checks/SpineOrbit.lean#L31397) | The transported pair carries twice the fixed energy gap and the actual angular withdrawal. | A funded spin schedule supplies the levels. |
| Spin transfer | [Orbit.spin_pinches](../checks/SpineOrbit.lean#L31340) | Different labels give zero interference for all later incoming-only observables. | At least one emission and no access to the outgoing line. |
| Spin transfer | [Orbit.spin_alphabet](../checks/SpineOrbit.lean#L31373) | A single carrier needs at least N times the label count in distinguishable states. | Positive gap. A carrier alone reveals its label and half the angular withdrawal. |
| Spin transfer | [Orbit.spin_word_entropy](../checks/SpineOrbit.lean#L31389) | The entropy of the emitted word equals the original label entropy. | Fixed positive length and fixed initial source index. |
| Rotational supply | [Orbit.rail_supply_iff](../checks/SpineOrbit.lean#L31125) | The available rotational energy determines exactly which lengths have a unique spin schedule. | Fixed positive entropy, fixed charge, nonnegative spin, nonnegative copy gap and exact energy balance. |
| Rotational supply | [Orbit.funded_spin_falls](../checks/SpineOrbit.lean#L31160) | The spin decreases strictly at positive gap. | The source pays both wings. |
| Rotational supply | [Orbit.funded_spin_accelerates](../checks/SpineOrbit.lean#L31173) | Successive angular momentum withdrawals strictly increase. | Equal positive energy per copy and consecutive indices. |
| Rotational supply | [Orbit.funded_gate](../checks/SpineOrbit.lean#L31195) | The cyclic matched gate commutes with the combined energy of spin levels and record loads. | Finite level indices. The return transition restores the source. |
| Rotational supply | [Orbit.funded_visibility](../checks/SpineOrbit.lean#L31207) | A shared spin path can hide interference between two distinct labels from a radius r window exactly when the source can pay for r + 1 pairs. | Equal symbol energies, blank preparation and link access as in the two-sided construction. |
| Reversible copying | [Orbit.ray_reflection](../checks/SpineOrbit.lean#L30846) | Reflection commutes with the reversible update. | Two lanes on each link and a central label gate. |
| Reversible copying | [Orbit.ray_threshold](../checks/SpineOrbit.lean#L30977) | Interference between different labels is possible exactly when every reached link is accessible, in either direction of iteration. | The port is accessible. All links start blank. |
| Reversible copying | [Orbit.rail_dephase](../checks/SpineOrbit.lean#L31003) | Every bounded observable supported inside a fixed window loses cross terms between distinct labels once the front passes. | Within-label terms can survive. |
| Reversible copying | [Orbit.ray_redundancy](../checks/SpineOrbit.lean#L31084) | Total correlation on one wing equals (n − 1) H(label). | Positive length and a classical distribution over inputs. |
| Reversible copying | [Orbit.copies_price](../checks/SpineOrbit.lean#L31031) | Joint clearing has threshold kT H(label) for any positive length. | Ideal classical heat criterion without side information. |
| Reversible copying | [Orbit.copy_side_price](../checks/SpineOrbit.lean#L31042) | One opposite copy predicts the entire wing. | Zero conditional threshold leaves the other copy intact. |
| Reversible copying | [Orbit.ray_energy](../checks/SpineOrbit.lean#L31057) | The two wings together store 2n times the excess energy per symbol. | Additive energies relative to blank. |
| Reversible copying | [Orbit.finite_copy_limit](../checks/SpineOrbit.lean#L31072) | A finite storage budget bounds the number of iterations at positive gap. | The gate has no explicit power supply. |
| Infinite quantum line | [Orbit.line_basis](../checks/SpineOrbit.lean#L30511) | A unitary on square-summable amplitudes transports configuration kets by the two-sided collision rule. | The local collision is a permutation on basis labels. |
| Infinite quantum line | [Orbit.local_cross_zero](../checks/SpineOrbit.lean#L30550) | Different emitted words suppress all later interference terms for incoming observables. | Outgoing symbols never return. |
| Infinite quantum line | [Orbit.packet_pinching](../checks/SpineOrbit.lean#L30588) | An incoming measurement on a finite superposition sees only terms within each emitted-word class. | An exact expectation identity, with no averaging over phases. |
| Infinite quantum line | [Orbit.pair_states](../checks/SpineOrbit.lean#L30628) | A pair of opposite-phase superpositions is orthogonal and normalized. | Two distinct port labels. |
| Infinite quantum line | [Orbit.port_distinguishes](../checks/SpineOrbit.lean#L30660) | A symmetric port exchange gives opposite eigenvalues before scattering. | The example uses a swap between the port and the incoming symbol. |
| Infinite quantum line | [Orbit.pair_hidden](../checks/SpineOrbit.lean#L30668) | Every later incoming observable has the same expectation in the two evolved states. | The observer has access to the port and the entire incoming half-line. |
| Infinite quantum line | [Orbit.hidden_superpositions](../checks/SpineOrbit.lean#L30753) | An entire space of dimension q^t is locally indistinguishable after t collisions, for every later step. | The family is chosen for a fixed t and common local endpoint. |
| Infinite quantum line | [Orbit.line_global_overlap](../checks/SpineOrbit.lean#L30782) | Global inner products are conserved for arbitrary square-summable amplitudes. | No information is erased from the whole. |
| Infinite quantum line | [Orbit.line_readback](../checks/SpineOrbit.lean#L30790) | Applying the inverse evolution to the complete line restores every initial expectation. | Requires access to the outgoing side. |
| Outgoing memory | [Orbit.sent_protected](../checks/SpineOrbit.lean#L30167) | While the record travels, every local reduced output is insensitive to cross-group input coherence. | All nonreturning slots must advance unchanged. Other interactions may vary. |
| Outgoing memory | [Orbit.sent_distribution](../checks/SpineOrbit.lean#L30173) | The moving slot retains the grouped Born probabilities. | Unitary dynamics and fewer contacts than slots. |
| Outgoing memory | [Orbit.exchange_port_unit](../checks/SpineOrbit.lean#L30199) | A reversible exchange at the returning port defines a unitary step. | The receiving system is one symbol register. |
| Outgoing memory | [Orbit.port_recovery](../checks/SpineOrbit.lean#L30290) | A blank line delivers an arbitrary encoded quantum state to the receiver in exactly the line length. | Sharp for the transport rule. The receiver can use the returning record. |
| Outgoing memory | [Orbit.scatter_inverse](../checks/SpineOrbit.lean#L30311) | The two-sided line has a reversible local collision and transport rule. | Classical labels and a fixed bijective collision. |
| Outgoing memory | [Orbit.incoming_step](../checks/SpineOrbit.lean#L30338) | Ignoring the outgoing side gives a closed local update. | Access to the incoming side and the port state only. |
| Outgoing memory | [Orbit.emitted_location](../checks/SpineOrbit.lean#L30393) | The complete emitted sequence is still present on the outgoing side. | One symbol travels per contact. |
| Outgoing memory | [Orbit.open_history_count](../checks/SpineOrbit.lean#L30406) | The local state after t contacts has exactly q^t possible initial states for q symbols. | Counts all possible inputs, independently of their probabilities. |
| Outgoing memory | [Orbit.open_loss](../checks/SpineOrbit.lean#L30420) | The local update is many-to-one for a nontrivial alphabet. | The full two-sided evolution remains invertible. |
| Outgoing memory | [Orbit.emitted_price](../checks/SpineOrbit.lean#L30428) | The conditional reset threshold equals kT times the entropy lost by the retained description. | A finite ensemble with distinct incoming states and sufficient later side information. |
| Retained labels | [Orbit.projection_local](../checks/SpineOrbit.lean#L29788) | The Fourier projectors act on the ring and as identity on the probe. | The readout uses the prepared subspace of the ring. |
| Retained labels | [Orbit.kept_read](../checks/SpineOrbit.lean#L29831) | A coarse Fourier readout on the ring implements the grouped label projection. | Any finite grouping of the labels. |
| Retained labels | [Orbit.archive_norm](../checks/SpineOrbit.lean#L30002) | The normalized write preserves inner products on prepared inputs. | No extension to an apparatus Hamiltonian is supplied. |
| Retained labels | [Orbit.archive_probability](../checks/SpineOrbit.lean#L29978) | The memory diagonal gives the grouped Born probabilities. | This is a distribution over record values. |
| Retained labels | [Orbit.held_probe_entry](../checks/SpineOrbit.lean#L29953) | Coherence survives only within both the retained group and the current ring phase class. | The memory is excluded from further dynamics after writing. |
| Retained labels | [Orbit.held_return](../checks/SpineOrbit.lean#L29948) | At the return of the ring the probe is pinched by the retained grouping alone. | The memory remains separate. |
| Retained labels | [Orbit.archived_recovery](../checks/SpineOrbit.lean#L30041) | The entire input can still be recovered jointly. | Requires access to the coherent memory, ring and probe. |
| Retained labels | [Orbit.archive_price](../checks/SpineOrbit.lean#L30024) | Clearing the classical grouped label costs kT times its entropy without side information. | A classical reset budget, excluding the write. |
| Retained labels | [Orbit.archive_full_price](../checks/SpineOrbit.lean#L30034) | Grouping preserves the full label entropy exactly when it separates supported outcomes. | Zero-probability labels are irrelevant. |
| Persistent probe | [Orbit.phase_power](../checks/SpineOrbit.lean#L29475) | The phase of a persistent probe depends on the final load minus the initial load. | The interaction uses each load increment. |
| Persistent probe | [Orbit.probe_conservation](../checks/SpineOrbit.lean#L29587) | The joint step is unitary and conserves energy and angular momentum. | Diagonal probe energy, unchanged probe basis labels and matched rotor spectra. |
| Persistent probe | [Orbit.persistent_embed](../checks/SpineOrbit.lean#L29605) | At circuit boundaries the persistent probe receives the phase gate for that circuit count. | Starts from a definite matched ring state. |
| Persistent probe | [Orbit.raw_survives_three](../checks/SpineOrbit.lean#L29719) | With direct load coupling a three-level example has a nonzero mean coherence multiplier. | Samples at counts zero, one and two, load read before each step. |
| Persistent probe | [Orbit.seed_density](../checks/SpineOrbit.lean#L29697) | The coherent preparation has a positive semidefinite matrix of trace one. | Equal amplitudes across all values in one ring slot. |
| Persistent probe | [Orbit.seed_input](../checks/SpineOrbit.lean#L29709) | The probe starts with its prescribed state. | The prepared control is independent of the input. |
| Persistent probe | [Orbit.persistent_reduction](../checks/SpineOrbit.lean#L29647) | After k circuits, tracing out the ring pinches by k times the label modulo N. | Fixed joint unitary and a prepared coherent control. |
| Persistent probe | [Orbit.probe_first_lap](../checks/SpineOrbit.lean#L29675) | One circuit gives exact label dephasing without averaging over observation times. | No individual outcome selected. |
| Persistent probe | [Orbit.probe_revival](../checks/SpineOrbit.lean#L29679) | After N circuits the entire prepared joint state returns. | A finite reversible cycle cannot by itself secure permanent registration. |
| Stationary load | [Orbit.load_translation](../checks/SpineOrbit.lean#L29181) | A full circuit translates the physical load by the ring sum. | The pair starts matched. |
| Stationary load | [Orbit.stationary_load_iff](../checks/SpineOrbit.lean#L29295) | Stationarity under the wheel is invariance under translation by that sum. | The ring controls are fixed. |
| Stationary load | [Orbit.fixed_channel_iff](../checks/SpineOrbit.lean#L29264) | A probe with all cyclic labels detects stationarity exactly by invariance of its output under the effective pinching. | Equality is tested on all matrices. |
| Stationary load | [Orbit.steady_measurement](../checks/SpineOrbit.lean#L29282) | Every stationary load law yields the intended measurement when the shifted labels separate. | Stationary laws can assign different masses to separate orbits. |
| Stationary load | [Orbit.load_residual](../checks/SpineOrbit.lean#L29237) | Residual coherence times the phase gap is bounded by the L1 change in the load law. | Small gaps make this estimate weak. |
| Stationary load | [Orbit.orbit_window](../checks/SpineOrbit.lean#L29322) | The magnitude of a consecutive phase sum times its phase gap is at most two. | Arbitrary matched starting load. |
| Stationary load | [Orbit.orbit_channel_limit](../checks/SpineOrbit.lean#L29344) | Consecutive circuit means converge entrywise to the intended pinching. | Requires separation of the labels and averaging the readouts. |
| Stationary load | [Orbit.observer_measurement](../checks/SpineOrbit.lean#L29422) | Every normalized linear readout invariant under a one-circuit shift of periodic signals gives exact pinching. | The readout symmetry and diagonal coupling are inputs. |
| Reversible ring | [Orbit.wheel_rotor](../checks/SpineOrbit.lean#L29007) | The fixed shift and contact update is unitary and preserves the two assigned conserved quantities. | Identical control spectra and matched Kerr–Newman source and load. |
| Reversible ring | [Orbit.wheel_phase](../checks/SpineOrbit.lean#L28990) | Cyclic rotation of the initial controls leaves the pair output unchanged after whole circuits. | The instant of observation is a circuit boundary. |
| Reversible ring | [Orbit.wheel_returns](../checks/SpineOrbit.lean#L29020) | The complete matched state returns after N circuits. | N is the cyclic alphabet size. |
| Reversible ring | [Orbit.lap_information](../checks/SpineOrbit.lean#L29093) | Two groups after k complete circuits share H(k R) nats. | Each ring starts with the same record R, independent masks and a blank matched pair. |
| Reversible ring | [Orbit.full_lap_iff](../checks/SpineOrbit.lean#L29100) | All record information survives precisely when scaling by k distinguishes supported record values. | The observer reads the load and masks. |
| Reversible ring | [Orbit.lap_loss_return](../checks/SpineOrbit.lean#L29105) | Group information vanishes after N circuits and returns after one more. | The rings retain their original control data. |
| Reversible ring | [Orbit.lap_gate_unit](../checks/SpineOrbit.lean#L29129) | The specified phase readout is unitary at each circuit count. | Separate coupling to a quantum probe. |
| Reversible ring | [Orbit.lap_dephase](../checks/SpineOrbit.lean#L29137) | A full uniform average pinches by the label times the control sum modulo N. | Uniform sampling over circuit counts is assumed. |
| Reversible ring | [Orbit.lap_measurement_iff](../checks/SpineOrbit.lean#L29155) | Exact intended pinching requires and suffices that multiplication by the sum separates the used labels. | Equality of channels on all matrices. |
| Local control | [Orbit.bare_add_iff](../checks/SpineOrbit.lean#L28773) | Unchanged control and target addition conserve additive energy for every input exactly for a flat target spectrum. | No compensating system in this test. |
| Local control | [Orbit.local_record](../checks/SpineOrbit.lean#L28794) | One record contact and one per mask implement the collective addition. | A contact reads one label and a composite source and load. |
| Local control | [Orbit.local_rotor_gate](../checks/SpineOrbit.lean#L28807) | Each contact is unitary and commutes with the total energy and angular momentum operators. | Matched finite Kerr–Newman levels with complementary receiver levels. |
| Local control | [Orbit.local_rotor_draw](../checks/SpineOrbit.lean#L28820) | The final target label fixes the source debit in energy and angular momentum. | The run begins at label zero. Steps can wrap and reverse the transfer. |
| Local control | [Orbit.local_information](../checks/SpineOrbit.lean#L28909) | Two groups retain exactly the record entropy in shared information after the local passes. | Independent uniform masks and blank matched pairs. |
| Local control | [Orbit.control_depth](../checks/SpineOrbit.lean#L28878) | Computing the full target value needs at least ceiling log base two of n+2 layers. | Two scalar inputs per operation, arbitrary target input. |
| Local control | [Orbit.blank_depth](../checks/SpineOrbit.lean#L28886) | For an initially blank target the lower bound is ceiling log base two of n+1. | Applies to the specified target function. |
| Local control | [Orbit.matched_distribution](../checks/SpineOrbit.lean#L28919) | The source and load finish with identical uniform labels for any record law. | At least one independent uniform mask. |
| Local control | [Orbit.matched_clear](../checks/SpineOrbit.lean#L28935) | Jointly resetting those labels without side information has threshold kT log q. | An entropy budget without a physical recharge protocol. |
| Target preparation | [Orbit.split_coupling](../checks/SpineOrbit.lean#L28640) | Reusing the record addition with nonblank targets shifts both by the same label. | Additive control on a finite abelian group. |
| Target preparation | [Orbit.group_information](../checks/SpineOrbit.lean#L28645) | Adding independent masks preserves mutual information between the two shifted target labels. | Each group retains all its own modes. |
| Target preparation | [Orbit.noisy_information](../checks/SpineOrbit.lean#L28657) | Output mutual information is log alphabet size minus the entropy of the initial target difference. | A common uniform record independent of the target pair. |
| Target preparation | [Orbit.flat_target_blind](../checks/SpineOrbit.lean#L28711) | One independent uniform target destroys the entire shared signal. | The other target can have any distribution. |
| Target preparation | [Orbit.matched_noise](../checks/SpineOrbit.lean#L28743) | Identical random offsets preserve maximal group information. | The offsets can already be correlated. |
| Target preparation | [Orbit.target_budget](../checks/SpineOrbit.lean#L28687) | Initial target correlations enter the preparation heat bound explicitly. | Preparation starts at the independent uniform distribution. |
| Target preparation | [Orbit.independent_target_budget](../checks/SpineOrbit.lean#L28699) | Preparing independent targets costs at least twice kT times the output mutual information. | Heat in the second-law model, with no side information. |
| Target preparation | [Orbit.sharp_target_budget](../checks/SpineOrbit.lean#L28719) | Two blank targets attain the bound and yield maximal information. | Existence in the entropy inequality model only. |
| Record control | [Orbit.collective_decode](../checks/SpineOrbit.lean#L28292) | A record controls a reversible addition. Subtracting the mask sum recovers it. | One target starts at zero. |
| Record control | [Orbit.partial_flat](../checks/SpineOrbit.lean#L28443) | Every view missing a coordinate has the same law as under uniform independent modes. | The masks are uniform and independent. |
| Record control | [Orbit.record_partition](../checks/SpineOrbit.lean#L28447) | Record-to-group information plus target-to-mask information equals log alphabet size. | At least one mask. |
| Record control | [Orbit.paired_information](../checks/SpineOrbit.lean#L28495) | Two groups driven by a common record share exactly the entropy of the record. | Independent preparations conditional on the record. |
| Record control | [Orbit.paired_partial](../checks/SpineOrbit.lean#L28516) | Omitting one coordinate of the first group breaks all statistical dependence on the second. | The observer has no separate access to the controller. |
| Record control | [Orbit.partial_price](../checks/SpineOrbit.lean#L28358) | Clearing with only a partial view requires kT times the record entropy. | The side information is retained. |
| Record control | [Orbit.collective_clear](../checks/SpineOrbit.lean#L28306) | The complete group allows zero-heat conditional clearing. | This leaves the record recoverable in the group. |
| Record control | [Orbit.quantum_record_control](../checks/SpineOrbit.lean#L28454) | A losslessly coded quantum history can control correlations at least as large as the quantum entropy gain. | Uses classical measurement outcomes and a prepared reversible coupling. |
| Events and capacity | [Orbit.trigger_unique](../checks/SpineOrbit.lean#L28162) | The first positive return rule fixes a unique interval at every rung. | Assumes access to the relative phase and a positive gap throughout. |
| Events and capacity | [Orbit.trigger_readout](../checks/SpineOrbit.lean#L28193) | Accumulated event phases recover all sequential measurement operators. | Supplies the ladder advances, phase control and number of samples. |
| Events and capacity | [Orbit.shadow_capacity](../checks/SpineOrbit.lean#L28259) | Resolving all hidden starts requires at least as many joint record values as starts. | Retention of all distinctions is required only on the indicated family. |
| Events and capacity | [Orbit.serial_capacity](../checks/SpineOrbit.lean#L28269) | With d channels and t registrations capacity is q^(d t). | Finite alphabets and arbitrary coding, without a metric. |
| Events and capacity | [Orbit.chart_minimum](../checks/SpineOrbit.lean#L28230) | Minimum directions and probe rows both equal max(3, ceiling log base q of K). | Combines the expanding contact chart and an independent one-registration coding requirement. |
| Events and capacity | [Orbit.three_rows_iff](../checks/SpineOrbit.lean#L28243) | Three rows are optimal exactly for K ≤ q³. | Uses the origin field test and unbounded comoving information. |
| Rotor phase | [Orbit.beat_draw](../checks/SpineOrbit.lean#L28016) | Relative phase of the rotor levels depends only on the finite energy draw. | Assumes exponential phase evolution in an inverse-energy parameter. |
| Rotor phase | [Orbit.beat_sample](../checks/SpineOrbit.lean#L28023) | The positive gap sets a sampling step that generates every root on the grid. | The grid size and initial phase are supplied. |
| Rotor phase | [Orbit.matched_beat_readout](../checks/SpineOrbit.lean#L28101) | An allowed excitation exchange fixes the gap used for coherent recovery of every history operator. | Requires control of the phase drive across preparations. |
| Rotor phase | [Orbit.beat_cancel](../checks/SpineOrbit.lean#L28053) | The first harmonic sums to zero over a calibrated grid. | At least two samples. |
| Rotor phase | [Orbit.beat_leak](../checks/SpineOrbit.lean#L28075) | After a draw the first harmonic has nonzero sum on the old grid. | Both gaps are positive at fixed horizon entropy and charge. |
| Rotor phase | [Orbit.grid_slows](../checks/SpineOrbit.lean#L28090) | Calibration at the lower angular momentum requires larger spacing. | This compares inverse-energy parameters. |
| Coherent histories | [Orbit.product_run](../checks/SpineOrbit.lean#L27865) | The phase product acts on the initial density along the reversible shift. | The gates and label schedule are given. |
| Coherent histories | [Orbit.product_words](../checks/SpineOrbit.lean#L27883) | Each outcome history contributes one harmonic with its sequential operator as amplitude. | The labels use a fixed radix. |
| Coherent histories | [Orbit.tone_orthogonal](../checks/SpineOrbit.lean#L27911) | Distinct words separate on the finite root grid. | The grid size grows exponentially with depth for multiple labels. |
| Coherent histories | [Orbit.coefficient_seq](../checks/SpineOrbit.lean#L27935) | The discrete Fourier coefficient is exactly the sequential measurement operator. | Requires a common phase reference across the controlled preparations. |
| Coherent histories | [Orbit.readout_from_past](../checks/SpineOrbit.lean#L27993) | The stored phase index still extracts the branch after all visible phases agree. | Access to the hidden index and coherent propagators is assumed. |
| Coherent histories | [Orbit.readout_isometry](../checks/SpineOrbit.lean#L27967) | Stacking these amplitudes preserves inner products. | This is a finite-dimensional isometry. |
| Coherent histories | [Orbit.readout_recover](../checks/SpineOrbit.lean#L27981) | The joint output determines the input by adjoint compression. | The full coherent register is retained. |
| Coherent histories | [Orbit.readout_marginal](../checks/SpineOrbit.lean#L27987) | Tracing each diagonal word block gives the sequential Born probability. | No particular outcome is selected. |
| Depth-uniform preparation | [Orbit.translate_law](../checks/SpineOrbit.lean#L27571) | The integrated absolute change in the starting density tends to zero under small translations. | Any normalized real phase density. |
| Depth-uniform preparation | [Orbit.state_entry_cap](../checks/SpineOrbit.lean#L27594) | Every density matrix entry has magnitude at most one. | Finite state space. |
| Depth-uniform preparation | [Orbit.shifted_mean_bound](../checks/SpineOrbit.lean#L27612) | The change of a bounded phase observable under translation is bounded by the integrated absolute density change. | Continuous complex observable of magnitude at most one. |
| Depth-uniform preparation | [Orbit.shift_average](../checks/SpineOrbit.lean#L27638) | Exact averages on all translated cells yield an error bound for a general density. | Control of density translations across the cell width. |
| Depth-uniform preparation | [Orbit.run_continuous](../checks/SpineOrbit.lean#L27681) | Each entry of a shared quantum history is continuous in the phase parameter. | Finite history and fixed gates. |
| Depth-uniform preparation | [Orbit.shifted_cell](../checks/SpineOrbit.lean#L27693) | Averaging a translated run across one phase cell gives the measured state. | Cell width b⁻ˢ after s preparatory shifts. |
| Depth-uniform preparation | [Orbit.depth_control](../checks/SpineOrbit.lean#L27708) | An upper bound on the integrated density change for translations up to b⁻ˢ bounds each matrix entry error. | The same bound works at every finite depth. |
| Depth-uniform preparation | [Orbit.uniform_depth](../checks/SpineOrbit.lean#L27724) | One preparation count controls every matrix entry for all histories and depths. | Fixed initial density and finite spaces with at least two labels. |
| Depth-uniform preparation | [Orbit.density_subsequence](../checks/SpineOrbit.lean#L27739) | Every sequence of finite density matrices has an entrywise converging subsequence with a density matrix limit. | Fixed finite dimension. |
| Depth-uniform preparation | [Orbit.uniform_depth_entropy](../checks/SpineOrbit.lean#L27777) | One preparation count controls the entropy error across all histories and depths. | Fixed finite state and label spaces. |
| Depth-uniform preparation | [Orbit.moving_depth_entropy](../checks/SpineOrbit.lean#L27802) | The entropy error tends to zero even with varying gates and arbitrarily increasing finite depth. | Same phase law and fixed finite spaces. |
| Depth-uniform preparation | [Orbit.moving_registration](../checks/SpineOrbit.lean#L27812) | The ensemble entropy difference tracks the change of sequence entropy less unpaid information across moving endpoints. | Convergence of the error. The endpoints and history can depend on preparation count. |
| Phase preparation | [Orbit.advanced_gate](../checks/SpineOrbit.lean#L27356) | Shifting s times before the first gate multiplies every later phase frequency by bˢ. | Fixed power update and nonempty label alphabet. |
| Phase preparation | [Orbit.advanced_run](../checks/SpineOrbit.lean#L27373) | The prepared shift history agrees realization by realization with the scaled shared run. | The same initial phase is reused throughout. |
| Phase preparation | [Orbit.prepared_entry](../checks/SpineOrbit.lean#L27389) | The prepared state is the average over the actual shifted phase histories. | A normalized initial density on the real line. |
| Phase preparation | [Orbit.prepared_limit](../checks/SpineOrbit.lean#L27395) | For every fixed finite history, preparation from any normalized density converges entrywise to the nonselective measurement state. | At least two labels. The number of preparatory shifts tends to infinity. |
| Phase preparation | [Orbit.prepared_entropy](../checks/SpineOrbit.lean#L27404) | The entropy of the prepared mean state tends to the measured entropy. | Fixed history depth. |
| Phase preparation | [Orbit.cell_cancel](../checks/SpineOrbit.lean#L27417) | An interval of width 1/a with uniform density cancels every nonzero harmonic divisible by a. | Positive integer a and arbitrary translation. |
| Phase preparation | [Orbit.clean_multiple](../checks/SpineOrbit.lean#L27435) | Once all nonzero multiples of a frequency vanish, further integer multiples preserve that property. | Positive multiplier. |
| Phase preparation | [Orbit.clean_resonance](../checks/SpineOrbit.lean#L27445) | The weighted ensemble equals the zero-total-gap recursion when the sampled harmonics vanish. | Integer levels and one shared parameter. |
| Phase preparation | [Orbit.clean_history](../checks/SpineOrbit.lean#L27466) | Vanishing sampled harmonics suffice for exact measurement statistics. | Base-b integer label levels. |
| Phase preparation | [Orbit.cell_exact](../checks/SpineOrbit.lean#L27477) | Uniform preparation on an arbitrary interval of width b⁻ˢ gives exact measurement after s or more preparatory shifts. | All finite history depths with the same preparation. |
| Phase preparation | [Orbit.static_integrable](../checks/SpineOrbit.lean#L27487) | Unit integral implies integrability of the phase density. | StaticLaw normalization. |
| Phase preparation | [Orbit.prepared_mixture](../checks/SpineOrbit.lean#L27500) | Prepared density matrix entries are linear in the mixture weights. | Finite mixture. |
| Phase preparation | [Orbit.mixture_exact](../checks/SpineOrbit.lean#L27517) | Arbitrary mixtures of translated uniform intervals of width b⁻ˢ give the exact measured state at every depth after s or more preparatory shifts. | The components can overlap. Their weights are arbitrary probabilities. |
| Phase preparation | [Orbit.prepared_gain_limit](../checks/SpineOrbit.lean#L27533) | The difference of ensemble entropies converges to the horizon pencil entropy. | At least two available labels on the pencil. |
| Phase preparation | [Orbit.prepared_budget](../checks/SpineOrbit.lean#L27542) | For any positive tolerance the prepared gain eventually lies below the registered information plus that tolerance. | Existing information and horizon flux inequalities. |
| Phase preparation | [Orbit.prepared_field](../checks/SpineOrbit.lean#L27552) | The existing Einstein equation equivalence uses the limiting entropy–area relation for arbitrary initial phase densities. | No-gap, geometry and dimension assumptions, with at least two labels on each null pencil. |
| Reversible phase shift | [Orbit.shift_read](../checks/SpineOrbit.lean#L27176) | The visible phase follows z ↦ zᵇ under one invertible shift of a two-sided phase history. | Adjacent phases obey the power rule. |
| Reversible phase shift | [Orbit.phase_seed_read](../checks/SpineOrbit.lean#L27186) | A lifted real phase starts at the required circle character. | Positive alphabet size. |
| Reversible phase shift | [Orbit.visible_iterate](../checks/SpineOrbit.lean#L27192) | The visible phase after m updates is the initial phase raised to bᵐ. | Any realization of the projected rule. |
| Reversible phase shift | [Orbit.label_gate_unit](../checks/SpineOrbit.lean#L27206) | Raising a common phase to the integer code of each label defines a unitary. | All internal states with a label receive the same phase. |
| Reversible phase shift | [Orbit.driven_gate](../checks/SpineOrbit.lean#L27212) | The fixed label coupling and iterated shift reproduce the expanding harmonics exactly. | The assigned labels may vary by stage. |
| Reversible phase shift | [Orbit.driven_eq](../checks/SpineOrbit.lean#L27232) | The driven state agrees with the previous phase construction for every realization. | The intervening gates and label schedule are supplied. |
| Reversible phase shift | [Orbit.driven_exact](../checks/SpineOrbit.lean#L27241) | Averaging the driven state gives the sequential measurement state at every finite depth. | One initial uniform phase and nonempty label alphabet. |
| Reversible phase shift | [Orbit.collapsed_roots](../checks/SpineOrbit.lean#L27247) | All bᵐ roots reach the same visible phase in m steps. | The initial phase is a root of unity of order dividing bᵐ. |
| Reversible phase shift | [Orbit.hidden_branches](../checks/SpineOrbit.lean#L27256) | Any code completing the final visible phase on the reached set distinguishes the initial branches. | Injective update and all bᵐ branches initialized. |
| Reversible phase shift | [Orbit.hidden_size](../checks/SpineOrbit.lean#L27269) | A finite hidden alphabet completing the visible phase must have at least bᵐ elements at every depth m. | Surjective observation and globally injective joint encoding. |
| Reversible phase shift | [Orbit.phase_onto](../checks/SpineOrbit.lean#L27277) | Every visible phase has a two-sided lift. | Positive b. |
| Reversible phase shift | [Orbit.no_finite_past](../checks/SpineOrbit.lean#L27283) | No single finite hidden alphabet can complete the visible phase for all states. | Surjective visible phase, injective dynamics and b greater than one. |
| Reversible phase shift | [Orbit.hidden_reset](../checks/SpineOrbit.lean#L27291) | Given any finite reading of the final phase, clearing a branch-separating code requires kT m log b. | Uniform root ensemble and the RecordRecovery model. |
| Reversible phase shift | [Orbit.past_ready](../checks/SpineOrbit.lean#L27309) | The chosen lifts initialize every root. | One lift per root. |
| Reversible phase shift | [Orbit.past_read](../checks/SpineOrbit.lean#L27313) | The coordinate m places behind the current phase recovers the initial phase. | A reversible shift repeated m times. |
| Reversible phase shift | [Orbit.past_decode](../checks/SpineOrbit.lean#L27329) | The saved past coordinate decodes the initial root index. | Finite root sample. |
| Reversible phase shift | [Orbit.past_clear](../checks/SpineOrbit.lean#L27334) | Clearing the decoded index given a final phase reading has heat threshold kT m log b. | A separate finite record, with no other side information. |
| Exact shared phase | [Orbit.window_cancel](../checks/SpineOrbit.lean#L26953) | A uniform phase on (0,1] cancels every nonzero integer harmonic exactly. | One full normalized phase window. |
| Exact shared phase | [Orbit.integer_resonance](../checks/SpineOrbit.lean#L26978) | The ensemble mean with an integer frequency offset equals the recursive zero-total-gap sum at repetition count one. | Integer levels and one shared uniform phase. |
| Exact shared phase | [Orbit.radix_span](../checks/SpineOrbit.lean#L27004) | At stage l the maximum difference is bounded by bˡ(b − 1). | b labels numbered from zero. |
| Exact shared phase | [Orbit.radix_offset](../checks/SpineOrbit.lean#L27021) | Earlier stages can cancel an offset of magnitude at most bᵐ − 1. | The first m stages of the base-b encoding. |
| Exact shared phase | [Orbit.radix_gap](../checks/SpineOrbit.lean#L27034) | Different labels at stage m are separated by at least bᵐ. | Arbitrary internal degeneracy within labels. |
| Exact shared phase | [Orbit.radix_classes](../checks/SpineOrbit.lean#L27046) | Stage frequencies agree exactly for equal labels. | Finite alphabet. |
| Exact shared phase | [Orbit.radix_separated](../checks/SpineOrbit.lean#L27059) | No nonzero new gap can cancel the earlier stages. | One fixed expanding scale rule. |
| Exact shared phase | [Orbit.exact_radix](../checks/SpineOrbit.lean#L27067) | The mean state equals the sequential nonselective measurement state at every finite depth. | One uniform phase shared throughout a run, Fourier index multiplier one. |
| Exact shared phase | [Orbit.exact_radix_entropy](../checks/SpineOrbit.lean#L27078) | The mean-state entropy gain equals sequence entropy less the unpaid amount. | Each finite depth separately, without taking a limit. |
| Exact shared phase | [Orbit.radix_gain](../checks/SpineOrbit.lean#L27091) | The oscillator ensemble reproduces the horizon entropy change exactly. | The given horizon history and cut endpoints. |
| Exact shared phase | [Orbit.radix_field](../checks/SpineOrbit.lean#L27096) | The existing Einstein equation equivalence holds with the exact ensemble entropy–area relation. | Existing geometry, no-gap and dimension assumptions. |
| Exact shared phase | [Orbit.integer_span_bound](../checks/SpineOrbit.lean#L27106) | Distinguishing all length-m words by additive nonnegative integer codes requires total available span at least bᵐ − 1. | All words, one scalar sum and per-stage upper bounds. |
| Exact shared phase | [Orbit.radix_width](../checks/SpineOrbit.lean#L27115) | The sum of stage widths is exactly bᵐ − 1. | Nonempty alphabet. |
| Exact shared phase | [Orbit.radix_distinct](../checks/SpineOrbit.lean#L27127) | The integer sum uniquely determines all m labels. | Full base-b alphabet at each stage. |
| Geometric phase scales | [Orbit.ensemble_positive](../checks/SpineOrbit.lean#L26416) | A normalized nonnegative mixture of density matrices is positive semidefinite. | Entrywise integrability. |
| Geometric phase scales | [Orbit.finite_gap_roots](../checks/SpineOrbit.lean#L26718) | A fixed nonzero high coefficient leaves only finitely many roots after lower gaps are added. | Finite basis and fixed depth. |
| Geometric phase scales | [Orbit.finite_bad_ratios](../checks/SpineOrbit.lean#L26741) | Only finitely many geometric ratios fail the separation test for a fixed prefix. | The test uses all level pairs, even when gates exclude some paths. |
| Geometric phase scales | [Orbit.countable_bad_ratios](../checks/SpineOrbit.lean#L26773) | The union of exceptional ratios over all finite prefixes, including zero, is countable. | One fixed sequence of level maps. |
| Geometric phase scales | [Orbit.offset_clearance](../checks/SpineOrbit.lean#L26780) | A sufficiently small offset that cancels against earlier stages must be zero. | Positive ratio with q(δ + D) ≤ δ, minimum spacing δ and span bound D. |
| Geometric phase scales | [Orbit.bounded_ratio](../checks/SpineOrbit.lean#L26808) | A single positive ratio separates every finite prefix when q(δ + D) ≤ δ. | Distinct levels are at least δ apart and within-stage differences are at most D. |
| Geometric phase scales | [Orbit.run_entries](../checks/SpineOrbit.lean#L26823) | Each ensemble entry is integrable. | One real parameter retained through all gates. |
| Geometric phase scales | [Orbit.ratio_mean](../checks/SpineOrbit.lean#L26837) | The geometric ensemble converges entrywise to the sequentially measured state. | Matching label classes and a nonzero ratio passing separation at this depth. |
| Geometric phase scales | [Orbit.ratio_entropy](../checks/SpineOrbit.lean#L26847) | Mean-state entropy gain approaches sequence entropy less the unpaid amount. | Separation and matching labels. |
| Geometric phase scales | [Orbit.typical_history](../checks/SpineOrbit.lean#L26854) | Almost every ratio gives the entropy limit for every finite prefix and every normalized parameter density. | Any atomless ratio law and a fixed spectrum schedule. No uniform convergence claim. |
| Geometric phase scales | [Orbit.label_classes](../checks/SpineOrbit.lean#L26872) | Equal integer levels correspond exactly to equal labels. | Numbering by a finite equivalence. |
| Geometric phase scales | [Orbit.label_separated](../checks/SpineOrbit.lean#L26877) | The ratio 1/(1 + number of labels) separates the integer levels at every finite depth. | This explicit encoding is a choice. |
| Geometric phase scales | [Orbit.label_entropy](../checks/SpineOrbit.lean#L26904) | The mean-state entropy tends to that of the measured history. | One shared parameter per realization and a fixed ratio per alphabet. |
| Geometric phase scales | [Orbit.shared_gain_limit](../checks/SpineOrbit.lean#L26920) | The difference between final and initial ensemble entropies converges to the horizon entropy on a pencil. | The two endpoints use the same history and law. |
| Geometric phase scales | [Orbit.shared_ratio_field](../checks/SpineOrbit.lean#L26925) | Einstein’s equation with a cosmological constant is equivalent to the limiting entropy–area relation for this ensemble. | Existing measurer field, no-gap and dimension assumptions. |
| Shared phase histories | [Orbit.weighted_step](../checks/SpineOrbit.lean#L26493) | An output matrix entry shifts the accumulated phase difference by its current level gap. | One fixed real parameter through every stage. |
| Shared phase histories | [Orbit.weighted_integrable](../checks/SpineOrbit.lean#L26507) | The weighted entries are integrable at all finite depths. | Finite matrices and a normalized density. |
| Shared phase histories | [Orbit.mean_step](../checks/SpineOrbit.lean#L26531) | The mean obeys the phase difference recursion with arbitrary intervening gates. | The same parameter is integrated only once. |
| Shared phase histories | [Orbit.weight_limit](../checks/SpineOrbit.lean#L26550) | The Fourier weight tends to one at zero difference and to zero elsewhere. | Common repetition count tends to infinity. |
| Shared phase histories | [Orbit.history_resonance_limit](../checks/SpineOrbit.lean#L26562) | The mean tends entrywise to the sum selected by zero accumulated phase difference. | Fixed finite history. Set the external offset to zero for the physical mean. |
| Shared phase histories | [Orbit.nonresonant_zero](../checks/SpineOrbit.lean#L26587) | A difference that cannot cancel through previous stages has zero limiting contribution. | A sufficient test using all possible level pairs. |
| Shared phase histories | [Orbit.separated_history](../checks/SpineOrbit.lean#L26595) | When unequal levels cannot cancel earlier gaps, the limiting sum equals the sequentially pinched state. | Equal levels must coincide with the specified labels. |
| Shared phase histories | [Orbit.finite_offsets](../checks/SpineOrbit.lean#L26610) | Only finitely many offsets can cancel a finite history. | Finite basis at each stage. |
| Shared phase histories | [Orbit.scale_choice](../checks/SpineOrbit.lean#L26621) | A positive integer multiplier avoids every cancellation of a new nonzero gap against earlier stages. | The set of exclusions depends on earlier levels. |
| Shared phase histories | [Orbit.same_prefix](../checks/SpineOrbit.lean#L26641) | Offset and separation conditions use only the preceding levels. | Two schedules agree on the prefix. |
| Shared phase histories | [Orbit.scale_history](../checks/SpineOrbit.lean#L26651) | Positive integer multipliers can separate all stages of any given finite history. | No upper bound on the multipliers. |
| Shared phase histories | [Orbit.shared_history](../checks/SpineOrbit.lean#L26675) | For suitable integer scales, one fixed parameter per realization reproduces the final state of a finite sequence of nonselective measurements in the ensemble limit. | Arbitrary intervening unitaries, normalized density and specified label spectra. |
| Shared phase histories | [Orbit.shared_reversal](../checks/SpineOrbit.lean#L26695) | Two opposite spectra and identity intervening gates restore the initial state at every repetition count. | The same parameter acts at both stages. |
| Shared oscillator parameter | [Orbit.held_unit](../checks/SpineOrbit.lean#L26323) | Repeated use of one fixed oscillator parameter gives a unitary at every depth. | Finite basis with assigned real levels. |
| Shared oscillator parameter | [Orbit.held_entry](../checks/SpineOrbit.lean#L26327) | The off-diagonal phase is the Fourier character at depth times level difference. | The same parameter multiplies every step. |
| Shared oscillator parameter | [Orbit.held_echo](../checks/SpineOrbit.lean#L26337) | Reversing the sign of that same parameter for the same depth restores the input exactly. | The inverse must be paired with the original realization. |
| Shared oscillator parameter | [Orbit.held_pointer](../checks/SpineOrbit.lean#L26346) | Writing a label, rotating the pointer and undoing the write restores blank and transfers the phase to the system. | Coherent pointer with no intermediate observation. |
| Shared oscillator parameter | [Orbit.held_limit](../checks/SpineOrbit.lean#L26367) | The mean tends entrywise to pinching by equal levels via the Riemann–Lebesgue lemma. | A nonnegative normalized density on the real line. No rate or pointwise convergence of individual runs. |
| Shared oscillator parameter | [Orbit.held_transfer](../checks/SpineOrbit.lean#L26384) | The target probability of the mean tends to the collision probability of the level distribution. | Perfect uninterrupted two-gate transfer between basis states. |
| Shared oscillator parameter | [Orbit.held_integrable](../checks/SpineOrbit.lean#L26405) | The weighted entries are integrable. | The density has unit mass and the rotating factor has unit modulus. |
| Shared oscillator parameter | [Orbit.held_positive](../checks/SpineOrbit.lean#L26446) | The ensemble mean is positive semidefinite. | Nonnegative density and positive input. |
| Shared oscillator parameter | [Orbit.held_entropy](../checks/SpineOrbit.lean#L26462) | Mean-state entropy gain tends to relative entropy to the pinched state. | An ensemble average at each depth. |
| Shared oscillator parameter | [Orbit.held_single_entropy](../checks/SpineOrbit.lean#L26469) | Every realization preserves the initial von Neumann entropy at every depth. | Fixed oscillator parameter. |
| Reversible memory | [Orbit.pointer_blank](../checks/SpineOrbit.lean#L26211) | Reversing the write restores the blank memory in product with the system at every contact depth. | The fresh auxiliary outputs have been traced out. The system retains a phase channel. |
| Reversible memory | [Orbit.pointer_entry](../checks/SpineOrbit.lean#L26232) | Each coherence is multiplied by the corresponding phase contact factor raised to the contact count. | The phase depends only on the written label. |
| Reversible memory | [Orbit.pointer_limit](../checks/SpineOrbit.lean#L26239) | Coherences within equal-phase classes survive and the other entries vanish in the limit. | Unit phases, positive finite weight ratio and fresh independent contacts. |
| Reversible memory | [Orbit.pointer_transfer](../checks/SpineOrbit.lean#L26247) | After unwriting, target probability tends to the collision probability of the phase classes. | Perfect uninterrupted transfer. The phase classes can merge labels. |
| Reversible memory | [Orbit.sign_read](../checks/SpineOrbit.lean#L26271) | Two opposite phases scale the off-block terms by ((1−r)/(1+r))ⁿ. | A nonnegative auxiliary weight ratio r. |
| Reversible memory | [Orbit.sign_transfer](../checks/SpineOrbit.lean#L26289) | A balanced exchange succeeds with probability (1 + ((1−r)/(1+r))ⁿ)/2. | The binary pointer distinguishes the endpoints and receives opposite phase signs. |
| Classical feedback | [Orbit.path_mass](../checks/SpineOrbit.lean#L26055) | The intermediate receiver label probability is the squared matched amplitude. | Conserving first gate and positive gap. |
| Classical feedback | [Orbit.resolved_branch](../checks/SpineOrbit.lean#L26090) | Projecting onto a receiver label gives its probability times the corresponding matched basis state. | Unnormalized branch, including zero probability. |
| Classical feedback | [Orbit.path_state](../checks/SpineOrbit.lean#L26061) | For each populated branch the excited probability after the second gate equals the prior probability of that branch. The reduced state is diagonal. | Perfect uninterrupted transfer and matched two-level gates. |
| Classical feedback | [Orbit.feedback_optimal](../checks/SpineOrbit.lean#L26114) | A controller maximizes mean energy reduction by flipping on branches whose probability exceeds one half. | An arbitrary receiver unitary per classical path after the fixed second gate. |
| Classical feedback | [Orbit.split_unit](../checks/SpineOrbit.lean#L26151) | The equal-split exchange is unitary. | Matched Boolean pair. |
| Classical feedback | [Orbit.split_branch](../checks/SpineOrbit.lean#L26153) | Each path is fair and gives a diagonal receiver with equal populations. | Equal-split exchange used twice. |
| Classical feedback | [Orbit.split_feedback](../checks/SpineOrbit.lean#L26172) | All branch-dependent receiver unitaries have zero mean energy reduction. | Classical intermediate record only. |
| Classical feedback | [Orbit.split_joint](../checks/SpineOrbit.lean#L26179) | The intermediate label and final receiver level have uniform joint law. | Before any feedback. |
| Classical feedback | [Orbit.split_clear](../checks/SpineOrbit.lean#L26185) | The minimum heat budget for clearing the earlier bit given the later level is kT log 2. | RecordRecovery process model, no additional side information. |
| Local work | [Orbit.bit_shell_entry](../checks/SpineOrbit.lean#L25894) | A matched pair cannot transition to an unmatched pair. | Complementary two-level Hamiltonian with a positive gap. |
| Local work | [Orbit.bit_output_row](../checks/SpineOrbit.lean#L25908) | Every unmatched row of the final joint density matrix vanishes. | Matched ground start, two conserving unitaries and an intermediate block measurement. |
| Local work | [Orbit.bit_reduced](../checks/SpineOrbit.lean#L25919) | The reduced receiver is diagonal and its excited population equals the joint top probability. | No access to the source or label. |
| Local work | [Orbit.bit_target](../checks/SpineOrbit.lean#L25940) | The final top probability is one for indistinguishable paths and the sum of squared path weights otherwise. | Perfect uninterrupted transfer. The first gate conserves total energy. |
| Local work | [Orbit.bit_unitary_drop](../checks/SpineOrbit.lean#L25972) | For a diagonal receiver the energy reduction equals the transition probability times the inversion times the gap. | Arbitrary two-level unitary control. |
| Local work | [Orbit.local_work_optimum](../checks/SpineOrbit.lean#L25992) | A flip attains the maximum local energy reduction. It gives the full gap for one label and the gap times squared path imbalance for distinct labels. | Perfect uninterrupted transfer with two conserving gates. The external control is unrestricted and its cost is excluded. |
| Local work | [Orbit.resolved_half_passive](../checks/SpineOrbit.lean#L26016) | The receiver holds half the gap and every local unitary leaves its energy unchanged. | Equal split and distinguishing measurement with discarded result. |
| Energy after measurement | [Orbit.read_shell](../checks/SpineOrbit.lean#L25752) | Every final basis output of positive probability has the starting total energy. | Both unitaries commute with the diagonal Hamiltonian. The intermediate measurement groups basis states. |
| Energy after measurement | [Orbit.mean_target_bounds](../checks/SpineOrbit.lean#L25774) | A target probability and bounds on the other occupied levels bound the mean. | Only levels with nonzero probability need bounds. |
| Energy after measurement | [Orbit.ladder_read_budget](../checks/SpineOrbit.lean#L25805) | Complementary source and receiver energies sum to the initial total in expectation. Misses lie between the lowest and penultimate receiver levels. | Strictly rising receiver ladder. Perfect bottom-to-top transfer without a record. Both gates conserve energy. |
| Energy after measurement | [Orbit.horizon_read_budget](../checks/SpineOrbit.lean#L25849) | The average receiver gain is at least the top load times the label collision probability. The shortfall is at least the final spin draw times the miss probability. | Fixed entropy and charge on a finite Kerr–Newman ladder with positive spin step and nonnegative final angular momentum. |
| Intermediate records | [Orbit.transfer_collision](../checks/SpineOrbit.lean#L25650) | The final target probability equals the sum of squared intermediate label probabilities. | Two finite unitaries with perfect coherent transfer from a basis state to a basis target up to phase. Nonselective intermediate block measurement. |
| Intermediate records | [Orbit.transfer_coarsen](../checks/SpineOrbit.lean#L25721) | Combining labels before measurement weakly increases target probability. | Same two gates and initial state. |
| Intermediate records | [Orbit.label_surprise](../checks/SpineOrbit.lean#L25684) | The collision probability is positive and its negative natural logarithm is bounded by Shannon entropy. | Finite probability distribution, including zero weights. |
| Intermediate records | [Orbit.transfer_surprise](../checks/SpineOrbit.lean#L25710) | The negative log of the surviving target probability is at most the intermediate label entropy. | Perfect uninterrupted transfer. No recovery of the measurement record. |
| Coherent transfer | [Orbit.flight_entry](../checks/SpineOrbit.lean#L25369) | The intermediate density matrix is the outer product of the starting column. | Basis input and one unitary. |
| Coherent transfer | [Orbit.flight_pop](../checks/SpineOrbit.lean#L25374) | Intermediate probabilities are squared amplitudes. | Basis measurement. |
| Coherent transfer | [Orbit.registered_paths](../checks/SpineOrbit.lean#L25379) | Full intermediate pinching makes the final probability a sum of products of step probabilities. | Same gate twice, no feedback. |
| Coherent transfer | [Orbit.registered_half](../checks/SpineOrbit.lean#L25391) | The probability of reaching a different basis target after intermediate pinching is at most one half. | Reciprocal squared amplitudes in the measured basis. |
| Coherent transfer | [Orbit.flight_match](../checks/SpineOrbit.lean#L25410) | Perfect coherent transfer equates the incoming and outgoing probabilities for every intermediate label. | Target column condition up to a unit phase. |
| Coherent transfer | [Orbit.flight_entropy](../checks/SpineOrbit.lean#L25420) | The intermediate basis distribution has at least log 2 nats of entropy. | Perfect two-step transfer and reciprocity, distinct endpoints. |
| Coherent transfer | [Orbit.swap_adjoint](../checks/SpineOrbit.lean#L25449) | The transposition matrix is Hermitian. | Two labels in a finite basis. |
| Coherent transfer | [Orbit.swap_square](../checks/SpineOrbit.lean#L25456) | A transposition squares to the identity. | Permutation gate. |
| Coherent transfer | [Orbit.half_square](../checks/SpineOrbit.lean#L25460) | Two applications of the constructed gate give the transposition. | Complex linear combination of identity and swap. |
| Coherent transfer | [Orbit.half_unit](../checks/SpineOrbit.lean#L25473) | The constructed gate is unitary. | Finite basis. |
| Coherent transfer | [Orbit.half_reciprocal](../checks/SpineOrbit.lean#L25490) | Forward and reverse squared amplitudes agree. | Constructed gate. |
| Coherent transfer | [Orbit.half_perfect](../checks/SpineOrbit.lean#L25497) | The squared gate transfers the initial column exactly to the target. | No intervening cut. |
| Coherent transfer | [Orbit.half_pop](../checks/SpineOrbit.lean#L25502) | The intermediate distribution puts equal weight on the endpoints. | Distinct endpoints. |
| Coherent transfer | [Orbit.half_registered](../checks/SpineOrbit.lean#L25513) | The gate attains the upper bound after complete registration. | Distinct endpoints. |
| Coherent transfer | [Orbit.full_cut_entropy](../checks/SpineOrbit.lean#L25521) | The pinched entropy equals the intermediate outcome entropy. | Complete basis dephasing. |
| Coherent transfer | [Orbit.half_entropy](../checks/SpineOrbit.lean#L25529) | The completely pinched state has entropy log 2. | Distinct endpoints. |
| Coherent transfer | [Orbit.half_conserves](../checks/SpineOrbit.lean#L25539) | The gate commutes with any diagonal observable taking equal values at both endpoints. | Matched observable values. |
| Coherent transfer | [Orbit.half_second](../checks/SpineOrbit.lean#L25550) | The coherent output density matrix is the target basis state. | Same gate twice. |
| Coherent transfer | [Orbit.half_cut](../checks/SpineOrbit.lean#L25564) | The cut is equivalent either to leaving the state intact or to full dephasing. | Two supported labels and a projective partition. |
| Coherent transfer | [Orbit.half_readout](../checks/SpineOrbit.lean#L25579) | Transfer probability is one for a shared label and one half for distinct labels. | Intermediate nonselective cut. |
| Coherent transfer | [Orbit.split_amplitude](../checks/SpineOrbit.lean#L25592) | The two supported amplitudes are the two complex splitting coefficients. | Distinct labels. |
| Coherent transfer | [Orbit.matched_half](../checks/SpineOrbit.lean#L25598) | The gate commutes with the total of complementary source and receiver observables. | Matched pair labels. |
| Coherent transfer | [Orbit.horizon_half](../checks/SpineOrbit.lean#L25603) | The reciprocal gate preserves both summed energy and summed angular momentum. | Complementary horizon ladder. |
| Coherent transfer | [Orbit.matched_readout](../checks/SpineOrbit.lean#L25610) | Total energy registration preserves full transfer, while receiver registration gives half and log 2 nats. | Distinct matched pairs. |
| Coherent transfer | [Orbit.flight_cost](../checks/SpineOrbit.lean#L25626) | The relative entropy to the intermediate fully pinched state is at least log 2. | Perfect coherent transfer by two uses of the same reciprocal unitary. |
| Fixed ladder | [Orbit.advance_reverse](../checks/SpineOrbit.lean#L25203) | The paired shift has an explicit inverse. | Matched labels advance together and unmatched labels stay fixed. |
| Fixed ladder | [Orbit.track_unit](../checks/SpineOrbit.lean#L25209) | The same permutation gate is unitary at every step. | Finite nonempty ladder. |
| Fixed ladder | [Orbit.track_conserves](../checks/SpineOrbit.lean#L25212) | The gate commutes with the total of complementary observables. | Receiver levels equal a constant minus the source levels. |
| Fixed ladder | [Orbit.track_transition](../checks/SpineOrbit.lean#L25219) | A basis start at the first matched pair reaches the nth matched pair modulo the number of labels. | One fixed unitary. |
| Fixed ladder | [Orbit.track_cycle](../checks/SpineOrbit.lean#L25228) | The initial paired basis state returns after one complete circuit. | No intervention to remove the stored energy. |
| Fixed ladder | [Orbit.track_capacity](../checks/SpineOrbit.lean#L25233) | N distinct angular momentum labels require at least N receiver labels. | Definite receiver label at each step, nonzero spacing and no other exchange channel. |
| Fixed ladder | [Orbit.track_observables](../checks/SpineOrbit.lean#L25251) | Both total horizon energy plus receiver energy and total angular momentum commute with the gate. | Complementary matched spectra. |
| Fixed ladder | [Orbit.track_required](../checks/SpineOrbit.lean#L25258) | The source fixes all receiver energy differences on a conserving path. | Specified joint labels and total energy. |
| Fixed ladder | [Orbit.track_increment](../checks/SpineOrbit.lean#L25265) | The next receiver increment equals the current finite horizon energy drop. | Fixed entropy and charge. |
| Fixed ladder | [Orbit.track_rises](../checks/SpineOrbit.lean#L25274) | The load grows strictly along the path before wraparound. | Positive step and nonnegative final angular momentum. |
| Fixed ladder | [Orbit.track_tapers](../checks/SpineOrbit.lean#L25284) | Successive increments strictly decrease. | Positive entropy and nonzero angular momentum spacing. |
| Fixed ladder | [Orbit.track_penrose](../checks/SpineOrbit.lean#L25297) | The load obeys the irreducible mass energy bound. | Uses the existing area law inequality at constant entropy. |
| Fixed ladder | [Orbit.track_receipt](../checks/SpineOrbit.lean#L25302) | Step n transfers n angular momentum increments and the corresponding total finite energy drop. | Initial paired basis state, before wraparound. |
| Fixed ladder | [Orbit.reciprocal_steps](../checks/SpineOrbit.lean#L25314) | Two successive transition probabilities through distinct endpoints sum to at most one. | Same unitary with reciprocal squared amplitudes. |
| Fixed ladder | [Orbit.no_flat_receiver](../checks/SpineOrbit.lean#L25328) | No constant increment fits a conserving path of three or more equally spaced source angular momenta. | Fixed entropy and charge, nonzero spacing. |
| Fixed ladder | [Orbit.track_directed](../checks/SpineOrbit.lean#L25340) | The cyclic gate violates reciprocity of squared amplitudes. | At least three paired labels. |
| Horizon contact | [Orbit.spin_curve_smooth](../checks/SpineOrbit.lean#L25016) | The fixed-entropy energy curve has a derivative everywhere. | Positive entropy and fixed charge. |
| Horizon contact | [Orbit.spin_detunes](../checks/SpineOrbit.lean#L25028) | The next equal angular momentum step has a strictly smaller energy difference. | Nonzero spacing on a fixed positive entropy curve. |
| Horizon contact | [Orbit.rotor_offsets](../checks/SpineOrbit.lean#L25042) | The two source observables reduce to a constant and a binary gap. | Two prescribed angular momenta. |
| Horizon contact | [Orbit.matched_swap](../checks/SpineOrbit.lean#L25054) | Swap is unitary and conserves both energy and angular momentum. | Receiver matches the finite energy and angular momentum differences. |
| Horizon contact | [Orbit.exchange_iff_gap](../checks/SpineOrbit.lean#L25064) | A conserving excitation exchange exists exactly at the finite energy gap. | Only the source and receiver participate. |
| Horizon contact | [Orbit.detuned_lock](../checks/SpineOrbit.lean#L25076) | Every allowed matrix entry is diagonal away from resonance. | Nonzero angular momentum spacing. |
| Horizon contact | [Orbit.detuned_energy](../checks/SpineOrbit.lean#L25086) | Off resonance the receiver gains zero mean energy. | Any input, including correlated states. |
| Horizon contact | [Orbit.next_step_lock](../checks/SpineOrbit.lean#L25096) | The first receiver cannot draw from the next equally spaced pair. | Fixed tuning, fixed entropy and charge, no other channels. |
| Horizon contact | [Orbit.rotor_gibbs](../checks/SpineOrbit.lean#L25103) | The Gibbs state using both absolute endpoint observables agrees with the gap model. | Supplied rotation parameter and inverse temperature. |
| Horizon contact | [Orbit.slope_bracket](../checks/SpineOrbit.lean#L25123) | The finite energy difference lies strictly between the two derivative estimates. | Nonzero step, positive entropy. |
| Horizon contact | [Orbit.rotor_threshold](../checks/SpineOrbit.lean#L25133) | Local unitary extraction is possible exactly above the secant rotation rate. | Positive temperature and positive finite draw. |
| Horizon contact | [Orbit.rotor_receipt](../checks/SpineOrbit.lean#L25144) | Mean energy and angular momentum gains share the same population factor. | Swap and population-reversed receiver. |
| Horizon contact | [Orbit.matched_horizon_draw](../checks/SpineOrbit.lean#L25157) | A matched swap gives positive mean energy gain with exact source debits for both quantities. | Subextremal upper endpoint, rotating Gibbs preparation and reversed receiver. |
| Horizon transfer | [Orbit.spin_scale_pos](../checks/SpineOrbit.lean#L24802) | The coefficient of squared angular momentum is positive. | Positive horizon entropy. |
| Horizon transfer | [Orbit.rest_square_pos](../checks/SpineOrbit.lean#L24809) | The constant part of squared energy is positive. | Positive horizon entropy. |
| Horizon transfer | [Orbit.spin_energy_pos](../checks/SpineOrbit.lean#L24816) | The mass formula gives positive energy. | Positive horizon entropy. |
| Horizon transfer | [Orbit.spin_square](../checks/SpineOrbit.lean#L24824) | Squared energy is affine in squared angular momentum. | Kerr–Newman mass relation at fixed entropy and charge. |
| Horizon transfer | [Orbit.spin_slope](../checks/SpineOrbit.lean#L24831) | Energy times its angular momentum derivative equals the quadratic coefficient times angular momentum. | Derivative of the fixed-entropy energy curve. |
| Horizon transfer | [Orbit.spin_draw_balance](../checks/SpineOrbit.lean#L24842) | The finite correction obeys an exact quadratic identity. | Same entropy and charge at the endpoints. |
| Horizon transfer | [Orbit.spin_draw_strict](../checks/SpineOrbit.lean#L24849) | Finite energy decrease lies strictly below the tangent estimate. | Nonzero transfer, positive entropy. |
| Horizon transfer | [Orbit.spin_draw_pos](../checks/SpineOrbit.lean#L24867) | Reducing the absolute angular momentum releases positive energy. | Transfer between zero and twice the initial positive angular momentum. |
| Horizon transfer | [Orbit.draw_window](../checks/SpineOrbit.lean#L24875) | Two inequalities test the exact budget for a scaled transfer. | Positive scale and fixed entropy and charge. |
| Horizon transfer | [Orbit.draw_scales](../checks/SpineOrbit.lean#L24896) | The tangent threshold is equivalent to strict budget room at every sufficiently small positive scale. | Positive angular momentum gap. |
| Horizon transfer | [Orbit.draw_counterexample](../checks/SpineOrbit.lean#L24917) | A gap exists between finite budget and initial tangent. | Positive reduction in absolute angular momentum. |
| Horizon transfer | [Orbit.horizon_activation](../checks/SpineOrbit.lean#L24926) | The relay releases energy exactly when sufficiently small proportional transfers fit with slack. | Subextremal Kerr–Newman parameters, matched preparation, positive gaps. |
| Horizon transfer | [Orbit.horizon_mismatch](../checks/SpineOrbit.lean#L24941) | The rotating state can be active while the full gap exceeds the fixed-entropy budget. | Subextremal horizon and positive reduction in absolute angular momentum. |
| Horizon transfer | [Orbit.exterior_activation](../checks/SpineOrbit.lean#L24956) | A strict activation inequality persists for the angular velocity of nearby exterior zero-angular-momentum observers. | Fixed positive inverse temperature. |
| Horizon transfer | [Orbit.relay_scale](../checks/SpineOrbit.lean#L24972) | The same population difference scales both energy and angular momentum. | Two-level population flip. |
| Horizon transfer | [Orbit.horizon_mean_window](../checks/SpineOrbit.lean#L24980) | Exact strict budget test for the mean relay transfer. | Horizon temperature and angular velocity supplied to the source state. |
| Energy storage | [Orbit.product_mean](../checks/SpineOrbit.lean#L24591) | Mean additive energy splits across an independent pair. | Finite product state. |
| Energy storage | [Orbit.product_gibbs](../checks/SpineOrbit.lean#L24610) | The Gibbs state of an additive spectrum factors. | Common inverse temperature. |
| Energy storage | [Orbit.equal_entropy_floor](../checks/SpineOrbit.lean#L24624) | At fixed entropy the positive-temperature Gibbs state minimizes mean energy. | Finite diagonal Hamiltonian. |
| Energy storage | [Orbit.flip_gibbs](../checks/SpineOrbit.lean#L24635) | Flipping the rotating state gives an ordinary Gibbs state at inverse temperature β(Ω m − d)/d. | Positive energy gap d. |
| Energy storage | [Orbit.relay_in_reverse](../checks/SpineOrbit.lean#L24663) | The source–receiver swap is its own inverse. | Two-level factors. |
| Energy storage | [Orbit.relay_out_reverse](../checks/SpineOrbit.lean#L24664) | The receiver–storage swap is its own inverse. | Two-level factors. |
| Energy storage | [Orbit.relay_conserves](../checks/SpineOrbit.lean#L24669) | Each swap preserves the total of any shared two-level observable. | Use gap d for energy and m for angular momentum. |
| Energy storage | [Orbit.relay_transfer](../checks/SpineOrbit.lean#L24681) | Two swaps permute the entire product state. | Arbitrary source, receiver and storage inputs. |
| Energy storage | [Orbit.relay_budget](../checks/SpineOrbit.lean#L24689) | Total mean energy or angular momentum is unchanged on charging. | Same additive observable on all cells. |
| Energy storage | [Orbit.relay_storage](../checks/SpineOrbit.lean#L24696) | The receiver returns to its starting state and the storage cell receives the source state. | Receiver and storage start alike. |
| Energy storage | [Orbit.relay_floor](../checks/SpineOrbit.lean#L24719) | The three passive cells attain the minimum energy at the initial entropy. | Positive gap and inverse temperature, Ω m above the gap. |
| Energy storage | [Orbit.relay_optimal](../checks/SpineOrbit.lean#L24736) | A joint unitary cannot extract more mean energy than the source lost. | Matched passive inputs above threshold. |
| Energy storage | [Orbit.unload_reverse](../checks/SpineOrbit.lean#L24760) | The storage flip is an involution. | External control. |
| Energy storage | [Orbit.relay_discharge](../checks/SpineOrbit.lean#L24764) | The storage flip leaves all three cells in the same passive state above threshold. | Storage and receiver prepared in the flipped source state. |
| Energy storage | [Orbit.relay_yield](../checks/SpineOrbit.lean#L24773) | The energy released by the flip equals the source depletion and is positive exactly for d < Ω m. | Matched inputs, positive d and β. |
| Growing record | [Orbit.frame_unit](../checks/SpineOrbit.lean#L24131) | The active gate lifts to a unitary on the entire record. | Finite tensor factors. |
| Growing record | [Orbit.frame_evolution](../checks/SpineOrbit.lean#L24136) | Relabelling exposes the gate tensored with identity. | A chosen factorization. |
| Growing record | [Orbit.frame_entry](../checks/SpineOrbit.lean#L24146) | The active pair evolves with the spectator indices fixed. | Arbitrary correlations. |
| Growing record | [Orbit.frame_local](../checks/SpineOrbit.lean#L24154) | Reducing to the active pair commutes with the lifted gate. | Arbitrary prior joint state. |
| Growing record | [Orbit.frame_remote](../checks/SpineOrbit.lean#L24167) | The old output marginal is invariant. | The gate touches only the active pair. |
| Growing record | [Orbit.active_input](../checks/SpineOrbit.lean#L24210) | The active pair starts in the system marginal times the new input. | Independent input. |
| Growing record | [Orbit.nested_view](../checks/SpineOrbit.lean#L24218) | Tracing out the two output factors gives the system view. | Finite factors. |
| Growing record | [Orbit.output_step](../checks/SpineOrbit.lean#L24235) | The new system marginal agrees with one fresh contact. | Earlier outputs retained. |
| Growing record | [Orbit.output_preserves](../checks/SpineOrbit.lean#L24242) | The full earlier output state survives the next gate. | No claim that its correlations with the system stay fixed. |
| Growing record | [Orbit.output_inverse](../checks/SpineOrbit.lean#L24254) | The inverse recovers the prior joint state tensored with the incoming auxiliary. | Access to all outputs. |
| Growing record | [Orbit.output_entropy](../checks/SpineOrbit.lean#L24263) | Joint entropy increases by the entropy of the added input. | Independent Gibbs input. |
| Growing record | [Orbit.roll_depth](../checks/SpineOrbit.lean#L24274) | The marginal equals the iterated reduced dynamics at every finite depth. | Same gate, separate inputs. |
| Growing record | [Orbit.roll_entropy](../checks/SpineOrbit.lean#L24280) | Total entropy counts the initial entropy and all supplied input entropies. | No extra entropy from the joint unitaries. |
| Growing record | [Orbit.roll_size](../checks/SpineOrbit.lean#L24287) | Output dimension multiplies by the auxiliary dimension at each step. | Construction size, no minimality claim. |
| Growing record | [Orbit.record_consistency](../checks/SpineOrbit.lean#L24297) | Tracing out the newest output restores the full older output marginal. | Successive finite records. |
| Growing record | [Orbit.empty_view](../checks/SpineOrbit.lean#L24314) | An empty record accepts any initial density matrix. | Trivial initial auxiliary. |
| Growing record | [Orbit.roll_dephase](../checks/SpineOrbit.lean#L24320) | The retained output construction realizes dephasing in the marginal limit. | Connected transitions, distinct levels and Gibbs populations. |
| Growing record | [Orbit.roll_gain](../checks/SpineOrbit.lean#L24327) | The limiting marginal gain is the relative entropy to the dephased input. | All finite joint steps reversible. |
| Growing record | [Orbit.roll_obstruction](../checks/SpineOrbit.lean#L24339) | Every fixed finite simulator with the same initial marginal misses positive limiting gain at arbitrarily late steps. | Repeated fixed unitary without resets. |
| Rotating source | [Orbit.combined_mean](../checks/SpineOrbit.lean#L24366) | Mean additive energy splits across the two marginals. | Initial correlations allowed. |
| Rotating source | [Orbit.exchange_mean](../checks/SpineOrbit.lean#L24378) | The receiver gains exactly what the source loses. | Unitary conserving the summed observable. |
| Rotating source | [Orbit.draw_requires_match](../checks/SpineOrbit.lean#L24397) | Positive energy draw requires a nonzero coupling with matched energy differences. | Necessary condition. |
| Rotating source | [Orbit.spin_mean](../checks/SpineOrbit.lean#L24415) | Mean rotating energy equals mean energy less rotation rate times mean angular momentum. | Diagonal observables. |
| Rotating source | [Orbit.rotating_account](../checks/SpineOrbit.lean#L24430) | A source entropy and relative entropy identity accounts for energy and angular momentum transfer. | Both additive quantities conserved, fixed rotating Gibbs reference. |
| Rotating source | [Orbit.rotation_bound](../checks/SpineOrbit.lean#L24445) | Positive draw lies strictly below rotation rate times received angular momentum. | Initial rotating Gibbs source, positive inverse temperature and nondecreasing source entropy. |
| Rotating source | [Orbit.swap_levels](../checks/SpineOrbit.lean#L24475) | Swapping equal two-level systems preserves each shared additive observable. | Same level spacing on both sides. |
| Rotating source | [Orbit.swap_product](../checks/SpineOrbit.lean#L24481) | Swap exchanges the two states. | Product preparation. |
| Rotating source | [Orbit.swap_receipt](../checks/SpineOrbit.lean#L24489) | The receiver obtains the source state and vice versa. | Two-level swap. |
| Rotating source | [Orbit.spin_work](../checks/SpineOrbit.lean#L24510) | The flip lowers energy exactly when the rotational term exceeds the gap. | Positive energy gap and inverse temperature. |
| Rotating source | [Orbit.bit_mixing](../checks/SpineOrbit.lean#L24525) | Final mean energy is a convex combination of unchanged and flipped energies. | Diagonal two-level input and any unitary. |
| Rotating source | [Orbit.bit_weights](../checks/SpineOrbit.lean#L24537) | The two mixing weights sum to one. | Two-level unitary. |
| Rotating source | [Orbit.spin_optimum](../checks/SpineOrbit.lean#L24543) | No local unitary beats the lower of the flipped and original energies. | Rotating two-level Gibbs state. |
| Rotating source | [Orbit.spin_extractable](../checks/SpineOrbit.lean#L24561) | Some unitary lowers mean energy exactly for d < Ω m. | Prescribed two-level model. |
| Rotating source | [Orbit.spin_cycle](../checks/SpineOrbit.lean#L24572) | The flip restores the receiver and its energy decrease equals the source depletion. | Above threshold, initially flipped receiver. No explicit load. |
| Finite retention | [Orbit.retained_unit](../checks/SpineOrbit.lean#L23941) | Every power of the joint gate is unitary. | Fixed finite unitary. |
| Finite retention | [Orbit.power_returns](../checks/SpineOrbit.lean#L23945) | A sequence of arbitrarily late powers approaches the identity. | Finite dimension, no bound on return depth. |
| Finite retention | [Orbit.retained_zero](../checks/SpineOrbit.lean#L23981) | The initial reduced view equals the system marginal. | Arbitrary joint preparation. |
| Finite retention | [Orbit.retained_replay](../checks/SpineOrbit.lean#L23987) | Each reduced entry returns arbitrarily close to its value at any fixed step. | Same sequence of shifts for all entries. |
| Finite retention | [Orbit.retained_entropy_replay](../checks/SpineOrbit.lean#L24000) | The reduced entropy returns arbitrarily close to each earlier value. | Finite joint system. |
| Finite retention | [Orbit.retained_entry_limit](../checks/SpineOrbit.lean#L24006) | A convergent reduced entry must have been constant. | Fixed joint unitary. |
| Finite retention | [Orbit.retained_entropy_limit](../checks/SpineOrbit.lean#L24013) | A convergent reduced entropy must have been constant. | Initial correlations allowed. |
| Finite retention | [Orbit.retained_reversal](../checks/SpineOrbit.lean#L24020) | After any positive entropy gain, arbitrarily late steps have lower entropy than that elevated value. | No claim of a decrease below the starting value. |
| Finite retention | [Orbit.kept_start](../checks/SpineOrbit.lean#L24037) | Preparing a Gibbs auxiliary preserves the system marginal. | Product preparation. |
| Finite retention | [Orbit.kept_first](../checks/SpineOrbit.lean#L24045) | The fresh and retained models agree exactly after one interaction. | Same gate and same Gibbs auxiliary. |
| Finite retention | [Orbit.reuse_separation](../checks/SpineOrbit.lean#L24061) | Along returns, retained minus fresh coherence approaches the input entry. | Connected reciprocal gate, distinct energies. |
| Finite retention | [Orbit.late_separation](../checks/SpineOrbit.lean#L24073) | Arbitrarily late differences exceed any threshold below the initial coherence magnitude. | Same gate and input. |
| Finite retention | [Orbit.reuse_entropy_gap](../checks/SpineOrbit.lean#L24083) | Along returns, fresh minus retained entropy approaches the dephasing gain. | Gibbs populations and connected transitions on distinct levels. |
| Finite retention | [Orbit.finite_simulator_gap](../checks/SpineOrbit.lean#L24098) | Any fixed finite unitary simulator misses the limiting gain by arbitrarily close to its full value at arbitrarily late steps. | Same starting marginal, arbitrary finite auxiliary and initial correlations. |
| Repeated gaps | [Orbit.block_single](../checks/SpineOrbit.lean#L23644) | Each auxiliary transition and system input permit at most one system output. | Energy conservation and distinct system levels. |
| Repeated gaps | [Orbit.block_value](../checks/SpineOrbit.lean#L23651) | The column mass reduces to the one occupied squared amplitude. | A nonzero transition. |
| Repeated gaps | [Orbit.pair_value](../checks/SpineOrbit.lean#L23659) | The pair sum reduces to one weighted output pair. | Both transitions active in the block. |
| Repeated gaps | [Orbit.pair_bound](../checks/SpineOrbit.lean#L23670) | The arithmetic mean of the column masses bounds pair transport times a common cap. | Nonnegative cap. |
| Repeated gaps | [Orbit.pair_mono](../checks/SpineOrbit.lean#L23692) | Transport of bounds preserves order. | Positive thermal weights. |
| Repeated gaps | [Orbit.pair_positive](../checks/SpineOrbit.lean#L23698) | Nonnegative bounds remain nonnegative. | Positive thermal weights. |
| Repeated gaps | [Orbit.mass_total](../checks/SpineOrbit.lean#L23705) | The weighted column masses sum to one. | Normalized Gibbs auxiliary and unitary. |
| Repeated gaps | [Orbit.block_total](../checks/SpineOrbit.lean#L23713) | The averaged mass bound preserves constants. | Same normalization. |
| Repeated gaps | [Orbit.pair_cap](../checks/SpineOrbit.lean#L23720) | Pair transport cannot exceed a common nonnegative upper bound. | Distinct levels. |
| Repeated gaps | [Orbit.pair_propagate](../checks/SpineOrbit.lean#L23726) | Saturating the maximum forces a matching transition at the same gap on every active branch. | Positive maximum. |
| Repeated gaps | [Orbit.pair_boundary](../checks/SpineOrbit.lean#L23755) | A positive maximum of a fixed bound occurs only on the diagonal. | Connected finite spectrum with distinct levels. |
| Repeated gaps | [Orbit.tail_positive](../checks/SpineOrbit.lean#L23787) | The propagated off-diagonal indicator stays nonnegative. | Fresh identical contacts. |
| Repeated gaps | [Orbit.pair_diag](../checks/SpineOrbit.lean#L23793) | Zero diagonal is invariant for pair bounds. | Distinct levels. |
| Repeated gaps | [Orbit.tail_decreases](../checks/SpineOrbit.lean#L23805) | The propagated indicator decreases pointwise. | Distinct levels. |
| Repeated gaps | [Orbit.tail_converges](../checks/SpineOrbit.lean#L23825) | The bounds converge to their pointwise infimum. | Monotone bounded sequence. |
| Repeated gaps | [Orbit.tail_fixed](../checks/SpineOrbit.lean#L23830) | The limit is invariant under pair transport. | Finite sums. |
| Repeated gaps | [Orbit.tail_zero](../checks/SpineOrbit.lean#L23838) | Every limiting pair bound vanishes. | Connected finite spectrum with distinct levels. |
| Repeated gaps | [Orbit.pair_transfer](../checks/SpineOrbit.lean#L23859) | Weighted absolute output entries are bounded by input entries with transported weights. | Triangle inequality for the reduced map. |
| Repeated gaps | [Orbit.load_iterate](../checks/SpineOrbit.lean#L23882) | The bound iterates through an arbitrary number of contacts. | Same gate and fresh auxiliary law. |
| Repeated gaps | [Orbit.resonant_decay](../checks/SpineOrbit.lean#L23891) | Every off-diagonal entry tends to zero, including repeated gaps. | Connected finite transitions and distinct levels, arbitrary input. |
| Repeated gaps | [Orbit.resonant_dephase](../checks/SpineOrbit.lean#L23908) | The reduced dynamics converge to energy dephasing of the input. | Also requires Gibbs populations to keep the diagonal fixed. |
| Repeated gaps | [Orbit.resonant_entropy](../checks/SpineOrbit.lean#L23922) | Entropy gain tends to relative entropy to the dephased input. | Gibbs populations, repeated gaps allowed. |
| Repeated contacts | [Orbit.contact_gap](../checks/SpineOrbit.lean#L23441) | Two amplitudes sharing the same auxiliary transition preserve the signed system gap. | Conservation of additive energy. |
| Repeated contacts | [Orbit.contact_sector](../checks/SpineOrbit.lean#L23446) | Each output entry depends only on inputs with the same signed gap. | Auxiliary prepared diagonally. |
| Repeated contacts | [Orbit.isolated_step](../checks/SpineOrbit.lean#L23462) | An isolated entry is multiplied by one complex amplitude. | Only one ordered pair realizes its gap. |
| Repeated contacts | [Orbit.survival_bound](../checks/SpineOrbit.lean#L23476) | The amplitude magnitude is at most the arithmetic mean of the two stay probabilities. | Finite Gibbs auxiliary. |
| Repeated contacts | [Orbit.stay_bound](../checks/SpineOrbit.lean#L23486) | Each stay probability is at most one. | Normalized transition probabilities. |
| Repeated contacts | [Orbit.stay_strict](../checks/SpineOrbit.lean#L23490) | Each site has a positive probability to leave. | Connected transitions with at least two sites. |
| Repeated contacts | [Orbit.isolated_power](../checks/SpineOrbit.lean#L23523) | The isolated coherence after n contacts equals its initial value times the nth power of the amplitude. | Fresh identical inputs. |
| Repeated contacts | [Orbit.isolated_decay](../checks/SpineOrbit.lean#L23531) | An isolated off-diagonal entry tends to zero. | Connected transitions. |
| Repeated contacts | [Orbit.contact_populations](../checks/SpineOrbit.lean#L23541) | Populations follow the transition matrix even for a coherent input. | Distinct energies. |
| Repeated contacts | [Orbit.contact_equilibrium](../checks/SpineOrbit.lean#L23551) | The Gibbs diagonal is invariant at every contact. | Distinct energies and initial Gibbs populations. |
| Repeated contacts | [Orbit.fresh_dephase](../checks/SpineOrbit.lean#L23563) | Repeated contacts converge entrywise to energy dephasing. | Connected transitions, distinct levels, unique nonzero signed gaps and Gibbs populations. |
| Repeated contacts | [Orbit.contact_kraus](../checks/SpineOrbit.lean#L23580) | The reduced dynamics have an explicit operator sum. | Blocks of the joint unitary weighted by auxiliary probabilities. |
| Repeated contacts | [Orbit.contact_positive](../checks/SpineOrbit.lean#L23592) | The reduced map preserves positive semidefiniteness. | Finite thermal auxiliary. |
| Repeated contacts | [Orbit.fresh_entropy](../checks/SpineOrbit.lean#L23612) | Entropy gain tends to relative entropy with respect to the energy-dephased input. | Same hypotheses as the dephasing limit. |
| Repeated contacts | [Orbit.fresh_neutral](../checks/SpineOrbit.lean#L23625) | System mean energy is unchanged at every contact. | Distinct energies and Gibbs populations, coherence allowed. |
| Reversible contacts | [Orbit.micro_column](../checks/SpineOrbit.lean#L23277) | Squared amplitudes from each joint input sum to one. | Finite unitary gate. |
| Reversible contacts | [Orbit.micro_nonneg](../checks/SpineOrbit.lean#L23290) | Each reduced transition probability is nonnegative. | Gibbs auxiliary. |
| Reversible contacts | [Orbit.micro_normal](../checks/SpineOrbit.lean#L23294) | The reduced probabilities sum to one for each input. | Sum over discarded auxiliary outputs. |
| Reversible contacts | [Orbit.micro_pair](../checks/SpineOrbit.lean#L23303) | Joint thermal weights times transition probabilities agree under reversal. | Reciprocity and additive energy conservation on nonzero amplitudes. |
| Reversible contacts | [Orbit.micro_balance](../checks/SpineOrbit.lean#L23313) | Summing over auxiliary levels gives system detailed balance. | Common inverse temperature. |
| Reversible contacts | [Orbit.micro_edge](../checks/SpineOrbit.lean#L23321) | A nonzero joint amplitude gives a positive reduced transition. | Finite Gibbs auxiliary. |
| Reversible contacts | [Orbit.micro_spectrum](../checks/SpineOrbit.lean#L23354) | All fits to observed log ratios have the same scaled differences as the interaction spectrum. | Connected system transitions. |
| Reversible contacts | [Orbit.micro_contacts](../checks/SpineOrbit.lean#L23362) | The separate balanced contact schedule recovers the system energy partition. | Connected support, nonzero inverse temperature. |
| Reversible contacts | [Orbit.micro_fit](../checks/SpineOrbit.lean#L23372) | The scaled system spectrum fits all bidirectional log ratios. | Connected support. |
| Reversible contacts | [Orbit.micro_diagonal](../checks/SpineOrbit.lean#L23384) | The reduced output populations for diagonal inputs agree with the transition matrix. | Gibbs auxiliary, joint matrix elements summed over auxiliary outcomes. |
| Reversible contacts | [Orbit.identical_rates](../checks/SpineOrbit.lean#L23411) | Controlled flip and swap have the same uniform transition matrix. | Two bits, flat energies, uniform auxiliary. |
| Reversible contacts | [Orbit.different_coherence](../checks/SpineOrbit.lean#L23417) | Controlled flip averages opposite coherences and swap removes them. | Same two gates on a general input matrix. |
| Reversible contacts | [Orbit.coherence_witness](../checks/SpineOrbit.lean#L23424) | The off-diagonal entry is one half versus zero for the same pure input. | Uniform superposition. |
| Rate selection | [Orbit.rate_support](../checks/SpineOrbit.lean#L23126) | Every population is positive. | Normalized law with detailed balance on a connected graph of bidirectional rates. |
| Rate selection | [Orbit.rate_gap](../checks/SpineOrbit.lean#L23142) | The scaled level difference is the log reverse-to-forward rate ratio. | Both rates positive. |
| Rate selection | [Orbit.rate_unique](../checks/SpineOrbit.lean#L23149) | Every fit to edge ratios gives the same differences on all pairs. | Connected bidirectional support. |
| Rate selection | [Orbit.rate_classes](../checks/SpineOrbit.lean#L23161) | Equal scaled levels coincide with equal populations. | Positive populations from the rate network. |
| Rate selection | [Orbit.rate_contacts](../checks/SpineOrbit.lean#L23168) | A balanced contact schedule dephases exactly between unequal populations. | Any fit to the edge ratios, using its gap schedule. |
| Rate selection | [Orbit.rate_prob](../checks/SpineOrbit.lean#L23180) | Negative log populations reproduce the law at unit inverse temperature. | Connected detailed balance. |
| Rate selection | [Orbit.rate_reference](../checks/SpineOrbit.lean#L23188) | The resulting Gibbs reference is the diagonal of the measured state. | Rates balanced against its diagonal in the chosen basis. |
| Rate selection | [Orbit.reference_split](../checks/SpineOrbit.lean#L23199) | Relative entropy to a diagonal Gibbs state splits into coherence and a diagonal mismatch. | Finite Gibbs reference, arbitrary input. |
| Rate selection | [Orbit.rate_minimum](../checks/SpineOrbit.lean#L23210) | The diagonal of the input uniquely minimizes relative entropy as a reference state. | Among diagonal Gibbs states, with connected balanced rates. |
| Rate selection | [Orbit.rate_threshold](../checks/SpineOrbit.lean#L23222) | Some diagonal Gibbs comparison detects an excess exactly when the gain exceeds the initial coherence. | Positive initial populations from detailed balance. |
| Rate selection | [Orbit.rate_interval](../checks/SpineOrbit.lean#L23234) | The interval budget uses the initial coherence and gate contributions at the recovered levels. | Rates balanced against interval starting populations. |
| Rate selection | [Orbit.rate_transition](../checks/SpineOrbit.lean#L23248) | Gain above that threshold requires an active coupling between unequal initial populations. | A positive signed term inside the interval, without a sufficiency claim. |
| Gate energy | [Orbit.readout_neutral](../checks/SpineOrbit.lean#L22968) | Pinching preserves mean energy. | Hamiltonian diagonal in the measurement basis. |
| Gate energy | [Orbit.gate_change](../checks/SpineOrbit.lean#L22977) | The gate commutator gives the energy change of one complete step. | Fixed diagonal Hamiltonian. |
| Gate energy | [Orbit.gate_total](../checks/SpineOrbit.lean#L22987) | Summed gate contributions telescope to the endpoint energy difference. | Same spectrum throughout. |
| Gate energy | [Orbit.gate_expansion](../checks/SpineOrbit.lean#L22996) | Each gate contribution splits into terms weighted by energy differences. | Terms are signed and depend on the incoming density matrix. |
| Gate energy | [Orbit.gate_witness](../checks/SpineOrbit.lean#L23006) | Positive scaled sum requires a positive term coupling unequal levels. | Any finite set of steps. |
| Gate energy | [Orbit.gate_resource](../checks/SpineOrbit.lean#L23025) | Gain plus final relative entropy equals scaled gate energy plus initial relative entropy. | Any initial state, finite Gibbs reference. |
| Gate energy | [Orbit.gate_needed](../checks/SpineOrbit.lean#L23031) | Gain beyond the initial relative entropy requires an active unequal-level coupling. | From the initial cut. |
| Gate energy | [Orbit.degenerate_budget](../checks/SpineOrbit.lean#L23038) | Mixing only within energy levels caps gain by initial relative entropy. | Degenerate subspaces may have arbitrary finite dimension. |
| Gate energy | [Orbit.gate_bank](../checks/SpineOrbit.lean#L23048) | The gate balance divides cumulative gain into earlier gain and interval bank information. | Prepared control bank. |
| Gate energy | [Orbit.bank_gate_needed](../checks/SpineOrbit.lean#L23056) | Interval bank information above the initial budget implies a coupling before the endpoint. | Comparison with the preparation at zero. |
| Gate energy | [Orbit.gate_interval](../checks/SpineOrbit.lean#L23066) | Only gates inside the interval and the endpoint relative entropies enter the balance. | Fixed Gibbs reference, arbitrary input. |
| Gate energy | [Orbit.gate_work_field](../checks/SpineOrbit.lean#L23078) | The field equation is equivalent to corrected interval balances for the gate contributions. | Existing geometry in dimension at least three. |
| Gate energy | [Orbit.interval_gate_needed](../checks/SpineOrbit.lean#L23098) | An excess over the interval starting budget requires a positive unequal-level term inside the interval. | Necessary condition, signed terms may cancel. |
| Energy return | [Orbit.gain_order](../checks/SpineOrbit.lean#L22840) | Cumulative entropy gain is monotone. | Unitary evolution and pinching. |
| Energy return | [Orbit.gain_floor](../checks/SpineOrbit.lean#L22844) | Cumulative gain is nonnegative. | Starts at cut zero. |
| Energy return | [Orbit.gibbs_distance](../checks/SpineOrbit.lean#L22849) | Relative entropy vanishes exactly at the reference state. | Finite Gibbs reference. |
| Energy return | [Orbit.thermal_account](../checks/SpineOrbit.lean#L22855) | Scaled mean energy change equals cumulative gain plus relative entropy. | Gibbs preparation for the fixed spectrum. |
| Energy return | [Orbit.thermal_return](../checks/SpineOrbit.lean#L22860) | Nonpositive scaled energy change is equivalent to return of the measured state. | Finite Gibbs start. |
| Energy return | [Orbit.thermal_flat](../checks/SpineOrbit.lean#L22870) | Every earlier cut has zero gain on return. | Nonpositive scaled endpoint energy change. |
| Energy return | [Orbit.thermal_no_cross](../checks/SpineOrbit.lean#L22876) | Before each intervening pinch, cross-block matrix entries vanish. | Same return condition. |
| Energy return | [Orbit.thermal_strict_price](../checks/SpineOrbit.lean#L22888) | Positive gain costs strictly more in scaled energy than the gain. | Gibbs preparation. |
| Energy return | [Orbit.thermal_bank_account](../checks/SpineOrbit.lean#L22900) | Interval bank information plus earlier gain and endpoint relative entropy equals scaled energy change. | Gibbs start at cut zero, any pencil interval. |
| Energy return | [Orbit.thermal_bank_price](../checks/SpineOrbit.lean#L22908) | Positive interval bank information is strictly below scaled energy change from preparation. | Fixed preparation spectrum. |
| Energy return | [Orbit.thermal_bank_return](../checks/SpineOrbit.lean#L22918) | No interval bank information survives an energy return at its endpoint. | Gibbs start and nonpositive scaled energy change. |
| Energy return | [Orbit.thermal_correction_bound](../checks/SpineOrbit.lean#L22928) | Scaled area plus earlier gain less scaled energy change bounds the total correction below. | Balanced horizon in a null direction. |
| Energy return | [Orbit.thermal_field_account](../checks/SpineOrbit.lean#L22940) | Einstein’s equation is equivalent to the corrected energy balance in every null direction. | Existing measurer field in dimension at least three, Gibbs preparations and prepared banks. |
| Initial rank | [Orbit.occupied_full](../checks/SpineOrbit.lean#L22695) | Every eigenvalue contributes to the initial rank. | Positive definite input. |
| Initial rank | [Orbit.support_exp](../checks/SpineOrbit.lean#L22702) | Effective outcome count is bounded by the number of positive outcomes. | Finite probability distribution. |
| Initial rank | [Orbit.dimension_price](../checks/SpineOrbit.lean#L22718) | Initial rank times exp of entropy gain fits in the system dimension. | Zero cumulative difference between record entropy and gain. |
| Initial rank | [Orbit.faithful_zero](../checks/SpineOrbit.lean#L22727) | Exact cumulative accounting forces zero entropy gain. | Full rank from the initial cut. |
| Initial rank | [Orbit.faithful_shortfall](../checks/SpineOrbit.lean#L22739) | Entropy gain is strictly below positive registered information. | Full rank, interval starts at zero. |
| Initial rank | [Orbit.thermal_shortfall](../checks/SpineOrbit.lean#L22749) | Inverse temperature times energy change less relative entropy falls strictly below positive registration. | Finite Gibbs input from cut zero. |
| Initial rank | [Orbit.pencil_gain](../checks/SpineOrbit.lean#L22761) | Cumulative gain splits into earlier and interval gains. | Same history at both cuts. |
| Initial rank | [Orbit.area_dimension](../checks/SpineOrbit.lean#L22768) | Earlier entropy gain and scaled area change share a dimension bound. | Entropy–area law and zero cumulative difference at the endpoint. |
| Initial rank | [Orbit.pencil_unpaid_zero](../checks/SpineOrbit.lean#L22777) | Exact registration forces zero cumulative difference. | Null direction, start at zero. |
| Initial rank | [Orbit.faithful_area](../checks/SpineOrbit.lean#L22783) | Area change vanishes under exact cumulative accounting. | Full rank and entropy–area law. |
| Initial rank | [Orbit.faithful_bank_gap](../checks/SpineOrbit.lean#L22795) | Final bank mutual information falls strictly below scaled area change. | Full rank, positive area change, balanced horizon, start at zero. |
| Initial rank | [Orbit.thermal_area_correction](../checks/SpineOrbit.lean#L22811) | Registration deficit plus crossing excess is positive. | Same hypotheses as the bank gap. |
| Initial rank | [Orbit.einstein_thermal_gap](../checks/SpineOrbit.lean#L22818) | Einstein’s equation implies a strict bank gap for a Gibbs preparation. | Existing measurer field in dimension at least three, positive area change from cut zero. |
| Mixed preparations | [Orbit.mixed_branch_product](../checks/SpineOrbit.lean#L22506) | The system state factors through the evolved eigenstate and outcome columns. | Finite initial density matrix with a chosen orthonormal eigenbasis. |
| Mixed preparations | [Orbit.component_input](../checks/SpineOrbit.lean#L22540) | The first marginal of the Gram diagonal is the initial eigenvalue distribution. | Zero-weight components are included. |
| Mixed preparations | [Orbit.component_output](../checks/SpineOrbit.lean#L22550) | The second marginal is the law of the complete outcome word. | Arbitrary prescribed intervening unitary gates. |
| Mixed preparations | [Orbit.mixed_relative](../checks/SpineOrbit.lean#L22575) | Unpaid word entropy equals classical mutual information plus the relative entropy of the Gram matrix to its diagonal. | The two contributions use the chosen spectral representation. |
| Mixed preparations | [Orbit.mixed_exact](../checks/SpineOrbit.lean#L22587) | Unpaid entropy vanishes iff spectral labels and words are independent and distinct joint columns are orthogonal. | From the start of the history. |
| Mixed preparations | [Orbit.mixed_capacity](../checks/SpineOrbit.lean#L22596) | Positive eigenvalue count times supported word count cannot exceed system dimension at zero unpaid entropy. | Necessary condition. Multiplicities count. |
| Mixed preparations | [Orbit.mixed_registration](../checks/SpineOrbit.lean#L22633) | Tight registration requires and suffices for independence, orthogonality and zero memory prediction loss. | Interval begins at the initial cut. |
| Mixed preparations | [Orbit.mixed_shortfall](../checks/SpineOrbit.lean#L22640) | Violation of the product bound forces strictly less entropy gain than registered information. | Any recorder in the model, starting at cut zero. |
| Mixed preparations | [Orbit.mixed_bank_field](../checks/SpineOrbit.lean#L22672) | The register correlation area test extends to mixed inputs meeting the endpoint and memory conditions. | Reversible emitters, matching energy classes and supplied geometry. |
| Branch overlaps | [Orbit.branch_product](../checks/SpineOrbit.lean#L22302) | The system state equals the matrix of unnormalized branch vectors times its adjoint. | Pure initial density matrix and arbitrary prescribed unitaries. |
| Branch overlaps | [Orbit.gram_diagonal](../checks/SpineOrbit.lean#L22318) | The branch Gram matrix has the complete word law on its diagonal. | Zero-probability words are retained as zero columns. |
| Branch overlaps | [Orbit.gram_entropy](../checks/SpineOrbit.lean#L22331) | The system and branch Gram matrix have equal von Neumann entropy. | Finite-dimensional pure-input history. |
| Branch overlaps | [Orbit.gram_relative](../checks/SpineOrbit.lean#L22358) | Word entropy minus system entropy gain is the relative entropy of the Gram matrix to its diagonal. | From the start of the history. |
| Branch overlaps | [Orbit.gram_exact](../checks/SpineOrbit.lean#L22367) | Word entropy equals system entropy gain exactly when distinct branch vectors are orthogonal. | Pure input. No fixed-basis restriction on intervening gates. |
| Branch overlaps | [Orbit.word_capacity](../checks/SpineOrbit.lean#L22379) | Orthogonal branches allow at most as many positive-probability words as system dimensions. | Counts full outcome sequences. |
| Branch overlaps | [Orbit.branch_saturation](../checks/SpineOrbit.lean#L22400) | Registration from the start is tight iff the branches are orthogonal and each memory prediction loss vanishes. | Pure input with finite recorder. |
| Branch overlaps | [Orbit.capacity_shortfall](../checks/SpineOrbit.lean#L22407) | More supported words than system dimensions forces strict registration shortfall. | From the initial cut and for every recorder in the model. |
| Branch overlaps | [Orbit.branch_bank_field](../checks/SpineOrbit.lean#L22443) | The register correlation area criterion holds with pure input, orthogonal endpoint branches, zero prediction losses and reversible emitters. | Assumes matching energy classes and the existing geometry. |
| Registration equality | [Orbit.ledger_parts](../checks/SpineOrbit.lean#L22134) | The registration shortfall splits into growth of unpaid word entropy and a sum of prediction losses. | Arbitrary quantum cut record and ordered endpoints. |
| Registration equality | [Orbit.unpaid_mono](../checks/SpineOrbit.lean#L22144) | Word entropy minus cumulative system entropy gain is nondecreasing. | Uses the quantum entropy bound on every interval. |
| Registration equality | [Orbit.fresh_prediction](../checks/SpineOrbit.lean#L22120) | If the next label is independent of the preceding word, memory has zero prediction loss. | Independent initialization and the prescribed recorder updates. |
| Registration equality | [Orbit.resolved_exact](../checks/SpineOrbit.lean#L22159) | For a separating scan from the start, registration is tight iff initial entropy and every prediction loss vanish. | Identity gates, fixed basis, all basis states identified by the final word. |
| Registration equality | [Orbit.pencil_exact](../checks/SpineOrbit.lean#L22169) | Quantum entropy equals registered information iff unpaid entropy is constant across the interval and every prediction loss vanishes. | Any null direction. |
| Registration equality | [Orbit.scan_saturates](../checks/SpineOrbit.lean#L22205) | Coherent scans with decodable pasts or independent next labels saturate registration. | Square-root amplitudes and identity gates, or a scan already resolved at the start. |
| Registration equality | [Orbit.scan_bank_field](../checks/SpineOrbit.lean#L22226) | The register correlation area test follows for these scans with reversible emitters. | Matching energy classes and supplied horizon geometry. |
| Registration equality | [Orbit.deficits_nonneg](../checks/SpineOrbit.lean#L22246) | The registration shortfall and normalized excess crossing heat are nonnegative. | Null directions of the supplied reading. |
| Registration equality | [Orbit.bank_field_parts](../checks/SpineOrbit.lean#L22269) | The area test includes register correlations, the registration shortfall and excess crossing heat. | Uses the supplied flux. No saturation or reversible emitter hypothesis. |
| First measurement | [Orbit.branch_test](../checks/SpineOrbit.lean#L21977) | With fixed gates and projections, equality of all nonempty branch operators is equivalent to equality of the first projected state. | Unnormalized branch matrices contain probabilities and conditional states for positive-probability words. |
| First measurement | [Orbit.pulled_branches](../checks/SpineOrbit.lean#L21990) | Pulling the first projected state back through the initial unitary preserves all nonempty branches. | The initial preparation may vary. |
| First measurement | [Orbit.pulled_memory](../checks/SpineOrbit.lean#L22010) | Every fixed finite memory update rule has the same joint memory and next-label law. | The same independent memory initialization and deterministic updates. |
| First measurement | [Orbit.branch_maximum](../checks/SpineOrbit.lean#L22019) | The greatest compatible initial entropy equals that of the first projected state. | Compatibility fixes all branch operators. |
| First measurement | [Orbit.branch_unique](../checks/SpineOrbit.lean#L22074) | The pulled-back preparation uniquely attains that maximum. | Fixed initial gate and first projection. |
| First measurement | [Orbit.pulled_gain](../checks/SpineOrbit.lean#L22030) | At every positive depth the cumulative gain difference equals the original first gain. | The later gates can be arbitrary prescribed unitaries. |
| First measurement | [Orbit.pulled_unpaid](../checks/SpineOrbit.lean#L22042) | The shortfall between record entropy and quantum gain increases by the first gain. | Record probabilities are unchanged. |
| First measurement | [Orbit.pulled_contacts](../checks/SpineOrbit.lean#L22048) | Total contact mutual information differs by exactly the first contact stage contribution. | The supplied energy classes match the projections. |
| First measurement | [Orbit.branch_error](../checks/SpineOrbit.lean#L22061) | Any estimate from all nonempty branch operators incurs absolute error at least half the first gain on one preparation. | No independent information about the initial preparation. |
| Classical sector records | [Orbit.sector_law](../checks/SpineOrbit.lean#L21749) | The full word distribution is the initial diagonal distribution pushed through the sector labels. | Identity intervening gates and fixed basis. |
| Classical sector records | [Orbit.sector_state](../checks/SpineOrbit.lean#L21759) | The state after n cuts is the initial state projected into equal-word sectors. | The sector partition may change at each cut. |
| Classical sector records | [Orbit.sector_blind](../checks/SpineOrbit.lean#L21783) | Removing all initial coherence preserves the classical joint record distribution at every length. | Same sector scan. |
| Classical sector records | [Orbit.word_identifies](../checks/SpineOrbit.lean#L21791) | Equal record laws determine the diagonal when the sector words separate all basis states. | Injectivity at the observation depth. |
| Classical sector records | [Orbit.word_gain_ambiguity](../checks/SpineOrbit.lean#L21898) | Identical classical record laws and identical final states allow zero or positive entropy gain. | Initial cross-basis coherence and separating words. |
| Classical sector records | [Orbit.word_weighted](../checks/SpineOrbit.lean#L21858) | The largest summed premeasurement entropy excess over compatible histories weights each contact gain by its one-based position. | One alternative input, identity gates, energy classes matching the labels and separating words. |
| Classical sector records | [Orbit.split_word_exceeds](../checks/SpineOrbit.lean#L21883) | A single compatible alternative exceeds the sum of local quantum-view maxima on the four-state example. | Compatibility here means equality of the full classical record distribution. |
| Consistent alternatives | [Orbit.linked_output](../checks/SpineOrbit.lean#L21575) | A matching partial view fixes the post-measurement state exactly. | The observation includes every surviving within-energy matrix entry. |
| Consistent alternatives | [Orbit.linked_tail](../checks/SpineOrbit.lean#L21585) | Every premeasurement input after the first coincides with the reference history. | Same intervening gates and projections, with matching views at all cuts. |
| Consistent alternatives | [Orbit.path_maximum](../checks/SpineOrbit.lean#L21620) | The maximum summed entropy excess over one consistent path equals the first contact stage gain, or zero for an empty interval. | The first premeasurement state may vary. |
| Consistent alternatives | [Orbit.path_attains](../checks/SpineOrbit.lean#L21638) | A single path attains the sum of local maxima exactly when every later cut has no cross-energy coherence. | Fixed finite interval and matching energy classes. |
| Consistent alternatives | [Orbit.path_area](../checks/SpineOrbit.lean#L21679) | Under the area law the same test decides whether one path attains η ΔA. | The area law is assumed for this test. |
| Consistent alternatives | [Orbit.split_failure](../checks/SpineOrbit.lean#L21703) | Two binary cuts on four basis states give a strict separation between local and path maxima. | Identity intervening gates and an equal-amplitude pure input. |
| Partial register access | [Orbit.bank_view](../checks/SpineOrbit.lean#L21379) | Tracing out the earlier register gives the later joint operation on the earlier reduced output. | Independent registers, with the earlier one never revisited. |
| Partial register access | [Orbit.view_iff](../checks/SpineOrbit.lean#L21395) | Two inputs agree for the later observer precisely when the earlier reduced outputs agree. | The observer holds the system and all later controls. |
| Partial register access | [Orbit.hidden_view](../checks/SpineOrbit.lean#L21421) | After one inaccessible balanced gap schedule, equality of observations means equality of every within-energy block. | Any subsequent control bank independent of the hidden register. |
| Partial register access | [Orbit.hidden_maximum](../checks/SpineOrbit.lean#L21443) | The maximum compatible entropy equals the initial entropy plus the generated mutual information. | The dephased input attains the upper bound. |
| Partial register access | [Orbit.hidden_recovery](../checks/SpineOrbit.lean#L21464) | The partial view is injective on all input density matrices exactly when all energies coincide. | Universal input recovery after hiding a complete balanced schedule. |
| Partial register access | [Orbit.interval_split](../checks/SpineOrbit.lean#L21492) | Final mutual information separates into the contribution of the earlier interval and the correlation accessible in the later interval. | Split at any cut between fixed endpoints. |
| Partial register access | [Orbit.cut_maximum](../checks/SpineOrbit.lean#L21523) | The sum of contact mutual informations maximizes the sum of compatible local entropy increases. | Separate alternatives at each cut, with no trajectory constraint. |
| Partial register access | [Orbit.maximum_field](../checks/SpineOrbit.lean#L21536) | Einstein’s equation is equivalent to η ΔA attaining the local entropy maximum on each null direction. | Matching energy classes, supplied geometry and tight flux accounting. |
| Prepared control register | [Orbit.bank_unit](../checks/SpineOrbit.lean#L21157) | A register selecting a unitary system gate in each basis state defines one joint unitary. | Finite classical control register. |
| Prepared control register | [Orbit.bank_restored](../checks/SpineOrbit.lean#L21186) | The entire register has its original reduced state after the interaction. | Initial product with the system and a diagonal register state. |
| Prepared control register | [Orbit.bank_recover](../checks/SpineOrbit.lean#L21272) | The inverse joint operation recovers the initial product state. | Requires access to both systems and their correlations. |
| Prepared control register | [Orbit.bank_list_info](../checks/SpineOrbit.lean#L21290) | For any fixed population ratio the final joint mutual information equals the sum over phase contacts. | Independent input bits prepared together. |
| Prepared control register | [Orbit.interval_size](../checks/SpineOrbit.lean#L21308) | The register dimension is two to the total number of scheduled gap contacts. | Size of this construction. No minimality claim. |
| Prepared control register | [Orbit.interval_read](../checks/SpineOrbit.lean#L21321) | One joint gate reproduces the system state after all cuts and intervening gates. | Balanced gap inputs and matching energy classes. |
| Prepared control register | [Orbit.interval_info](../checks/SpineOrbit.lean#L21331) | Final mutual information with the whole register equals the sum of contact mutual informations. | Fixed finite interval, with the system prepared at its starting cut. |
| Prepared control register | [Orbit.bank_field](../checks/SpineOrbit.lean#L21354) | The Einstein criterion uses one final system–register mutual information per null direction. | Matching energy classes, supplied geometry and tight flux accounting. |
| Contact correlations | [Orbit.gap_marginal](../checks/SpineOrbit.lean#L21006) | The system marginal equals the phase contact used in the gap schedule. | Independent diagonal two-level preparation at each contact. |
| Contact correlations | [Orbit.gap_auxiliary](../checks/SpineOrbit.lean#L21014) | The full auxiliary marginal returns unchanged. | Joint correlations may remain. |
| Contact correlations | [Orbit.gap_information](../checks/SpineOrbit.lean#L21029) | The mutual information of the outgoing pair equals the system entropy gain. | Unitary interaction and initially independent systems. |
| Contact correlations | [Orbit.gap_ledger_info](../checks/SpineOrbit.lean#L21055) | The sum of successive mutual informations equals the net entropy gain for any finite phase list. | Measured immediately after each contact, before discarding its auxiliary. |
| Contact correlations | [Orbit.gap_info_relative](../checks/SpineOrbit.lean#L21083) | The balanced gap schedule generates the relative entropy to the energy-dephased state. | Exact gap controls and fresh balanced inputs. |
| Contact correlations | [Orbit.cut_info_pos](../checks/SpineOrbit.lean#L21109) | Total generated information is positive exactly when some premeasurement state has coherence across distinct energies. | Within the specified finite interval of cuts. |
| Contact correlations | [Orbit.cut_info_bounds](../checks/SpineOrbit.lean#L21121) | Generated correlations are bounded by registered information, itself bounded by both memory accounting and flux. | The supplied horizon record and crossing flux are distinct from the phase auxiliaries. |
| Contact correlations | [Orbit.cut_info_field](../checks/SpineOrbit.lean#L21128) | The Einstein criterion uses the sum of contact mutual informations on each null direction. | Matching energy classes, supplied geometry and tight flux accounting. |
| Retaining a phase control | [Orbit.retained_sum](../checks/SpineOrbit.lean#L20836) | All phase gates on a single retained auxiliary combine by adding their coupling parameters. | Fixed diagonal energy and no intermediate mixing, trace or reset. |
| Retaining a phase control | [Orbit.retained_echo](../checks/SpineOrbit.lean#L20858) | A compensating phase restores the input for every population ratio. | Access to the original auxiliary throughout the sequence. |
| Retaining a phase control | [Orbit.retained_triple](../checks/SpineOrbit.lean#L20886) | For any three indices at least one pair retains at least half the initial coherence magnitude. | One two-level auxiliary with the given diagonal preparation. |
| Retaining a phase control | [Orbit.retained_binary](../checks/SpineOrbit.lean#L20907) | A balanced retained auxiliary realizes exact pinching for up to two energy levels. | Arbitrary multiplicities and a phase matched to the gap. |
| Retaining a phase control | [Orbit.retained_capacity](../checks/SpineOrbit.lean#L20923) | Exact energy pinching for every density matrix is possible precisely for at most two distinct energies. | Only the specified family of controlled phases. |
| Retaining a phase control | [Orbit.reuse_criterion](../checks/SpineOrbit.lean#L20950) | The balanced fresh schedule can be replaced by one retained auxiliary exactly for at most two sectors. | Equality of channels on all density matrices. |
| Retaining a phase control | [Orbit.fresh_echo_loss](../checks/SpineOrbit.lean#L20957) | Opposite phases restore the state under reuse while fresh balanced inputs erase the targeted entry. | A nonzero gap and a half turn followed by its inverse. |
| Finite gap schedule | [Orbit.gap_gate](../checks/SpineOrbit.lean#L20688) | Every controlled phase in the schedule is unitary and conserves joint energy. | Energy diagonal in the controlled basis. |
| Finite gap schedule | [Orbit.residual_floor](../checks/SpineOrbit.lean#L20655) | No single phase contact reduces the magnitude of an entry by a factor below abs(1−r)/(1+r). | Positive auxiliary population ratio r. |
| Finite gap schedule | [Orbit.residual_hit](../checks/SpineOrbit.lean#L20664) | A half turn across a level gap attains that lower bound. | Nonzero gap and exact phase control. |
| Finite gap schedule | [Orbit.gap_survives](../checks/SpineOrbit.lean#L20787) | Every nonzero entry survives any finite list of contacts at fixed unequal populations. | Fresh auxiliaries and no intervening mixing gates within the list. |
| Finite gap schedule | [Orbit.gap_rounds](../checks/SpineOrbit.lean#L20717) | After n complete rounds each unequal-energy coherence is at most its initial magnitude times the residual factor to power n. | Fixed spectrum within the rounds. |
| Finite gap schedule | [Orbit.balanced_gap](../checks/SpineOrbit.lean#L20743) | One round gives exact dephasing at equal populations. | One contact per distinct positive gap. |
| Finite gap schedule | [Orbit.gap_gain](../checks/SpineOrbit.lean#L20803) | The finite schedule recovers the entropy gain exactly. | Energy classes coincide with the horizon blocks at each step. |
| Finite gap schedule | [Orbit.finite_gap_field](../checks/SpineOrbit.lean#L20810) | Einstein’s equation is equivalent to the area law for the finite schedule. | Supplied geometry, tight accounting and matching energy classes. |
| Energy and phase | [Orbit.phase_resolve](../checks/SpineOrbit.lean#L20440) | Two phases with irrational coupling ratio distinguish any unequal real levels. | Exact phases. No uniform separation bound. |
| Energy and phase | [Orbit.phase_alias](../checks/SpineOrbit.lean#L20455) | Every rational ratio admits a nonzero level indistinguishable from zero. | Counterexample over all real levels. A particular finite spectrum may avoid it. |
| Energy and phase | [Orbit.spectral_decay](../checks/SpineOrbit.lean#L20488) | The joint factor across the two contacts contracts every unequal-energy coherence. | Positive population ratio and irrational coupling ratio. |
| Energy and phase | [Orbit.energy_limit](../checks/SpineOrbit.lean#L20567) | The limiting history dephases exactly between different energy levels. | Supplied levels, preparation, gates and independent auxiliary systems. |
| Energy and phase | [Orbit.energy_density](../checks/SpineOrbit.lean#L20573) | Every finite history of these contacts is a density matrix. | Nonnegative population ratio. |
| Energy and phase | [Orbit.energy_entropy](../checks/SpineOrbit.lean#L20596) | Entropy converges to that of any history whose blocks coincide with the energy classes. | Fixed step and finite dimension. |
| Energy and phase | [Orbit.energy_field](../checks/SpineOrbit.lean#L20628) | The Einstein criterion uses the limiting entropy from the two energy couplings. | Matching energy classes, supplied geometry and tight flux accounting. |
| Contact entropy | [Orbit.entropy_limit](../checks/SpineOrbit.lean#L20313) | Entrywise convergence of density matrices implies convergence of von Neumann entropy, including at zero eigenvalues. | Fixed finite dimension. |
| Contact entropy | [Orbit.history_density](../checks/SpineOrbit.lean#L20351) | Every finite contact history has a positive semidefinite matrix of trace one. | Nonnegative population ratio and fresh inputs. |
| Contact entropy | [Orbit.batch_gain_limit](../checks/SpineOrbit.lean#L20385) | The entropy difference between two cuts converges to the horizon entropy used in the ledger. | Positive population ratio and fixed finite cuts. |
| Contact entropy | [Orbit.batch_budget](../checks/SpineOrbit.lean#L20390) | For any positive tolerance, sufficiently large batches respect the registered information bound up to that tolerance. | Pointwise in the null direction. Memory and flux bounds use the supplied horizon history. |
| Contact entropy | [Orbit.batch_field](../checks/SpineOrbit.lean#L20400) | The Einstein equation is equivalent to convergence of the batch entropy gain to η times area change. | Horizon geometry, d ≥ 3 and both flux ledger equalities supplied. |
| Biased phase contacts | [Orbit.control_unit](../checks/SpineOrbit.lean#L20165) | A phase conditioned on the upper auxiliary level gives a unitary joint operation. | Unit modulus phases. |
| Biased phase contacts | [Orbit.control_energy](../checks/SpineOrbit.lean#L20173) | The operation commutes with the total energy for every auxiliary gap. | System energy diagonal in the controlled basis. |
| Biased phase contacts | [Orbit.phase_contacts](../checks/SpineOrbit.lean#L20208) | Each entry is multiplied by the nth power of its single-contact factor. | Fresh product preparation for each contact. |
| Biased phase contacts | [Orbit.empty_contact](../checks/SpineOrbit.lean#L20214) | A permanently empty upper level leaves every matrix unchanged. | Population ratio zero. |
| Biased phase contacts | [Orbit.finite_survival](../checks/SpineOrbit.lean#L20238) | Every nonzero entry survives any finite batch. | The upper population is strictly smaller than the lower one. |
| Biased phase contacts | [Orbit.contact_dephase](../checks/SpineOrbit.lean#L20219) | Each entry tends to the corresponding block projection entry even for converging inputs. | Positive ratio and phases separating the prescribed blocks. |
| Biased phase contacts | [Orbit.contact_history_limit](../checks/SpineOrbit.lean#L20258) | Repeated contacts converge entrywise to the full phase orbit through intervening unitaries. | Fixed finite history length. The number of contacts per cut tends to infinity. |
| Biased phase contacts | [Orbit.contact_state_limit](../checks/SpineOrbit.lean#L20284) | The limiting entries are those of the measurement history used in the entropy ledger. | The cuts are supplied. See the contact entropy results for convergence. |
| Reversible thermal contacts | [Orbit.exchange_unit](../checks/SpineOrbit.lean#L20023) | The joint exchange is unitary at every contact angle. | Finite system and a two-level auxiliary system. |
| Reversible thermal contacts | [Orbit.port_energy](../checks/SpineOrbit.lean#L20130) | Both excitation channels commute with total energy. | Equal excitation gaps matched to the auxiliary gap. |
| Reversible thermal contacts | [Orbit.bath_return](../checks/SpineOrbit.lean#L20099) | At zero angle the reduced state equals the input. | Auxiliary population ratio r ≥ 0. |
| Reversible thermal contacts | [Orbit.read_response](../checks/SpineOrbit.lean#L20066) | The first derivative vanishes. The second derivative is the paired generator divided by 1 + r. | Product preparation and partial trace. The derivative is with respect to angle. |
| Reversible thermal contacts | [Orbit.contact_selection](../checks/SpineOrbit.lean#L20147) | Four weighted second derivatives recover the competing ports generator. | The couplings, populations and weights are supplied. |
| Relaxation and export | [Orbit.ground_relaxes](../checks/SpineOrbit.lean#L19808) | The ground entry relaxes exponentially to its stationary value. | For any density path satisfying the three-level equation on the nonnegative half-line. |
| Relaxation and export | [Orbit.port_relaxes](../checks/SpineOrbit.lean#L19832) | Every matrix entry converges, including the initially coherent entries. | Conditional on a solution. No independent existence theorem for arbitrary initial states. |
| Relaxation and export | [Orbit.port_capture](../checks/SpineOrbit.lean#L19886) | Starting at or below half, a strict majority occurs somewhere exactly in the stationary phase window. | Fixed phase and reservoir parameters. |
| Relaxation and export | [Orbit.export_law](../checks/SpineOrbit.lean#L19919) | Stationary entropy export in nats per parameter equals (5p₀ − 2) ln 3. | Equal excitation gaps, doubled generator and fixed thermal rate ratios. |
| Relaxation and export | [Orbit.fill_run](../checks/SpineOrbit.lean#L19965) | An explicit density path from the equal mixture of the two excited levels satisfies the generator equation. | Ground population starts at zero. |
| Relaxation and export | [Orbit.selection_export](../checks/SpineOrbit.lean#L19989) | The phase test, actual crossing on the constructed path and stationary export above (ln 3)/2 are equivalent. | Export is a stationary rate. It does not measure total preparation heat. |
| Collective bath selection | [Orbit.collective_balance](../checks/SpineOrbit.lean#L19559) | A collective jump and its adjoint cancel on the Gibbs state for arbitrary complex path amplitudes. | One common energy gap per jump and the matching Boltzmann ratio. |
| Collective bath selection | [Orbit.bath_residual](../checks/SpineOrbit.lean#L19574) | At the reference Gibbs state the remaining generator consists of a commutator and reverse-rate mismatches. | A mismatch may cancel against another contribution. |
| Collective bath selection | [Orbit.bath_selection](../checks/SpineOrbit.lean#L19604) | Every unique stationary state is the same Gibbs state as path phases vary. | All baths balance at one temperature, the Hamiltonian preserves that state and uniqueness is assumed. |
| Collective bath selection | [Orbit.interference_port](../checks/SpineOrbit.lean#L19724) | Two equal paths with opposite phase factors give a jump amplitude of 1−z. | The lower-temperature coupling changes through interference. |
| Collective bath selection | [Orbit.port_steady](../checks/SpineOrbit.lean#L19673) | The explicit three-level population law solves the two-reservoir stationary equation. | Doubled dissipators with fixed reverse ratios 3/4 and 1/4. |
| Collective bath selection | [Orbit.port_unique](../checks/SpineOrbit.lean#L19680) | The full density matrix is uniquely determined by stationarity. | No convergence rate or preparation protocol follows. |
| Collective bath selection | [Orbit.port_window](../checks/SpineOrbit.lean#L19731) | With relative factor z² of unit modulus the ground population exceeds one half exactly when the squared imaginary part of z exceeds one quarter. | Ground population in three levels. No multipartite witness. |
| Collective bath selection | [Orbit.current_selection](../checks/SpineOrbit.lean#L19766) | The same selection threshold is equivalent to warmer-port excitation current above one quarter. | One excited level, in the doubled generator normalization. |
| Thermal overlap | [Orbit.overlap_sum](../checks/SpineOrbit.lean#L19326) | The trace overlap with a fixed target is a weighted sum of thermal occupations. | For a pure target this is its projection probability. |
| Thermal overlap | [Orbit.overlap_shift](../checks/SpineOrbit.lean#L19355) | Reweighting each configuration by its distance from the threshold converts the sign test to one for a single level. | Threshold at least one half with a strict hit. Energy offsets change, slopes stay fixed. |
| Thermal overlap | [Orbit.overlap_window](../checks/SpineOrbit.lean#L19418) | One strict hit bracketed by misses gives exactly one winning interval and two crossings, with slopes on both sides of the dominant level. | Finite common eigenbasis, fixed target, affine energies, fixed positive inverse temperature. |
| Thermal overlap | [Orbit.overlap_dominant](../checks/SpineOrbit.lean#L19458) | A strict hit above one half requires a common dominant level of the target and thermal state. | The product of their excesses over equal splitting bounds the overlap excess. |
| Thermal overlap | [Orbit.overlap_energy_gap](../checks/SpineOrbit.lean#L19474) | Every rival has dimensionless energy gap at least the log odds of the observed overlap. | Pointwise Gibbs test for overlap above one half. |
| Thermal selection | [Orbit.competition_iff](../checks/SpineOrbit.lean#L19125) | A target beats some samples on both sides exactly when competing energy slopes straddle its slope. | Finite Gibbs family with affine energies, positive inverse temperature and unrestricted real parameter. |
| Thermal selection | [Orbit.target_between](../checks/SpineOrbit.lean#L19154) | Two threshold hits force a strict hit everywhere between them when a lower slope is present. | A fixed target configuration and a positive threshold. |
| Thermal selection | [Orbit.target_window](../checks/SpineOrbit.lean#L19187) | A strict hit between two strict misses yields exactly two crossings and one open interval above threshold. | Equilibrium weights and affine energies in the chosen control coordinate. |
| Thermal selection | [Orbit.relative_pair](../checks/SpineOrbit.lean#L19234) | The two global orientations of a full relative pattern have equal weight and exhaust its probability. | All signs compared to the same reference. |
| Thermal selection | [Orbit.comparison_ceiling](../checks/SpineOrbit.lean#L19269) | A single absolute orientation has probability at most one half. | Energy depends only on comparisons, with at least one sign. |
| Thermal selection | [Orbit.pattern_window](../checks/SpineOrbit.lean#L19297) | A relative sign pattern clearing one half between two misses has exactly one winning interval. | A probability statement for classical patterns. No quantum entanglement certificate. |
| Observer records | [Orbit.observer_prices](../checks/SpineOrbit.lean#L18973) | Two ideal clearing thresholds account for the original digit and its observer copy. | Independent seed retained throughout. The probe is unavailable for reset. |
| Observer records | [Orbit.observer_binary](../checks/SpineOrbit.lean#L19023) | The record entropy conditional on the seed is the fraction of revealing settings times input entropy. | Binary input, finite deterministic readout for each setting. |
| Observer records | [Orbit.observer_total](../checks/SpineOrbit.lean#L19013) | The sum of both threshold changes is independent of the observer at every drive and depth. | Calibrated by subtracting the undriven baseline. |
| Observer records | [Orbit.observer_obstruction](../checks/SpineOrbit.lean#L19047) | For a visible direction, the original register alone gives the full limiting response exactly when no positive-weight setting distinguishes the outcomes. | Same observer rule and seed law across modes. |
| Observer records | [Orbit.observer_field](../checks/SpineOrbit.lean#L19067) | Counting both registers recovers the conditional equivalence between the area test and Einstein equation. | Supplied horizon field, temperature matching, calibration and null flux. |
| Conditional coherence | [Orbit.packet_probe](../checks/SpineOrbit.lean#L18891) | The probe has zero entropy and equal nonzero matrix entries across all word labels. | One basis state per possible word. |
| Conditional coherence | [Orbit.packet_control](../checks/SpineOrbit.lean#L18905) | The joint output is the word-controlled phase operation on the probe with the classical view retained. | Arbitrary finite joint law. Blocks carry their observation probabilities. |
| Conditional coherence | [Orbit.packet_entropy](../checks/SpineOrbit.lean#L18797) | The joint output entropy equals the Shannon entropy of the word and view. | Full set of word labels. |
| Conditional coherence | [Orbit.packet_pinched](../checks/SpineOrbit.lean#L18825) | Removing residual coherence gives the uniform diagonal probe times the original view marginal. | No ensemble symmetry required. |
| Conditional coherence | [Orbit.packet_complete](../checks/SpineOrbit.lean#L18852) | The output has no residual coherence exactly when the word is uniform and independent of the view. | Specified coherent probe with all labels represented. |
| Conditional coherence | [Orbit.packet_reset](../checks/SpineOrbit.lean#L18871) | The ideal clearing threshold equals kT times q ln 2 less the remaining entropy gain from dephasing, in nats. | Only the specified classical view is kept. |
| Conditional coherence | [Orbit.packet_witness](../checks/SpineOrbit.lean#L18919) | A strictly positive remaining entropy gain is equivalent to an off-diagonal entry within some observation block. | Blocks of zero probability cannot witness it. |
| Joint oscillator preparation | [Orbit.turn_group](../checks/SpineOrbit.lean#L18517) | Reversing any selected set of components is an involution preserving all observed comparisons. | Unanchored sign network. |
| Joint oscillator preparation | [Orbit.turn_word](../checks/SpineOrbit.lean#L18538) | Hidden component reversals implement every bit mask on the relative signs. | One sampled site per hidden component and a separate reference. |
| Joint oscillator preparation | [Orbit.joint_uniform](../checks/SpineOrbit.lean#L18551) | The entire relative sign word is uniform and independent of the comparison record. | Preparation invariant under every selected component reversal. |
| Joint oscillator preparation | [Orbit.word_switch](../checks/SpineOrbit.lean#L18614) | Each word selects a reversible energy-preserving diagonal unitary. | Chosen binary label for each energy basis state. |
| Joint oscillator preparation | [Orbit.word_average](../checks/SpineOrbit.lean#L18658) | A single uniform word gives exactly the pinching channel for the labels. | Binary phase coupling. |
| Joint oscillator preparation | [Orbit.component_channel](../checks/SpineOrbit.lean#L18677) | The same ensemble yields sector dephasing and a q-bit conditional clearing threshold. | Reset retains the comparison record. |
| Joint oscillator preparation | [Orbit.component_design](../checks/SpineOrbit.lean#L18703) | Distinct labels achieve full pinching on up to 2^q basis states. | The labels are design choices. |
| Joint oscillator preparation | [Orbit.thermal_components](../checks/SpineOrbit.lean#L18734) | Equilibrium weights derived from comparison energy yield full dephasing and the q-bit reset threshold. | Finite Gibbs ensemble and separate hidden components. |
| Energy and phase | [Orbit.switch_diagonal](../checks/SpineOrbit.lean#L18327) | Commuting with a simple energy observable forces the switch to be diagonal in its energy basis. | Distinct energies. |
| Energy and phase | [Orbit.switch_relative](../checks/SpineOrbit.lean#L18338) | Every pair of switch phases agrees or differs by a sign. | Squaring the switch gives a scalar operator. |
| Energy and phase | [Orbit.switch_sectors](../checks/SpineOrbit.lean#L18361) | The equal mixture of the switch and identity pinches into at most two sectors. | A sector may contain many states. |
| Energy and phase | [Orbit.qubit_switch](../checks/SpineOrbit.lean#L18385) | Any observable nontrivial switch acts as the specified qubit phase reversal. | Simple energy spectrum, unitary, energy conservation and a common phase on squaring. |
| Energy and phase | [Orbit.switch_reads_entry](../checks/SpineOrbit.lean#L18416) | A coherence survives precisely when every applied switch assigns both levels the same phase, assuming a nonzero initial entry. | Each averaging operation uses equal weights. |
| Energy and phase | [Orbit.switch_capacity](../checks/SpineOrbit.lean#L18445) | Full energy dephasing is achievable with q binary averages exactly when the number of levels is at most 2^q. | Nonempty finite simple spectrum. Switches may be designed freely within the stated class. |
| Energy and phase | [Orbit.energy_reply](../checks/SpineOrbit.lean#L18478) | A symmetric hidden input gives exact qubit dephasing for every nontrivial switch in this class and a one-bit clearing threshold. | A single disconnected voting input, component symmetry and identity on the other branch. |
| Hidden response | [Orbit.single_reply](../checks/SpineOrbit.lean#L18282) | A disconnected sole input under component symmetry gives an independent fair switch bit, exact dephasing and a one-bit clearing threshold. | The preparation must preserve probability under that component reversal. |
| Hidden response | [Orbit.symmetric_reply](../checks/SpineOrbit.lean#L18259) | A probability-preserving involution fixing the view and reversing the bit makes the bit independent of the view. | Exact symmetry and finite spaces. |
| Hidden response | [Orbit.response_reset](../checks/SpineOrbit.lean#L18176) | Zero heat suffices to clear the switch bit given the comparison record exactly when all voting inputs connect to the target. | Full support on sign configurations, no self input, ideal entropy budget. |
| Hidden response | [Orbit.response_correct](../checks/SpineOrbit.lean#L18185) | The same paths provide a phase correction for every qubit state. | A switch applies a specified phase reversal. |
| Hidden response | [Orbit.hidden_dephase](../checks/SpineOrbit.lean#L18199) | A hidden flip supplies two responses with identical comparisons. Equal weights give exact dephasing under any comparison-based phase correction. | A chosen pair, with reset threshold kT times its binary entropy for any weights. |
| Hidden response | [Orbit.response_coherence](../checks/SpineOrbit.lean#L18229) | The off-diagonal entry is multiplied by the probability of staying minus the probability of switching. | Average over the unresolved response. |
| Hidden response | [Orbit.response_symmetry](../checks/SpineOrbit.lean#L18236) | Complete dephasing of a coherent input requires and suffices for equal branch weights. | Binary phase coupling and nonzero input coherence. |
| Response and geometry | [Orbit.response_geometry](../checks/SpineOrbit.lean#L18129) | A decision is determined exactly when comparison paths connect the target to every input. | Unanchored sign comparisons, known majority rule without self input. |
| Response and geometry | [Orbit.hidden_switch](../checks/SpineOrbit.lean#L18088) | A reversible component flip can preserve every observed comparison and the target sign while changing its decision. | Some input lies outside the target component. Existence for a prepared configuration. |
| Response and geometry | [Orbit.area_boundary](../checks/SpineOrbit.lean#L17998) | The integrated signed null reading equals an endpoint term minus a squared velocity integral with common factor 2c. | Conformal chart coordinate and normalized ray. |
| Response and geometry | [Orbit.return_area](../checks/SpineOrbit.lean#L18027) | A moving return to equal scale and velocity has strictly negative integrated signed null reading. | Positive normalization and nonzero velocity somewhere. |
| Response and geometry | [Orbit.challenge_return](../checks/SpineOrbit.lean#L18039) | An isolated opposing input selects the returning pulse branch. | At least two inputs and a specified smooth implementation. |
| Response and geometry | [Orbit.challenge_gap](../checks/SpineOrbit.lean#L18055) | The currents return with zero net drive work, negative integrated signed area and positive integrated limiting information. | Active array, moving start, positive scales and supplied gate history. |
| Competitive probing | [Orbit.challenge_single](../checks/SpineOrbit.lean#L17862) | An isolated opposing sign cannot switch a target with at least two inputs. | Strict majority, tie stays. |
| Competitive probing | [Orbit.challenge_pivot](../checks/SpineOrbit.lean#L17870) | Changing one sign can alter the reply in some context exactly when that sign feeds the target. | No self input. The context can depend on the unknown row. |
| Competitive probing | [Orbit.challenge_identifies](../checks/SpineOrbit.lean#L17901) | All prepared replies determine the full input set at a target. | Requires access to arbitrary sign patterns and a fixed rule without self input. |
| Competitive probing | [Orbit.challenge_capacity](../checks/SpineOrbit.lean#L17923) | With one unknown additional input among M candidates, q binary challenges suffice exactly when M ≤ 2^q. | Known remaining inputs, independently prepared sign patterns and exact replies. |
| Competitive probing | [Orbit.challenge_echo](../checks/SpineOrbit.lean#L17983) | Copying a reply and running the internal board backwards restores the prepared state. | Requires the full internal inverse and retains the external reply. |
| Switching time | [Orbit.current_duration](../checks/SpineOrbit.lean#L17832) | The initial projection J gives a positive duration floor 2 abs(J)/(a² + M) at force cap M. | Nonzero displacement and calibrated projection onto the proposed pulse path. |
| Switching time | [Orbit.fast_limit](../checks/SpineOrbit.lean#L17815) | The squared force integral diverges as duration tends to zero, even for duration-dependent flags. | Fixed moving initial data and the constructed paths. |
| Switching time | [Orbit.fast_drive](../checks/SpineOrbit.lean#L17804) | The squared force integral is at least initial speed squared divided by duration for sufficiently fast pulses. | Duration times squared rate at most the initial speed. |
| Switching time | [Orbit.drive_square](../checks/SpineOrbit.lean#L17777) | The square of integrated absolute force is bounded by duration times integrated squared force. | Continuous force on the interval. |
| Switching time | [Orbit.pulse_duration](../checks/SpineOrbit.lean#L17767) | A uniform force cap limits the achievable speed of the pulse. | Either flag value. |
| Switching time | [Orbit.pulse_budget](../checks/SpineOrbit.lean#L17761) | Total absolute drive plus duration times squared rate covers twice the initial speed. | Smooth blended pulse. |
| Switching time | [Orbit.pulse_speed](../checks/SpineOrbit.lean#L17740) | The pulse preserves endpoint scale and speed magnitude. | Positive duration. |
| Switching time | [Orbit.pulse_ceiling](../checks/SpineOrbit.lean#L17727) | Blending the two bounce profiles keeps inverse scale at most one. | Prescribed smooth transition. |
| Switching time | [Orbit.return_budget](../checks/SpineOrbit.lean#L17698) | Every return to the same scale must cover both endpoint speed magnitudes. | Inverse scale at most one on the interval, zero hidden offset. |
| Switching time | [Orbit.acceleration_budget](../checks/SpineOrbit.lean#L17681) | The absolute acceleration is bounded by squared rate plus absolute force. | Inverse scale at most one. |
| Driven alignment | [Orbit.board_path](../checks/SpineOrbit.lean#L17610) | A common finite interval suffices for smooth majority alignment and the corrected field equation throughout. | Prescribed smooth profiles, external drive and additional stress for each oscillator. |
| Driven alignment | [Orbit.board_needs_drive](../checks/SpineOrbit.lean#L17650) | Some node requires a nonzero force inside the interval. | The exact current targets include returning the unmarked nodes. |
| Driven alignment | [Orbit.pulse_work](../checks/SpineOrbit.lean#L17636) | The integral of twice velocity times drive vanishes over the transition. | Signed balance change only. No controller heat or peak power estimate. |
| Driven alignment | [Orbit.pulse_path](../checks/SpineOrbit.lean#L17587) | The path connects the initial array to the exact flag-selected target with drive and balance zero outside the interval. | Positive duration and supplied flag. |
| Driven alignment | [Orbit.drive_match](../checks/SpineOrbit.lean#L17560) | Matching a bounce on a neighborhood matches the currents and turns off the extra force. | Equality of the local inverse scale functions. |
| Driven alignment | [Orbit.drive_array](../checks/SpineOrbit.lean#L17537) | An additive force in the visible current equation realizes the prescribed smooth profile. | Hidden amplitude is a times squared inverse scale. |
| Driven alignment | [Orbit.drive_field](../checks/SpineOrbit.lean#L17504) | The balance and instantaneous force supply the additional metric and spatial stress. | Calibrated isotropic response, Λ = 0 and prescribed geometry. |
| Driven alignment | [Orbit.drive_work](../checks/SpineOrbit.lean#L17496) | The derivative of the exchange balance is twice velocity times external force. | Driven exchange model. |
| Driven alignment | [Orbit.blend_ends](../checks/SpineOrbit.lean#L17475) | Smooth interpolation agrees locally with each branch outside the control interval. | Positive duration. |
| Pulse timing | [Orbit.smooth_pulse](../checks/SpineOrbit.lean#L17389) | The reflected current target occurs exactly at t = 2s and in the future iff the initial projection is positive. The corrected field holds throughout. | Calibrated exchange from a displaced bounce with nonzero displacement s. |
| Pulse timing | [Orbit.no_common_wait](../checks/SpineOrbit.lean#L17445) | No common positive delay implements the exact majority pulse on the full board. | Odd complete group of freely evolving shifted bounces with nonzero displacements. |
| Pulse timing | [Orbit.bounce_wait](../checks/SpineOrbit.lean#L17431) | A marked target requires time 2s. An unmarked target requires time zero. | Exact current states under the lifted bounce. |
| Pulse timing | [Orbit.bounce_load_path](../checks/SpineOrbit.lean#L17370) | The scaled first-column load is a²w² and peaks uniquely at t = s. | Positive rate and normalized hidden direction. |
| Pulse timing | [Orbit.bounce_time](../checks/SpineOrbit.lean#L17335) | The full reflected current state occurs only at twice the signed displacement. | Nonzero displacement. |
| Pulse timing | [Orbit.bounce_pulse](../checks/SpineOrbit.lean#L17327) | The pulse negates the center displacement. | Lifted initial data. |
| Pulse timing | [Orbit.bounce_slice](../checks/SpineOrbit.lean#L17320) | Advancing by t subtracts t from the center displacement. | Unforced lifted bounce. |
| Pulse timing | [Orbit.bounce_array_unique](../checks/SpineOrbit.lean#L17287) | The initial scale and current array determine the whole exchange trajectory for bounce data. | Specified rate and normalized hidden direction. |
| Pulse timing | [Orbit.bounce_unique](../checks/SpineOrbit.lean#L17267) | The scalar scale, velocity and hidden amplitude at zero fix a displaced bounce solution. | Exchange law. |
| Pulse timing | [Orbit.riccati_unique](../checks/SpineOrbit.lean#L17240) | An integrating factor proves uniqueness of profiles with a common slope equation. | Matching initial inverse scale and velocity. |
| Pulse timing | [Orbit.balance_riccati](../checks/SpineOrbit.lean#L17226) | Zero balance and zero hidden offset reduce the dynamics to a scalar slope equation. | Both initial constraints are required. |
| Current feedback | [Orbit.bounce_board](../checks/SpineOrbit.lean#L17193) | A simultaneous current vote aligns projected signs and gives outgoing exchange solutions with Λ = 0. | Odd complete group of shifted bounces with nonzero displacements, calibrated rate, common array, hidden axis and blank flags. |
| Current feedback | [Orbit.bounce_current](../checks/SpineOrbit.lean#L17170) | The initial projection equals inverse scale velocity and has the sign of the displacement. | Positive rate and nonzero displacement. |
| Current feedback | [Orbit.moved_balance](../checks/SpineOrbit.lean#L17164) | The conserved exchange balance vanishes for every translated bounce. | Uses the bounce hidden mode. |
| Current feedback | [Orbit.moved_speed](../checks/SpineOrbit.lean#L17155) | Velocity translates with the bounce center. | Time translation without rescaling. |
| Current feedback | [Orbit.pulse_branches](../checks/SpineOrbit.lean#L17116) | The selected branch preserves initial scale, hidden amplitude and cosmological term. | Two separately valid solutions. |
| Current feedback | [Orbit.pulse_corner](../checks/SpineOrbit.lean#L17101) | Instant reversal at nonzero velocity precludes a differentiable inverse scale. | Exact agreement on the two half lines. |
| Current feedback | [Orbit.pulse_consensus](../checks/SpineOrbit.lean#L17082) | All projected signs follow the majority while each column retains its weighted load. | Nonzero projections, odd complete group and blank flags. |
| Current feedback | [Orbit.board_inverse](../checks/SpineOrbit.lean#L17069) | Undo the pulses then undo flag writes. | Flags retained. |
| Current feedback | [Orbit.pulse_lift](../checks/SpineOrbit.lean#L17040) | A marked pulse gives the reversed lifted initial currents. | Active array and normalized invisible direction. |
| Current feedback | [Orbit.pulse_read](../checks/SpineOrbit.lean#L17032) | A marked pulse negates the visible column reading. | Invisible reflection axis. |
| Current feedback | [Orbit.pulse_inverse](../checks/SpineOrbit.lean#L17015) | The pulse is involutive and preserves weighted column loads. | No controller energy budget. |
| Reversible alignment | [Orbit.align_inverse](../checks/SpineOrbit.lean#L16818) | Mark dissent then flip marked signs. Undo the two operations in reverse order. | Any neighborhoods and initial flag values. |
| Reversible alignment | [Orbit.align_relative](../checks/SpineOrbit.lean#L16830) | Each flip decision uses only local comparison records. | No trusted signs in the comparison record. |
| Reversible alignment | [Orbit.align_reverse](../checks/SpineOrbit.lean#L16842) | Reversing every visible sign reverses the output signs and preserves the flags. | Same input flags. |
| Reversible alignment | [Orbit.align_local](../checks/SpineOrbit.lean#L16853) | A strict neighborhood majority sets the next sign. | Blank flags. |
| Reversible alignment | [Orbit.crowd_majority](../checks/SpineOrbit.lean#L16874) | An odd population has a strict majority. | Binary signs. |
| Reversible alignment | [Orbit.crowd_align](../checks/SpineOrbit.lean#L16890) | One step copies the majority sign across the population. | Odd population, full neighborhoods including self and blank flags. |
| Reversible alignment | [Orbit.crowd_reverse](../checks/SpineOrbit.lean#L16897) | Reversal exchanges the majority outcomes. | Odd population. |
| Reversible alignment | [Orbit.crowd_fair](../checks/SpineOrbit.lean#L16905) | Both majority outcomes are equally likely. | Reversal-symmetric input distribution. |
| Reversible alignment | [Orbit.crowd_price](../checks/SpineOrbit.lean#L16922) | Clearing the flags costs kT times the input entropy less one bit, with consensus retained. | Symmetric law and the clearing model. |
| Reversible alignment | [Orbit.crowd_uniform_price](../checks/SpineOrbit.lean#L16941) | The flag reset threshold is (N − 1) kT log 2 for N uniform independent signs. | Odd population with full neighborhoods. |
| Reversible alignment | [Orbit.sample_mark_exact](../checks/SpineOrbit.lean#L16956) | Relative sample bits determine the dissent flags. | Correct nonzero signed outer differences at all nodes. |
| Reversible alignment | [Orbit.sample_align](../checks/SpineOrbit.lean#L16974) | Following sampled marks aligns the initial signs and following them again restores those signs. | Odd population and accurate outer differences. |
| Reversible alignment | [Orbit.alignment_stable](../checks/SpineOrbit.lean#L16989) | Unanimity with blank flags is fixed. | Any neighborhoods. |
| Reversible alignment | [Orbit.alignment_no_capture](../checks/SpineOrbit.lean#L16993) | No different state reaches unanimity with blank flags by iterating the reversible rule. | Closed iteration without external clearing. |
| Network orientation | [Orbit.record_components](../checks/SpineOrbit.lean#L16619) | Two sign assignments give identical records exactly when their disagreement is constant within each connected component and absent at anchors. | Edges compare equality of signs. Connectivity ignores edge direction. |
| Network orientation | [Orbit.anchors_iff](../checks/SpineOrbit.lean#L16652) | All signs can be recovered exactly iff every connected component contains an anchor. | Exact comparisons and trusted anchor signs. |
| Network orientation | [Orbit.sample_exact](../checks/SpineOrbit.lean#L16686) | Correct nonzero outer differences give every edge comparison simultaneously. | Each oscillator reuses one batch across all incident edges. |
| Network orientation | [Orbit.network_risk](../checks/SpineOrbit.lean#L16722) | The probability of incorrect reconstruction is bounded by the sum of individual sign error bounds. | Known anchors, component coverage, correct marginal laws, nonzero displacements. |
| Network orientation | [Orbit.anchor_reset](../checks/SpineOrbit.lean#L16705) | Clearing the signs with zero heat budget given the exact record is possible iff every component has an anchor. | Full support on sign assignments, finite network and the model clearing criterion. |
| Network orientation | [Orbit.component_hidden](../checks/SpineOrbit.lean#L16768) | Flipping every sign in an unanchored component preserves the entire retained record. | Unanchored component. |
| Network orientation | [Orbit.component_price](../checks/SpineOrbit.lean#L16784) | The clearing threshold is kT times the entropy of the unresolved component flip. | Fixed base signs and one random component flip. |
| Relative direction | [Orbit.relative_error](../checks/SpineOrbit.lean#L16503) | The sign of the paired score estimates whether two bounce centers lie on the same side. The error bound includes ties. | Correct individual sampling laws, two nonzero displacements and shared settings. |
| Relative direction | [Orbit.relative_symmetry](../checks/SpineOrbit.lean#L16469) | One swap negates the score. Two preserve it. | Matched outer settings across channels. |
| Relative direction | [Orbit.batch_reversal](../checks/SpineOrbit.lean#L16475) | Reversing the profile exchanges the two outer batches in probability. | Product sampling in one window. |
| Relative direction | [Orbit.relative_reversal](../checks/SpineOrbit.lean#L16482) | All common-swap invariant events have the same probabilities after simultaneous reversal. | Product law across channels. |
| Relative direction | [Orbit.relative_no_choice](../checks/SpineOrbit.lean#L16595) | Every invariant binary decision has equal-prior global orientation accuracy one half. | Product sampling law. |
| Relative direction | [Orbit.oriented_law](../checks/SpineOrbit.lean#L16530) | Swapping both batches realizes the joint law of reversed profiles. | Product sampling law. |
| Relative direction | [Orbit.orientation_price](../checks/SpineOrbit.lean#L16544) | Retaining any invariant finite statistic leaves the selector entropy to clear. | Independent orientation selector. |
| Relative direction | [Orbit.relative_price](../checks/SpineOrbit.lean#L16571) | The relative bit leaves the full selector clearing threshold. | No other side information. |
| Relative direction | [Orbit.relative_write](../checks/SpineOrbit.lean#L16584) | XOR writes the relative bit reversibly without an orientation label. | Both batches retained. |
| Ordering and reversal | [Orbit.peak_blind](../checks/SpineOrbit.lean#L16387) | The peak score has identical event probabilities in a profile and its reverse at every sample count. | Symmetric settings and the product sampling law. |
| Ordering and reversal | [Orbit.ordered_center](../checks/SpineOrbit.lean#L16424) | Ordered outer readings estimate the side of a displaced center with an explicit error bound. | Shifted bounce, positive spacing and rate, nonzero displacement, cold probe and supplied ordering. |
| Ordering and reversal | [Orbit.moved_peak](../checks/SpineOrbit.lean#L16349) | The true peak score is positive exactly within half a sample spacing of the center. | Strict threshold zero at the population level. |
| Ordering and reversal | [Orbit.moved_order](../checks/SpineOrbit.lean#L16336) | The nearer probe has higher excitation probability. | Cold baseline, positive rate and shared window drive. |
| Ordering and reversal | [Orbit.moved_law](../checks/SpineOrbit.lean#L16317) | Time translation preserves the bounce exchange equations. | Translate without rescaling the inverse scale. |
| Ordering and reversal | [Orbit.moved_wave](../checks/SpineOrbit.lean#L16306) | The shifted inverse scale is the reciprocal hyperbolic cosine. | Translated bounce. |
| Ordering and reversal | [Orbit.translate_derivative](../checks/SpineOrbit.lean#L16311) | Translation shifts the evaluation argument in the derivative. | Real scalar trajectory. |
| Ordering and reversal | [Orbit.moved_reverse](../checks/SpineOrbit.lean#L16380) | Reversal negates the center displacement. | Translated bounce. |
| Ordering and reversal | [Orbit.peak_swap](../checks/SpineOrbit.lean#L16367) | Exchanging outer batches preserves the distribution of the score. | Independent Bernoulli batches of equal size. |
| Ordering and reversal | [Orbit.ordered_tail](../checks/SpineOrbit.lean#L16401) | The probability of an outer difference error at least δ is at most 2/(m δ²). | Positive batch size and tolerance. |
| Common probe | [Orbit.thermal_window](../checks/SpineOrbit.lean#L16285) | A geometric ladder fixes the threshold and sample budget for two families before sampling. | Known ratio in (0,1), normalized free profiles below a rate cap and centered bounces above a rate floor. |
| Common probe | [Orbit.window_test](../checks/SpineOrbit.lean#L16255) | One threshold controls false alarms on free profiles and misses on centered bounces. | Known cold baseline, common drive, independent batches and prescribed spacing. |
| Common probe | [Orbit.window_alarm](../checks/SpineOrbit.lean#L16211) | The free family has false alarm probability at most the risk. | Normalized at the middle setting with a positive bounded rate. |
| Common probe | [Orbit.design_mono](../checks/SpineOrbit.lean#L16236) | Centered bounce population gap increases weakly with rate. | Fixed drive from the free rate cap and cold baseline. |
| Common probe | [Orbit.free_pair](../checks/SpineOrbit.lean#L16160) | The sum of outer inverse scales is twice the hyperbolic cosine of rate times spacing. | Normalized free profile. |
| Common probe | [Orbit.free_window](../checks/SpineOrbit.lean#L16169) | The proposed drive keeps all three free settings on the increasing branch. | Positive rate at most the chosen cap. |
| Common probe | [Orbit.window_positive](../checks/SpineOrbit.lean#L16153) | The common drive is positive. | Real spacing and cap. |
| Common probe | [Orbit.window_small](../checks/SpineOrbit.lean#L16156) | The common drive is at most π/2. | Applies directly to inverse scales at most one. |
| Common probe | [Orbit.thermal_ready](../checks/SpineOrbit.lean#L16194) | Any initial ladder eventually gives a baseline below half. | No explicit preparation depth. |
| Common probe | [Orbit.geometric_ready](../checks/SpineOrbit.lean#L16200) | A geometric ladder starts with excitation q/(1+q). | Geometric initial distribution supplied. |
| Finite peak test | [Orbit.finite_peak_test](../checks/SpineOrbit.lean#L16094) | The probability of an unsupported positive claim or missing a peak of at least twice the threshold is at most the chosen risk. | Three independent batches, common baseline below half and all drive angles at most π/2. |
| Finite peak test | [Orbit.bounce_population](../checks/SpineOrbit.lean#L16125) | The centered bounce has an explicit positive finite-drive population gap. | Nonzero rate, positive spacing, increasing response branch. |
| Finite peak test | [Orbit.probe_order](../checks/SpineOrbit.lean#L16072) | Ordering the population probabilities orders the inverse scales. | Positive common drive and increasing response branch. |
| Finite peak test | [Orbit.peak_budget](../checks/SpineOrbit.lean#L16047) | The ceiling of 3 divided by risk times squared threshold suffices per setting. | Applies to errors requiring a score discrepancy at least the threshold. |
| Finite peak test | [Orbit.peak_tail](../checks/SpineOrbit.lean#L16015) | The chance of an absolute peak score error of at least δ is at most 3/(m δ²). | Independent Bernoulli shots in each batch under a product law. |
| Finite peak test | [Orbit.event_cover](../checks/SpineOrbit.lean#L15998) | The probability of an event covered by two others is bounded by the sum of their probabilities. | Finite probability distribution. |
| Three readings | [Orbit.count_gap_test](../checks/SpineOrbit.lean#L15955) | The probability of a wrong threshold decision tends to zero away from equality. A true positive gap above threshold rules out free flow. | Three independent count banks, limiting count assumptions, known power and conformal probes. |
| Three readings | [Orbit.gap_counts](../checks/SpineOrbit.lean#L15899) | The estimated midpoint gap converges in probability. | Fixed spacing and positive response power. |
| Three readings | [Orbit.gap_decision](../checks/SpineOrbit.lean#L15924) | A strict threshold decision is consistent for a converging estimator away from equality. | No sample budget. |
| Three readings | [Orbit.gap_stress](../checks/SpineOrbit.lean#L15870) | A positive gap forces negative area and bounds the spatial coefficient inside the sampled interval. | The coefficient bound assumes exchange. The area uses the conformal model. |
| Three readings | [Orbit.noisy_gap](../checks/SpineOrbit.lean#L15862) | A gap exceeding twice the per-reading error by δ forces acceleration below −δ/d² somewhere inside. | Errors are bounded after conversion to inverse scale. |
| Three readings | [Orbit.gap_acceleration](../checks/SpineOrbit.lean#L15841) | Two successive mean value arguments localize negative acceleration. | Three equally spaced inverse scales. |
| Three readings | [Orbit.bounce_gap](../checks/SpineOrbit.lean#L15973) | A centered bounce gives gap 1 − 1/cosh(ad) at every positive spacing. | Nonzero rate. |
| History test | [Orbit.fit_array](../checks/SpineOrbit.lean#L15760) | A history passes the test exactly when some positive-rate oscillator exchange produces it. | Smooth positive history with two unequal levels, isotropic active array with more than three modes and limiting gate observations. |
| History test | [Orbit.fit_field](../checks/SpineOrbit.lean#L15787) | A passing history supplies a profile, both clock orientations and the corrected field equation. | Given positive area scale and array assumptions. |
| History test | [Orbit.fit_pair](../checks/SpineOrbit.lean#L15818) | All pairs with unequal levels give the same squared rate and cosmological term. | Exact smooth positive passing history. |
| History test | [Orbit.fit_excludes_free](../checks/SpineOrbit.lean#L15805) | Free profiles fail the positive-rate test because normalized acceleration is constant. | Constant histories fall outside the identification theorem. |
| History test | [Orbit.fit_profile](../checks/SpineOrbit.lean#L15746) | A positive smooth history determines an inverse scale realized by a conformal profile. | Known positive response power. |
| History test | [Orbit.fit_dynamics](../checks/SpineOrbit.lean#L15713) | The constant combination of normalized acceleration and squared inverse scale gives the scalar exchange equations. | Positive fitted squared rate and reconstructed profile. |
| History test | [Orbit.fit_required](../checks/SpineOrbit.lean#L15702) | Scalar exchange forces the history test. | Positive rate and two unequal levels. |
| Continuous stress | [Orbit.current_exchange_field](../checks/SpineOrbit.lean#L15679) | Current load, hidden amplitude and visible current derivative supply the field correction throughout a continuous exchange. | Lifted array, calibrated rate, prescribed exchange law and conformal geometry. |
| Continuous stress | [Orbit.pressure_read](../checks/SpineOrbit.lean#L15666) | Twice the inverse scale times the visible current derivative minus its free value gives the spatial coefficient. | Exact derivative and known inverse scale. |
| Continuous stress | [Orbit.live_field](../checks/SpineOrbit.lean#L15645) | The instantaneous load correction works exactly with the signed exchange flux as spatial coefficient. | Lifted array without extra invisible offsets. |
| Continuous stress | [Orbit.live_offset](../checks/SpineOrbit.lean#L15618) | The load formula tracks the metric coefficient along the trajectory. | Uses the instantaneous baseline g times squared inverse scale. |
| Continuous stress | [Orbit.exchange_needs_pressure](../checks/SpineOrbit.lean#L15594) | Every global nonzero rate exchange reaches an event where any metric correction alone fails for every Λ. | Within this exchange law. |
| Continuous stress | [Orbit.exchange_components](../checks/SpineOrbit.lean#L15567) | The field equation uniquely fixes both coefficients in the metric and spatial frame decomposition. | Assumes isotropic gate stress and calibrated exchange. |
| Hidden load | [Orbit.reserve_unique](../checks/SpineOrbit.lean#L15524) | The common field equation fixes the metric correction as a function of hidden load throughout [0,g]. | Fixed Λ, calibrated coupling, isotropic array with more than three modes and fixed initial column load g. |
| Hidden load | [Orbit.reserve_range](../checks/SpineOrbit.lean#L15498) | Every hidden load between zero and g occurs at total initial column load g. | Each value has its own solution. |
| Hidden load | [Orbit.reserve_field](../checks/SpineOrbit.lean#L15458) | The field equation determines the metric offset from hidden and total initial load. | Normalized frame flow and prescribed gate stress plus a constant metric multiple. |
| Hidden load | [Orbit.reserve_balance](../checks/SpineOrbit.lean#L15550) | The hidden-load formula works exactly when initial load equals g. | Tests column 1. No dynamical exchange law. |
| Polarity feedback | [Orbit.polarity_feedback](../checks/SpineOrbit.lean#L15403) | A majority of correct hidden sign readings steers either orientation to the same expanding initial state. | More than three modes, isotropic response and a chosen reflection. The cosmological term changes. |
| Polarity feedback | [Orbit.control_laws](../checks/SpineOrbit.lean#L15362) | The feedback step is involutive and preserves each weighted column load. | The word stays in memory. Load alone does not price the controller. |
| Polarity feedback | [Orbit.control_hit](../checks/SpineOrbit.lean#L15377) | A correct vote delivers the prescribed target. | The reflection must map the reference input to that target. |
| Polarity feedback | [Orbit.control_price](../checks/SpineOrbit.lean#L15383) | Any finite reading of the common output leaves the full orientation entropy to clear. | Deterministic words with correct votes and no other side information. |
| Hidden current memory | [Orbit.hidden_channel](../checks/SpineOrbit.lean#L15324) | A reversible write distinguishes opposite current histories with identical count laws. | Extra internal mode, direct access to currents, reference polarity and blank memory. |
| Hidden current memory | [Orbit.residual_fixed](../checks/SpineOrbit.lean#L15197) | Subtracting the collective component leaves a constant reading. | The closed current law and aligned spatial response are assumed. |
| Hidden current memory | [Orbit.write_involutive](../checks/SpineOrbit.lean#L15232) | Repeating the sign-controlled write on the same snapshot restores the memory. | The current snapshot stays accessible. |
| Hidden current memory | [Orbit.polarity_majority](../checks/SpineOrbit.lean#L15261) | A strict majority of intact copies recovers the orientation. | Any sampling times, calibrated reference polarity and fewer than half the bits corrupted. |
| Hidden current memory | [Orbit.polarity_price](../checks/SpineOrbit.lean#L15289) | Clearing the intact word costs one orientation entropy in thermal units without side information and zero with the sign. | Joint reset of a nonempty word under a specified prior. |
| Hidden reversal | [Orbit.hidden_threshold](../checks/SpineOrbit.lean#L15160) | Distinct reversed histories with identical weak-drive count laws exist exactly when n exceeds three. | Active three-axis spatial response, aligned global solutions and adequate sampling. |
| Hidden reversal | [Orbit.hidden_reversal](../checks/SpineOrbit.lean#L15124) | Any positive initial load can be hidden from the reversal test at every finite setting. | The additional currents lie in the kernel of the spatial projection. |
| Hidden reversal | [Orbit.reversal_counts](../checks/SpineOrbit.lean#L15112) | The count laws agree under reversal near zero drive iff the initial visible current vanishes. | Fixed positive probe location and a growing count schedule. |
| Hidden reversal | [Orbit.current_reversal_iff](../checks/SpineOrbit.lean#L15099) | The full current trajectory is invariant under reversal iff every initial current vanishes. | Reversal negates currents and reverses the coordinate argument. |
| Hidden reversal | [Orbit.count_identifies_current](../checks/SpineOrbit.lean#L15059) | Equality of count laws near zero drive is equivalent to equality of the initial visible current. | One fixed positive location and a common array and coupling. |
| Initial currents | [Orbit.load_exists](../checks/SpineOrbit.lean#L14878) | A global current solution exists exactly for aligned initial projections with visible magnitude at most the clock rate. | Positive coupling and active spatial response. |
| Initial currents | [Orbit.load_unique](../checks/SpineOrbit.lean#L14910) | The complete initial current vector fixes the entire solution. | All currents are specified, including hidden components. |
| Initial currents | [Orbit.load_clock](../checks/SpineOrbit.lean#L14947) | The assigned cosmological term vanishes iff one orientation permits unlimited registrations. | The lower endpoint corresponds to zero initial visible current. |
| Initial currents | [Orbit.load_range](../checks/SpineOrbit.lean#L14973) | Every value from −3a² to zero occurs and the assigned term stays in this interval. | a is the clock rate. Fixed stress convention and global solutions. |
| Initial currents | [Orbit.load_interval_field](../checks/SpineOrbit.lean#L15000) | Every allowed value is realized with metric estimation, focusing and the model field equation. | The solution and stress tensor may change with the value. |
| Current-driven metric | [Orbit.load_geometry](../checks/SpineOrbit.lean#L14817) | A closed current law supplies the probe, a conformal profile, the focusing relation and the model field equation. | Positive load ratio, spatial response, initial alignment and specified stress and density. |
| Current-driven metric | [Orbit.load_profile](../checks/SpineOrbit.lean#L14744) | The normalized inverse conformal factor is the square root of the relative load expression. | Assumes a differentiable current solution on the whole time axis. |
| Current-driven metric | [Orbit.load_deriv](../checks/SpineOrbit.lean#L14715) | The derivative of the probe amplitude is the visible current. | The current law is a modelling choice. |
| Current-driven metric | [Orbit.frame_load](../checks/SpineOrbit.lean#L14790) | Every normalized frame solution satisfies the closed current law. | Positive coupling and fixed spatial reference axis. |
| Current-driven metric | [Orbit.triad_load](../checks/SpineOrbit.lean#L14807) | The three-mode example admits such currents. | Existence for the triad uses the explicit frame solution. |
| Two locations | [Orbit.two_point_metric](../checks/SpineOrbit.lean#L14668) | Count estimates at the origin and one positive coordinate time recover each fixed metric entry in probability. | Assumes conformal probe coupling, normalized focusing profile, known scales and the count schedule. |
| Two locations | [Orbit.reversal_level](../checks/SpineOrbit.lean#L14625) | The second limiting response agrees with its reversal exactly when the initial slope vanishes. | Positive separation and a common coordinate orientation. |
| Two locations | [Orbit.level_unique](../checks/SpineOrbit.lean#L14612) | One more limiting response determines a normalized profile for a fixed focusing rate. | The two profiles solve the same equation. |
| Two locations | [Orbit.exact_wave](../checks/SpineOrbit.lean#L14604) | The ratio of two response levels gives the wave used to reconstruct the metric. | The reference response is positive. |
| Two locations | [Orbit.wave_interpolate](../checks/SpineOrbit.lean#L14588) | A second value determines the wave at every coordinate time. | Uses the two exponential solutions of the focusing equation. |
| Metric from counts | [Orbit.counted_triad](../checks/SpineOrbit.lean#L14532) | Three spatial modes give a counted metric with the existing conserved source and Einstein equation at zero cosmological constant. | Uses the triad design and its stress prescription. |
| Metric from counts | [Orbit.metric_counts](../checks/SpineOrbit.lean#L14503) | Each metric entry at a fixed point is consistently estimated from the reference ray. | Four-dimensional conformal time family, normalization and endless future clock. |
| Metric from counts | [Orbit.count_reversal](../checks/SpineOrbit.lean#L14520) | Reversing the selected profile preserves the focusing test and rules out endless registrations toward increasing coordinate time. | The model supplies the choice of orientation. |
| Metric from counts | [Orbit.forward_iff](../checks/SpineOrbit.lean#L14481) | The normalized fit admitting an endless forward clock is exactly the positive linear log scale factor. | Positive isotropic null response and specified scales. |
| Metric from counts | [Orbit.count_focus_iff](../checks/SpineOrbit.lean#L14443) | The null focusing test reduces to a scalar differential equation for the profile. | Uses the conformal probe and area prescription. |
| Metric from counts | [Orbit.cone_counts](../checks/SpineOrbit.lean#L14430) | A finite directional scan extends to all null directions. | The response is quadratic in the probe. |
| Counted stress | [Orbit.count_einstein](../checks/SpineOrbit.lean#L14293) | Given a conserved source matching the energy counts, the curvature test is equivalent to Einstein’s equation with a constant cosmological term. | Differential geometry, symmetric tensors, shared constants and count limits. |
| Counted stress | [Orbit.count_balance](../checks/SpineOrbit.lean#L14238) | The array temperature calibrates the count estimates in every direction. | The model relates bias to frequency and boost scale. |
| Counted stress | [Orbit.source_family](../checks/SpineOrbit.lean#L14386) | All compatible symmetric conserved sources form a family differing by constant multiples of the metric. | Assumes a curvature fit and a derivative that kills constants. |
| Counted stress | [Orbit.canonical_read](../checks/SpineOrbit.lean#L14326) | The trace-reversed Ricci source fits the energy counts iff the entropy counts fit curvature. | The curvature tensor is supplied. |
| Counted stress | [Orbit.canonical_conserved](../checks/SpineOrbit.lean#L14321) | The trace-reversed Ricci source is conserved. | Uses contracted Bianchi and metric compatibility. |
| Counted stress | [Orbit.conserved_shift](../checks/SpineOrbit.lean#L14355) | Conserved symmetric fits to the same null data can differ only by a constant metric term. | Uses connectedness and the same divergence operator. |
| Qubit counts | [Orbit.counted_field](../checks/SpineOrbit.lean#L14188) | Calibration, crossing flux and the entropy–area test use finite counts at each drive. | Probability limits with supplied geometry, temperature match and independent batches. |
| Qubit counts | [Orbit.count_transfer](../checks/SpineOrbit.lean#L14177) | The estimated entropy response has the same limiting targets as the scaled quantum mutual information. | The estimator uses reference log odds and a population difference. |
| Qubit counts | [Orbit.count_energy_limit](../checks/SpineOrbit.lean#L14145) | Measured population changes and estimated frequencies give the energy quadratic form in probability. | Known scale, labelled modes and a separate output pair per mode. |
| Qubit counts | [Orbit.counted_information](../checks/SpineOrbit.lean#L14095) | Reference and driven qubit counts recover the single-mode entropy response. | The two estimates share the same reference count. |
| Qubit counts | [Orbit.count_error](../checks/SpineOrbit.lean#L13987) | The sampling error divided by squared drive vanishes in probability if N times drive to the fourth diverges. | Sufficient condition for independent binary observations. |
| Sampled energy | [Orbit.noisy_field](../checks/SpineOrbit.lean#L13959) | Finite frequency estimates enter the calibration and crossing flux tests of the conditional field law. | Probability limits, exact population probabilities and mutual information, supplied geometry. |
| Sampled energy | [Orbit.noisy_test_iff](../checks/SpineOrbit.lean#L13946) | The sampled calibration condition is equivalent to the exact one. | Contact depth and word length both grow. |
| Sampled energy | [Orbit.noisy_flux_iff](../checks/SpineOrbit.lean#L13939) | The sampled flux and exact flux have the same possible limiting targets. | Convergence in probability for each fixed direction. |
| Sampled energy | [Orbit.noisy_energy](../checks/SpineOrbit.lean#L13916) | The estimated energy flux converges in probability to the energy quadratic form. | Fixed finite mode array and known scale. |
| Sampled energy | [Orbit.bank_consistent](../checks/SpineOrbit.lean#L13902) | Each estimated frequency converges in probability under the joint output law. | Product of the labelled output pair laws. |
| Output spectrum | [Orbit.read_rate_field](../checks/SpineOrbit.lean#L13788) | The frequencies inferred from output comparisons supply the energy weights in the conditional field law. | Uses limiting rates and the assumptions of the quarter-turn field theorem. |
| Output spectrum | [Orbit.mode_identified](../checks/SpineOrbit.lean#L13761) | The mode frequency is the unique probability limit of the estimator. | Known scale, labelled modes, word length tends to infinity. |
| Output spectrum | [Orbit.output_risk](../checks/SpineOrbit.lean#L13707) | The probability of error beyond any fixed tolerance is bounded by a constant divided by word length. | The constant depends on tolerance and mode. |
| Output spectrum | [Orbit.output_comparisons](../checks/SpineOrbit.lean#L13666) | Comparing corresponding bits gives independent readings after the interaction. | The full output pair is accessible and initially thermal. |
| Output spectrum | [Orbit.recover_collision](../checks/SpineOrbit.lean#L13683) | The local match probability determines the thermal bias. | The bias is strictly between zero and one. |
| Fixed angle field | [Orbit.quarter_field](../checks/SpineOrbit.lean#L13556) | Fixed quarter turns give the conditional Einstein equivalence using finitely many directions per point. | Supplied geometry, temperature, calibration and crossing flux. |
| Fixed angle field | [Orbit.quarter_response](../checks/SpineOrbit.lean#L13489) | Scaled mutual information has the pinching response for every fixed bias between zero and one. | Contact depth and word length both diverge as drive vanishes. |
| Fixed angle field | [Orbit.quarter_flux](../checks/SpineOrbit.lean#L13527) | The qubit populations yield the contact energy flux at every finite size. | The gate preserves the measured diagonal. |
| Fixed angle field | [Orbit.quarter_fit](../checks/SpineOrbit.lean#L13595) | Any positive scalar response can be fitted at each admissible bias simultaneously in information and thermal energy units. | The coupling is adjustable. This is a single mode. |
| Fixed angle field | [Orbit.finite_comparison](../checks/SpineOrbit.lean#L13617) | Equality of the comparison laws at known positive depth is equivalent to equality of the biases. | Exact distributions, biases strictly between zero and one. |
| Comparison cost | [Orbit.comparison_shortfall](../checks/SpineOrbit.lean#L13428) | A standalone comparison can eventually be cleared below kT times the joint mutual information iff the input has an off-diagonal entry. | Fixed qubit and positive bias, increasing depth, no side information. |
| Comparison cost | [Orbit.quarter_account](../checks/SpineOrbit.lean#L13352) | The reservoir marginal stays fixed and the qubit entropy gain equals joint mutual information. | Initially independent inputs and the specified unitary. |
| Comparison cost | [Orbit.quarter_information](../checks/SpineOrbit.lean#L13389) | The full mutual information converges to the entropy gain from pinching. | Fixed input, growing reservoir. |
| Comparison cost | [Orbit.comparison_price](../checks/SpineOrbit.lean#L13418) | Clearing the comparison alone has threshold kT times its Shannon entropy. | The auxiliary words are outside this reset task. |
| Comparison cost | [Orbit.comparison_limit](../checks/SpineOrbit.lean#L13412) | Comparison entropy tends to zero as word length increases. | The bias stays fixed and positive. |
| Quarter turn | [Orbit.word_quarter](../checks/SpineOrbit.lean#L13326) | The same comparison used by the memory ring flags which qubit operation occurred. | Prepared phase, full decoder, independent input and fixed quarter turn. |
| Quarter turn | [Orbit.swap_cancel](../checks/SpineOrbit.lean#L13235) | Swapped unequal words cancel exactly iff the cosine of the angle vanishes. | Within the specified phase gate family. |
| Quarter turn | [Orbit.flag_mismatch](../checks/SpineOrbit.lean#L13310) | The unequal branch is pinching weighted by its probability. | Keep the comparison and discard word order. |
| Quarter turn | [Orbit.flag_tie](../checks/SpineOrbit.lean#L13280) | The equal branch preserves the input weighted by the tie probability. | The flag is read in the word basis. |
| Quarter turn | [Orbit.quarter_limit](../checks/SpineOrbit.lean#L13319) | Ignoring the flag yields pinching in the long word limit at every fixed positive bias. | The reservoir size grows with word length. |
| Thermal words | [Orbit.word_field](../checks/SpineOrbit.lean#L13199) | One phase readout supplies the memory test and the dephasing input in the conditional field equivalence. | Assumes the horizon geometry and NoGap. The decoder is existential. |
| Thermal words | [Orbit.word_dephase](../checks/SpineOrbit.lean#L13182) | Each decoded pair can dephase an independent qubit. | The gate uses the tuned angle at bias 1/2. |
| Thermal words | [Orbit.end_reservoir](../checks/SpineOrbit.lean#L13166) | The final pair supplies the full product distribution of thermal words for any relative phase law. | Starts with uniform absolute phase. |
| Thermal words | [Orbit.words_fit](../checks/SpineOrbit.lean#L13147) | The full thermal decoder and a comparison bit decoder require the same divisibility. | Finite uniform source and deterministic decoding. |
| Thermal words | [Orbit.compare_supply](../checks/SpineOrbit.lean#L13132) | Equality of the two words in each pair yields the required independent ring readings. | This tests equality without implementing the gate. |
| Shared readout | [Orbit.readout_field](../checks/SpineOrbit.lean#L13008) | One phase pair supplies the quantum history, area test and both inputs to the directional memory experiment. | Given geometry, NoGap, controlled translations, sufficient register size and chosen decoder. |
| Shared readout | [Orbit.readout_contrast](../checks/SpineOrbit.lean#L12996) | The same deterministic decoder works for aligned and independent phase preparations, with opposite retention outcomes. | The phase cycle exceeds the device return time. |
| Shared readout | [Orbit.scan_law](../checks/SpineOrbit.lean#L12958) | The final pair readout reproduces the joint timing and binary record distribution used by the memory controller. | Uses a diagonal readout of the phase registers. |
| Shared readout | [Orbit.supply_size](../checks/SpineOrbit.lean#L12937) | Exact independent gate readings for every timing law require and admit a register size divisible by the reduced denominator of the all-true probability. | Finite uniform common phase, deterministic decoding. |
| Shared readout | [Orbit.pair_required](../checks/SpineOrbit.lean#L12971) | Even reading both aligned phases cannot evade that divisibility requirement. | Exact product distribution and no additional random input. |
| Shared readout | [Orbit.ring_entropy](../checks/SpineOrbit.lean#L12985) | The entropy of the decoded records cannot exceed the log of the phase register size. | One readout of the common phase. |
| Paired horizon | [Orbit.pair_contrast_field](../checks/SpineOrbit.lean#L12820) | The conditional field equivalence allows identical area tests with opposite retention outcomes from the final phase readout. | NoGap and geometric hypotheses, sufficient register size, separate binary gate ring. |
| Paired horizon | [Orbit.pair_field](../checks/SpineOrbit.lean#L12785) | Einstein’s equation is equivalent to the area law for the change in system–pair mutual information for every relative phase law. | Dimension at least three, NoGap and the supplied measurer field. Sizes are multiples of the schedule requirement. |
| Paired horizon | [Orbit.pair_gain_eq](../checks/SpineOrbit.lean#L12777) | The correlation gain of a reused pair gives the horizon history entropy increase. | The register schedule protects the entire specified interval. |
| Paired horizon | [Orbit.pair_information](../checks/SpineOrbit.lean#L12740) | System–pair mutual information equals the one-register result after every step. | Initial common phase uniform, difference independent. |
| Paired horizon | [Orbit.pair_register](../checks/SpineOrbit.lean#L12724) | The full density matrix of the two phase registers stays fixed. | Both undergo identical controlled translations, interleaved with system unitaries. |
| Paired horizon | [Orbit.pair_system](../checks/SpineOrbit.lean#L12710) | The system follows the same reduced dynamics as with one register. | Holds even after the protected interval. |
| Paired horizon | [Orbit.pair_timing](../checks/SpineOrbit.lean#L12747) | Reading the phase difference recovers the initial probability law at every step. | A statistical statement for the supplied initial law. |
| Relative phase | [Orbit.pair_contrast](../checks/SpineOrbit.lean#L12574) | The same reduced quantum channel permits either directional retention or blindness at recurrence. | A common controlled translation, uniform absolute phases and a separate binary contact ring. |
| Relative phase | [Orbit.pair_average](../checks/SpineOrbit.lean#L12496) | Tracing out the two phase registers gives exactly the existing cyclic average. | The initial phase pair is diagonal and independent of the quantum input. |
| Relative phase | [Orbit.pair_preserved](../checks/SpineOrbit.lean#L12515) | The joint phase readout law survives the controlled translation. | Each branch translates both registers by the same amount. |
| Relative phase | [Orbit.shared_marginals](../checks/SpineOrbit.lean#L12450) | Both phases are uniform and the difference has the prescribed law. | The first phase is uniform and independent of the difference. |
| Relative phase | [Orbit.phase_resource](../checks/SpineOrbit.lean#L12595) | The auxiliary entropy increase bounds the mutual information generated between the phases. | Any finite permutation starting from independent uniform phases and independent auxiliary memory. |
| Relative phase | [Orbit.pair_resource](../checks/SpineOrbit.lean#L12613) | The exchange attains the bound and the correlation survives the quantum interaction. | The auxiliary supplies the initial difference law. |
| Relative phase | [Orbit.exchange_bill](../checks/SpineOrbit.lean#L12551) | Resetting the outgoing auxiliary to zero costs kT log L even with the phase pair. | The outgoing auxiliary is uniform and independent. This is a separate reset. |
| Phase preparation | [Orbit.phase_contrast](../checks/SpineOrbit.lean#L12396) | Uniform phase permits an initial signal and loses it at the original recurrence. Phase zero preserves direction there. | The phase cycle exceeds the original return time. The scan sees the saved bit and ring. |
| Phase preparation | [Orbit.phase_first](../checks/SpineOrbit.lean#L12347) | The first comparison gap equals the independent mismatch probability times the chance of hitting either write phase. | Distinct neighbours, positive unit orientation and at least two phase positions. |
| Phase preparation | [Orbit.random_phase](../checks/SpineOrbit.lean#L12313) | Every follow-up program is blind at a completed ring circuit when the hidden phase is uniform. | Independent initial phase and ring. Both memory bits start false. |
| Phase preparation | [Orbit.phase_bound](../checks/SpineOrbit.lean#L12274) | At a completed circuit the scan advantage is bounded by the phase distribution’s total variation distance from its reflected and shifted law. | The phase and running bit are hidden. |
| Phase preparation | [Orbit.phase_reset](../checks/SpineOrbit.lean#L12331) | Clearing a uniform phase register to zero without side information has threshold kT log L. | Definite reset in the conditional Landauer model. |
| Retained contact | [Orbit.gate_latch](../checks/SpineOrbit.lean#L12176) | A retained first contact distinguishes direction at each completed circuit before the phase resets. | L is a multiple of the original two-circuit return time. The larger assembly recurs after 2L steps. |
| Retained contact | [Orbit.latch_reverse](../checks/SpineOrbit.lean#L12037) | Reflection and phase inversion conjugate the enlarged update to its inverse. | Two symmetric write opportunities adjacent to phase zero. |
| Retained contact | [Orbit.saved_gap](../checks/SpineOrbit.lean#L12108) | The retained reference keeps the same neighbour test advantage at each intermediate return of the ring. | Positive step count below L, fixed side probe. |
| Retained contact | [Orbit.saved_closed](../checks/SpineOrbit.lean#L12126) | At L the saved bit and ring jointly lose directional evidence. | Original device closes after L steps. |
| Retained contact | [Orbit.latch_balance](../checks/SpineOrbit.lean#L12152) | The head, running bit and saved bit have identical local history laws under reversal. | Phase and labelled neighbours are hidden. |
| Retained contact | [Orbit.saved_price](../checks/SpineOrbit.lean#L12115) | At intermediate circuits a matching slot permits free conditional clearing. The isolated bit costs kT times its entropy. | Excludes phase preparation and mechanical work. |
| Repeated contact | [Orbit.gate_peak](../checks/SpineOrbit.lean#L11980) | A first contact reveals direction. At peak memory entropy no follow-up program can distinguish direction. | Binary gate records on a ring of 2m slots, m greater than one. |
| Repeated contact | [Orbit.gate_walk](../checks/SpineOrbit.lean#L11912) | Memory entropy strictly increases through the first circuit. Two circuits restore the whole state. | Independent initial gate readings, memory initially false. |
| Repeated contact | [Orbit.memory_reflection](../checks/SpineOrbit.lean#L11931) | The second circuit retraces the memory distribution of the first in reverse order. | The ring translation closes after m contacts. |
| Repeated contact | [Orbit.walk_price](../checks/SpineOrbit.lean#L11949) | The minimum clearing budget at any step is zero with the ring, or kT times memory entropy alone. | Known initial blank and step count. |
| Repeated contact | [Orbit.memory_bias](../checks/SpineOrbit.lean#L11848) | Parity gives the exact output probability during visits to distinct sites. | Independent identically distributed binary readings. |
| Repeated contact | [Orbit.lap_blind](../checks/SpineOrbit.lean#L11805) | The distribution at a completed circuit is invariant under reflection. | Binary transpositions and a closed translation orbit. |
| Mixed memory | [Orbit.noisy_calibration](../checks/SpineOrbit.lean#L11708) | An attainable record with a different starting weight from the blank is equivalent to a strict clearing advantage from retaining the ring. | Nonempty array, positive search depth, independent memory and distinct neighbours. |
| Mixed memory | [Orbit.supported_blind](../checks/SpineOrbit.lean#L11665) | All follow-up programs are blind exactly when every attainable symbol has the same initial memory probability as the blank. | Positive source entropy. |
| Mixed memory | [Orbit.entropy_direction](../checks/SpineOrbit.lean#L11612) | Directional information is detectable after contact exactly when the memory entropy increases. | Follow-up scans compare opposite advances with a fixed contact preparation. |
| Mixed memory | [Orbit.mixed_info](../checks/SpineOrbit.lean#L11546) | The memory entropy gain equals its mutual information with the ring. | Independent input and a reversible controlled swap. |
| Mixed memory | [Orbit.mixed_clear](../checks/SpineOrbit.lean#L11635) | The extra clearing threshold without the ring equals kT times mutual information. | Clearing to a definite blank, with either the complete ring or no side information. |
| Mixed memory | [Orbit.direction_surcharge](../checks/SpineOrbit.lean#L11693) | Directional detectability is equivalent to a strictly lower clearing threshold with the ring. | Distinct neighbours, same positive bath scale. |
| Mixed memory | [Orbit.mixed_local_balance](../checks/SpineOrbit.lean#L11727) | Initial forward and inverse contact histories have equal probabilities for every local trace test. | Independent initial memory of arbitrary distribution and independent identically distributed ring slots. |
| Inverse contact | [Orbit.calibration_inverse](../checks/SpineOrbit.lean#L11496) | Forward and inverse calibration contacts agree on local traces, differ on a fixed neighbour test and have a conditional clearing bound. | Independent raw records, blank memory, distinct neighbours and positive search depth. |
| Inverse contact | [Orbit.contact_reverse](../checks/SpineOrbit.lean#L11392) | Reflecting the ring conjugates the complete update to its inverse for every step count. | Symmetric translation around a controlled transposition. |
| Inverse contact | [Orbit.contact_law](../checks/SpineOrbit.lean#L11419) | One step creates the neighbour reference from blank memory and leaves the ring distribution invariant. | Independent identically distributed slots. |
| Inverse contact | [Orbit.local_balance](../checks/SpineOrbit.lean#L11444) | Every test of the memory and current slot history agrees in law for the update and its inverse. | Same blank preparation in both experiments. |
| Inverse contact | [Orbit.oriented_probe](../checks/SpineOrbit.lean#L11460) | A designated neighbour reveals direction with a gap of one minus the independent match probability. | One step and a fixed external choice of side. |
| Inverse contact | [Orbit.contact_price](../checks/SpineOrbit.lean#L11475) | Clearing memory with the matching neighbour has zero threshold. With no side information the threshold is kT times one record entropy. | Conditional Landauer model, following one contact. |
| Directional memory | [Orbit.direction_iff](../checks/SpineOrbit.lean#L11249) | All programs and trace tests are blind to direction exactly when the joint starting law is reflection invariant. | Finite ring, same deterministic local program and opposite unit advances. |
| Directional memory | [Orbit.feedback_bound](../checks/SpineOrbit.lean#L11189) | The initial probability imbalance under reflection bounds the directional probability gap. | Controller sees memory and current slot, can write and choose stride. |
| Directional memory | [Orbit.direction_optimal](../checks/SpineOrbit.lean#L11237) | A passive circuit and a likelihood comparison attain the bound. | Full trace and known starting law. |
| Directional memory | [Orbit.independent_feedback](../checks/SpineOrbit.lean#L11202) | Independent memory and independent identically distributed slots give zero directional gap. | Any common program, including overwrites and pauses. |
| Directional memory | [Orbit.reference_marginals](../checks/SpineOrbit.lean#L11270) | Copying the neighbour preserves both separate distributions. | The joint preparation changes. |
| Directional memory | [Orbit.reference_gap](../checks/SpineOrbit.lean#L11325) | The match probability difference is one minus the sum of squared atom probabilities. | Distinct neighbours, initial copy of slot one. |
| Directional memory | [Orbit.calibration_direction](../checks/SpineOrbit.lean#L11350) | The actual calibration histories distinguish direction with a neighbour reference and cannot with independent memory. | Nonempty array and positive search depth. The copy singles out one side. |
| Repeated supply | [Orbit.cycle_records](../checks/SpineOrbit.lean#L11008) | Reading one full circuit in either direction gives independent adaptive records. | One independently prepared tree per slot. The two directions are alternative readings. |
| Repeated supply | [Orbit.supply_period](../checks/SpineOrbit.lean#L10968) | After one circuit the reversible supply returns to its starting state. | Unit step forward or backward on a finite ring. |
| Repeated supply | [Orbit.independent_budget](../checks/SpineOrbit.lean#L11017) | Producing r independent records deterministically requires initial entropy at least r times one record entropy. | Finite source and output alphabets. |
| Repeated supply | [Orbit.sharp_budget](../checks/SpineOrbit.lean#L11026) | A ring prepared directly with independent raw records attains the entropy bound. | This counts initial information and omits preparation costs. |
| Repeated supply | [Orbit.record_separation](../checks/SpineOrbit.lean#L11112) | The probability gap on attainable histories tends to one against independent raw calibration records. | Fixed finite source, positive search depth, nonempty array and access to complete histories. |
| Repeated supply | [Orbit.finite_support_limit](../checks/SpineOrbit.lean#L11072) | Independent histories land in the image of a fixed finite source with vanishing probability. | Fixed finite target alphabet with positive entropy. |
| Reversible calibration | [Orbit.controller_horizon](../checks/SpineOrbit.lean#L10910) | A reversible controller supplies the estimates in the conditional field equivalence. | Prepared independent batches for every possible query, same horizon and calibration assumptions. |
| Reversible calibration | [Orbit.compute_reverse](../checks/SpineOrbit.lean#L10857) | Running the three controlled swaps twice restores every starting state. | A classical permutation, with no energy model for the swaps. |
| Reversible calibration | [Orbit.compute_clean](../checks/SpineOrbit.lean#L10862) | Starting with ready registers returns the source and scratch unchanged and retains the decisions. | Access to the source during uncomputation. |
| Reversible calibration | [Orbit.visit_law](../checks/SpineOrbit.lean#L10833) | The selected records have exactly the adaptive joint law across modes. | Product preparation across branches and modes. |
| Reversible calibration | [Orbit.source_floor](../checks/SpineOrbit.lean#L10902) | The prepared source contains at least the first batch entropy. | Positive search depth. |
| Reversible calibration | [Orbit.reuse_correlated](../checks/SpineOrbit.lean#L10929) | Two reads of one unchanged source cannot supply independent raw histories. | Positive depth and a nonempty array. |
| Search memory | [Orbit.choices_recover](../checks/SpineOrbit.lean#L10672) | The three possible decisions per round determine the inferred biases. | Uses the public schedule and the same starting interval. |
| Search memory | [Orbit.choices_reset](../checks/SpineOrbit.lean#L10678) | Keeping the decisions leaves a divergent cost for clearing the raw gate records. | Nonempty array, fixed positive bath scale and growing search depth. |
| Search memory | [Orbit.search_reset](../checks/SpineOrbit.lean#L10636) | The conclusion holds for every encoder whose log alphabet size grows at most linearly in rounds. | The first batch size grows exponentially under this schedule. |
| Search memory | [Orbit.record_clear](../checks/SpineOrbit.lean#L10609) | Retaining any finite alphabet discounts the first batch bound by at most its log size times kT. | Classical conditional clearing without further side information. |
| Search memory | [Orbit.record_floor](../checks/SpineOrbit.lean#L10600) | The raw tape entropy is at least the entropy of the first batch across all modes. | Positive search depth, independent mode tapes. |
| Search memory | [Orbit.copy_defers](../checks/SpineOrbit.lean#L10690) | An exact copy permits zero immediate cost and defers the full entropy charge to clearing the copy. | Both stages use the same bath and the second keeps no information. |
| Gate records | [Orbit.recorded_horizon](../checks/SpineOrbit.lean#L10537) | The finite gate records give a horizon test equivalent to the field equation. | Fresh batches, independent modes, weak drive and the same geometric and calibration assumptions. |
| Gate records | [Orbit.record_samples](../checks/SpineOrbit.lean#L10528) | Combining the tapes preserves every individual search law. | Product distribution over modes. |
| Gate records | [Orbit.replay_law](../checks/SpineOrbit.lean#L10481) | Reading the recorded bits reproduces the adaptive search probability for every output event. | The gate uses the current midpoint, with zero seed depth and zero drive during calibration. |
| Gate records | [Orbit.draw_event](../checks/SpineOrbit.lean#L10450) | Split the probability of a tape event into the first batch and the conditional remaining history. | Finite binary batches. |
| Sampled field | [Orbit.sampled_horizon](../checks/SpineOrbit.lean#L10390) | Simultaneous energy and information agreement on the finite horizon fan is equivalent to the field equation. | Given horizon field, temperature, calibration, energy match and sampling laws. |
| Sampled field | [Orbit.sampled_unique](../checks/SpineOrbit.lean#L10360) | The limiting pair is unique for each tested direction. | Requires actual finite probability spaces along the drive. |
| Sampled field | [Orbit.joint_risk](../checks/SpineOrbit.lean#L10324) | One probability bound covers both readings in every tested direction. | Fixed finite test set and tolerance, sufficiently weak drive. |
| Sampled field | [Orbit.array_risk](../checks/SpineOrbit.lean#L10268) | Failure of the joint bias bands costs at most the sum of the marginal risks. | Assumes each mode follows the search law. |
| Sampled field | [Orbit.inferred_signal](../checks/SpineOrbit.lean#L10220) | Inferred mode frequencies recover the entropy response. | Both search and contact depths diverge. |
| Sampled field | [Orbit.inferred_flux](../checks/SpineOrbit.lean#L10159) | Inferred mode frequencies recover the energy response. | Bias estimates stay within the shrinking bands. |
| Adaptive search | [Orbit.search_range](../checks/SpineOrbit.lean#L9931) | Every event in the adaptive search has mass between zero and one. | Finite decision tree with a fresh batch at every visited node. |
| Adaptive search | [Orbit.search_total](../checks/SpineOrbit.lean#L9949) | The adaptive tree has total mass one. | Early stops and exhausted budgets both return the current midpoint. |
| Adaptive search | [Orbit.search_risk](../checks/SpineOrbit.lean#L9955) | The probability of any event excluded by the required bias accuracy is at most j/(4mε²). | The starting interval contains the target and the terminal radius covers early stops and exhaustion. |
| Adaptive search | [Orbit.search_certificate](../checks/SpineOrbit.lean#L10018) | The bias error radius is the larger of 64ε and 2⁻⁽ʲ⁺¹⁾. | At most j batches of m independent trials each. |
| Adaptive search | [Orbit.angular_order](../checks/SpineOrbit.lean#L10028) | Increasing bias decreases frequency. | Positive scale and positive lower endpoint. |
| Adaptive search | [Orbit.rate_cover](../checks/SpineOrbit.lean#L10039) | The logarithmic conversion reverses the endpoints. | A finite upper frequency requires a strictly positive lower bias. |
| Adaptive search | [Orbit.adaptive_frequency](../checks/SpineOrbit.lean#L10045) | The frequency interval misses the selected value with probability at most j/(4mε²). | Fresh preparations at each adaptively chosen bias. |
| Adaptive search | [Orbit.search_budget](../checks/SpineOrbit.lean#L10055) | A specified number of trials suffices for a chosen failure budget. | Positive tolerance, scale and batch size. |
| Adaptive search | [Orbit.trial_risk](../checks/SpineOrbit.lean#L10067) | The example schedule makes the cumulative risk no larger than the tolerance. | Batch size grows exponentially with search depth. |
| Adaptive search | [Orbit.trial_shrink](../checks/SpineOrbit.lean#L10079) | Both the bias radius and probability tolerance vanish. | Increasing search depth and batch size together. |
| Adaptive search | [Orbit.sampled_frequency](../checks/SpineOrbit.lean#L10087) | For each positive frequency tolerance the probability of missing it tends to zero. | One fixed mode, word length and scale under the example schedule. |
| Adaptive search | [Orbit.sampled_mode](../checks/SpineOrbit.lean#L10109) | The sampled frequency converges in probability to the exact array frequency. | The array mode satisfies exact sign dephasing. |
| Finite observations | [Orbit.bias_half](../checks/SpineOrbit.lean#L9707) | The selected bias is below one half. | All supported lengths k + 2. |
| Finite observations | [Orbit.power_separation](../checks/SpineOrbit.lean#L9720) | A power difference controls separation from a reference base. | Nonnegative bases and reference at most one. |
| Finite observations | [Orbit.contrast_distance](../checks/SpineOrbit.lean#L9737) | The collision probability controls the bias distance with factor 16. | Trial bias between zero and one. |
| Finite observations | [Orbit.tie_distance](../checks/SpineOrbit.lean#L9761) | Bias error is bounded by 32 times the distance of the tie rate from one half. | Known word length, at least two. |
| Finite observations | [Orbit.tie_ambiguous](../checks/SpineOrbit.lean#L9770) | An estimate within ε of half with error at most ε gives bias error at most 64ε. | This controls bias before the logarithmic conversion. |
| Finite observations | [Orbit.tie_moments](../checks/SpineOrbit.lean#L9780) | Centered binary observations have mean zero and variance at most one quarter. | One binary outcome. |
| Finite observations | [Orbit.tie_covariance](../checks/SpineOrbit.lean#L9791) | Centered observations at distinct indices have zero covariance. | Independent copies. |
| Finite observations | [Orbit.tie_variance](../checks/SpineOrbit.lean#L9802) | The centered count has second moment at most m/4. | m independent observations. |
| Finite observations | [Orbit.tie_tail](../checks/SpineOrbit.lean#L9835) | Any event requiring estimation error at least ε has probability at most 1/(4mε²). | One positive batch size and positive tolerance. |
| Finite observations | [Orbit.false_accept](../checks/SpineOrbit.lean#L9866) | The probability of accepting a trial farther than 64ε from target is bounded. | One fixed trial bias. |
| Finite observations | [Orbit.batch_decision](../checks/SpineOrbit.lean#L9878) | One batch directs the search or bounds both bias error and information shortfall. | Fresh independent preparations. Failure probability at most 1/(4mε²) per batch. |
| Reservoir comparison | [Orbit.tie_undisturbed](../checks/SpineOrbit.lean#L9537) | Discarding the word equality record restores the joint sign-gate output. | Nonselective comparison on an already diagonal auxiliary sector. |
| Reservoir comparison | [Orbit.tie_rate](../checks/SpineOrbit.lean#L9554) | Tie probability equals the bit collision probability raised to the word length. | Two reservoir words of the gate itself. |
| Reservoir comparison | [Orbit.tie_frequency](../checks/SpineOrbit.lean#L9573) | A tie rate of one half selects the mode frequency relative to its scale. | Thermal array mode and specified word length. |
| Reservoir comparison | [Orbit.centre_inside](../checks/SpineOrbit.lean#L9587) | Every midpoint lies strictly inside the physical bias range. | Nondegenerate interval inside the unit interval. |
| Reservoir comparison | [Orbit.tie_side](../checks/SpineOrbit.lean#L9602) | Above half means the trial bias is below the selected value. | Exact tie probability. |
| Reservoir comparison | [Orbit.band_certificate](../checks/SpineOrbit.lean#L9618) | After j comparisons the selected bias lies in an interval of width 2⁻ʲ. | Ideal probabilities and adjustable trial bias. |
| Reservoir comparison | [Orbit.band_limit](../checks/SpineOrbit.lean#L9639) | Midpoints converge to the unique selected bias. | Fixed word length. |
| Reservoir comparison | [Orbit.band_frequency](../checks/SpineOrbit.lean#L9650) | The inferred frequency converges to the selected ratio times the supplied scale. | The finite interval bound concerns bias. |
| Reservoir comparison | [Orbit.tie_gap](../checks/SpineOrbit.lean#L9656) | The tie imbalance bounds the gap between quantum gain and gate mutual information. | Same gate and probe. |
| Reservoir comparison | [Orbit.band_selection](../checks/SpineOrbit.lean#L9663) | Convergence to the array frequency is equivalent to exact sign dephasing. | One mode at a time. |
| Reservoir comparison | [Orbit.tie_interval](../checks/SpineOrbit.lean#L9671) | An error interval can certify a comparison and bound the residual. | An absolute probability error bound is supplied. |
| Reservoir comparison | [Orbit.band_field](../checks/SpineOrbit.lean#L9684) | Limiting frequencies from reservoir comparisons suffice for the conditional field test. | Supplied geometry, temperature, flux, contact limit and agreement with the array frequencies. |
| Data return test | [Orbit.return_projector](../checks/SpineOrbit.lean#L9379) | The prepared data state defines a Hermitian projector. | Square-root amplitudes. |
| Data return test | [Orbit.intact_score](../checks/SpineOrbit.lean#L9390) | The prepared state passes its own projector test with certainty. | No loss of coherence. |
| Data return test | [Orbit.return_collision](../checks/SpineOrbit.lean#L9393) | The return probability equals the sum of squared label probabilities. | The source is pinched by the copied label. |
| Data return test | [Orbit.release_blank](../checks/SpineOrbit.lean#L9410) | Discarding an appended blank register restores the input. | Product preparation. |
| Data return test | [Orbit.copied_data](../checks/SpineOrbit.lean#L9417) | The data register at reset is pinched by the first value. | A retained external copy at tick one. |
| Data return test | [Orbit.score_law](../checks/SpineOrbit.lean#L9446) | The return score equals the collision probability of a single data value. | Two independent values and a blank pointer. |
| Data return test | [Orbit.intact_data](../checks/SpineOrbit.lean#L9452) | The undisturbed eight-step cycle passes the return test with certainty. | The test acts on the data register. |
| Data return test | [Orbit.thermal_score](../checks/SpineOrbit.lean#L9471) | The return score is the k-th power of the bit collision probability. | Data word prepared with the same law as one reservoir word. |
| Data return test | [Orbit.score_dephasing](../checks/SpineOrbit.lean#L9476) | Half return probability is equivalent to exact sign dephasing. | Matched word law and length. |
| Data return test | [Orbit.score_frequency](../checks/SpineOrbit.lean#L9480) | Half return probability selects the oscillator frequency relative to the acceleration scale. | Valid thermal array mode and word length k + 2. |
| Data return test | [Orbit.score_entropy](../checks/SpineOrbit.lean#L9486) | Negative log collision probability bounds Shannon entropy from below. | Finite distribution with positive collision probability. |
| Data return test | [Orbit.selected_entropy](../checks/SpineOrbit.lean#L9504) | Exact dephasing gives half return probability and at least one bit of word entropy. | Matched thermal data. |
| Data return test | [Orbit.reset_test](../checks/SpineOrbit.lean#L9513) | Equal pointer histories can accompany return probabilities one and one half and at least one bit of residual entropy. | The copy is excluded. Measuring the data requires additional access. |
| Record outside the controller | [Orbit.retain_state](../checks/SpineOrbit.lean#L9204) | Tracing out a copy of the active pointer pinches the input by the copied label. | A unitary write into a fresh blank register. |
| Record outside the controller | [Orbit.tick_pointer](../checks/SpineOrbit.lean#L9222) | The visible pointer depends only on the source diagonal. | A supported clock slice. |
| Record outside the controller | [Orbit.retain_run](../checks/SpineOrbit.lean#L9231) | After copying, every later pointer marginal agrees with the undisturbed run. | The external copy stays outside the controller. |
| Record outside the controller | [Orbit.sweep_retained](../checks/SpineOrbit.lean#L9260) | The reversible scan evolves as if the source had been pinched at preparation. | One external copy at any tick. |
| Record outside the controller | [Orbit.retained_reset](../checks/SpineOrbit.lean#L9280) | The visible memory and clock reset. Residual entropy grows strictly exactly for lost nonzero coherences. | A copy at a chosen tick during the first cycle. |
| Record outside the controller | [Orbit.retained_pair](../checks/SpineOrbit.lean#L9305) | Both entropy readings are unchanged by a copy through tick two. | The same stored-control circuit continues. |
| Record outside the controller | [Orbit.first_datum](../checks/SpineOrbit.lean#L9317) | Both programs record the same first value. | The two-slot scan uses index zero for repetition. |
| Record outside the controller | [Orbit.retained_gain](../checks/SpineOrbit.lean#L9323) | The entropy increase in the reduced source equals one data value’s Shannon entropy. | Independent two-slot square-root state and arbitrary quantum control. |
| Record outside the controller | [Orbit.hidden_gain](../checks/SpineOrbit.lean#L9341) | Identical later pointer marginals coexist with an exact hidden reset discrepancy. | Copy the first value at tick one and exclude the copy. |
| Record outside the controller | [Orbit.copied_population](../checks/SpineOrbit.lean#L9363) | The oscillator population estimate is unchanged by the external copy. | The two readings use the same gate parameters and data preparation. |
| Memory controlled scan | [Orbit.sweep_step](../checks/SpineOrbit.lean#L8974) | Each clock transition moves the head by one slot. | An eight-position triangular scan. |
| Memory controlled scan | [Orbit.slide_chain](../checks/SpineOrbit.lean#L8985) | Successive moves compose on the stored control and word. | Fixed source bit during composition. |
| Memory controlled scan | [Orbit.slide_inverse](../checks/SpineOrbit.lean#L9000) | Returning to the departure position undoes the move. | Includes arbitrary initial records. |
| Memory controlled scan | [Orbit.slide_stored](../checks/SpineOrbit.lean#L9007) | Between nonzero positions the control survives and the source bit is irrelevant. | The data word is still available. |
| Memory controlled scan | [Orbit.slide_slot](../checks/SpineOrbit.lean#L9015) | A tick can change only the data slot being crossed. | The selector is a separate register. |
| Memory controlled scan | [Orbit.edge_run](../checks/SpineOrbit.lean#L9043) | Repeating the same unitary produces the prescribed joint states. | Reversible transitions carry each current label to the next. |
| Memory controlled scan | [Orbit.sweep_run](../checks/SpineOrbit.lean#L9084) | The controlled head gives the required clock slices from a blank record. | Independent data prepared with square-root amplitudes. |
| Memory controlled scan | [Orbit.sweep_joint](../checks/SpineOrbit.lean#L9101) | The controller state at each displacement agrees with the direct unitary write. | After tracing out the clock. |
| Memory controlled scan | [Orbit.sweep_reset](../checks/SpineOrbit.lean#L9108) | The full joint state returns after eight ticks. | Undisturbed evolution. |
| Memory controlled scan | [Orbit.sweep_memory](../checks/SpineOrbit.lean#L9114) | The head uses its stored control away from the origin. | Both endpoints must be nonzero. |
| Memory controlled scan | [Orbit.sweep_pair](../checks/SpineOrbit.lean#L9125) | Ticks two and six give the earlier two directional memory entropies. | Comparison with the five-position clock. |
| Memory controlled scan | [Orbit.sweep_population](../checks/SpineOrbit.lean#L9139) | The two-slot scan gives the same population estimate as the direct label schedule. | Two entropy readings. |
| Memory controlled scan | [Orbit.sweep_responses](../checks/SpineOrbit.lean#L9154) | Both reconstructed array responses are unchanged. | Matched drive and baseline protocols. |
| Memory controlled scan | [Orbit.sweep_field](../checks/SpineOrbit.lean#L9160) | The stored-control dynamics yield the conditional horizon field test. | Geometry, calibration, flux and limiting schedules remain inputs. |
| Memory controlled scan | [Orbit.sweep_choice](../checks/SpineOrbit.lean#L9183) | Flipping only the stored control changes the second data value written. | The two source values differ and the second slot is blank. |
| Cyclic controller | [Orbit.perm_entry](../checks/SpineOrbit.lean#L8798) | Permutation conjugation transports both matrix indices. | Finite basis. |
| Cyclic controller | [Orbit.tick_entry](../checks/SpineOrbit.lean#L8805) | Only the current clock slice and the programmed labels have support. | Ready clock and record. |
| Cyclic controller | [Orbit.tick_next](../checks/SpineOrbit.lean#L8820) | One unitary advances both clock and record by one position. | The label function for every site is fixed. |
| Cyclic controller | [Orbit.tick_run](../checks/SpineOrbit.lean#L8841) | Iteration gives the prescribed joint state at every clock site. | Initial site zero. |
| Cyclic controller | [Orbit.tick_return](../checks/SpineOrbit.lean#L8847) | A full circuit restores the prepared state. | Finite clock with no intervening measurements. |
| Cyclic controller | [Orbit.tick_blank](../checks/SpineOrbit.lean#L8852) | A constant initial label gives a product state with a blank record. | Site zero labels every input by the blank. |
| Cyclic controller | [Orbit.tick_read](../checks/SpineOrbit.lean#L8863) | Discarding the clock reproduces the selected measurement dilation. | Joint system and memory retained. |
| Cyclic controller | [Orbit.orbit_blank](../checks/SpineOrbit.lean#L8877) | The switch starts with blank control and data slots. | Five-site program. |
| Cyclic controller | [Orbit.clock_joint](../checks/SpineOrbit.lean#L8890) | The joint controller state is recovered after tracing the clock. | A fixed permutation writes the scheduled label at each site. |
| Cyclic controller | [Orbit.clock_reset](../checks/SpineOrbit.lean#L8899) | The full prepared state recurs after five ticks. | No readout intervention. |
| Cyclic controller | [Orbit.clock_entropy](../checks/SpineOrbit.lean#L8911) | The memory entropy follows the programmed displacement. | Clock and controlled source are traced out. |
| Cyclic controller | [Orbit.orbit_population](../checks/SpineOrbit.lean#L8922) | Two memory entropies on one orbit replace the two displacement settings. | Steps two and three on copies of the same preparation. |
| Cyclic controller | [Orbit.orbit_reading](../checks/SpineOrbit.lean#L8929) | The two entropy readings recover the actual oscillator population. | Positive independent data entropy. |
| Cyclic controller | [Orbit.orbit_responses](../checks/SpineOrbit.lean#L8944) | Clock readings give both finite array responses. | Separate driven and reference preparations. |
| Cyclic controller | [Orbit.orbit_field](../checks/SpineOrbit.lean#L8950) | The cyclic controller reproduces the conditional field test. | Supplied geometry, calibration, flux and limiting schedules. |
| Quantum controller | [Orbit.record_marginal](../checks/SpineOrbit.lean#L8667) | Tracing the source after a unitary write gives the diagonal record law. | A blank pointer and a deterministic basis label. |
| Quantum controller | [Orbit.record_product](../checks/SpineOrbit.lean#L8675) | Independent quantum inputs give product diagonal populations. | A tensor product input. |
| Quantum controller | [Orbit.record_control](../checks/SpineOrbit.lean#L8681) | Routing by the control leaves the independent data law unchanged. | A deterministic binary selector. |
| Quantum controller | [Orbit.controller_entropy](../checks/SpineOrbit.lean#L8698) | The entropy of the physical record equals the predicted switch entropy. | A measurement dilation for a specified displacement and a fresh independent word. |
| Quantum controller | [Orbit.gate_control](../checks/SpineOrbit.lean#L8707) | The excited branch weight is the feedback pointer population. | The gate retains all other coordinates. |
| Quantum controller | [Orbit.gate_record_entropy](../checks/SpineOrbit.lean#L8721) | A joint quantum write gives the same record entropy as the sampled law calculation. | The extra data have square-root amplitudes and the record starts blank. |
| Quantum controller | [Orbit.gate_population](../checks/SpineOrbit.lean#L8733) | Two directional output entropies give the normalized price reading. | Population recovery requires positive data entropy. |
| Quantum controller | [Orbit.quantum_readings](../checks/SpineOrbit.lean#L8757) | Both finite array responses can be read from output memory entropies. | Two displacement settings and the zero-drive reference. |
| Quantum controller | [Orbit.controller_field](../checks/SpineOrbit.lean#L8764) | Memory readings from the joint circuit give the conditional Einstein field test. | Given geometry, temperature, calibration, flux and limiting schedules. |
| Oscillator control | [Orbit.price_population](../checks/SpineOrbit.lean#L8566) | Two directional clearing thresholds recover the excited population. | Known bath and independent data with positive entropy. Excited maps to true. |
| Oscillator control | [Orbit.scan_population](../checks/SpineOrbit.lean#L8586) | The decoded finite sign-gate label reproduces the observed rotated population. | At the level of outcome distributions. |
| Oscillator control | [Orbit.scan_exact](../checks/SpineOrbit.lean#L8606) | Driven and undriven readings recover the energy and entropy responses exactly. | Same feedback and contact depth for both readings. Known mode energies. |
| Oscillator control | [Orbit.switch_field](../checks/SpineOrbit.lean#L8617) | The field equation is equivalent to the area test reconstructed from directional clearing thresholds. | Supplied spacetime field, temperature match, calibration, flux match and diverging feedback and contact depths. |
| Oscillator control | [Orbit.oscillator_bias](../checks/SpineOrbit.lean#L8638) | The wired selector bias is the initial population contrast times cos(2x). | The excited label selects the positive branch. |
| Oscillator control | [Orbit.oscillator_arrow](../checks/SpineOrbit.lean#L8651) | The oscillator contrast and rotation angle fix the signed entropy difference. | The recorded law drives the switch with an independent data word. |
| Stored control | [Orbit.selector_cancel](../checks/SpineOrbit.lean#L8415) | The control update is its own inverse. | A binary source and register. |
| Stored control | [Orbit.switch_group](../checks/SpineOrbit.lean#L8428) | The controlled head moves compose and reverse exactly. | Source bit held fixed during the run. |
| Stored control | [Orbit.switch_memory](../checks/SpineOrbit.lean#L8438) | Away from the origin the stored control determines routing without consulting the source bit. | Both endpoints away from zero. |
| Stored control | [Orbit.switch_record](../checks/SpineOrbit.lean#L8449) | Departing the origin writes the control and the corresponding data prefix. | Blank control and word. |
| Stored control | [Orbit.tagged_entropy](../checks/SpineOrbit.lean#L8462) | A retained tag contributes its entropy plus the mean conditional record entropy. | The tag and input data start independent. |
| Stored control | [Orbit.switch_split](../checks/SpineOrbit.lean#L8492) | The combined entropy includes both oppositely routed branches. | The record includes the selector. Nonzero displacement. |
| Stored control | [Orbit.switch_arrow](../checks/SpineOrbit.lean#L8513) | The signed entropy difference equals the selector bias times (t − 1)H. | Independent source values, 1 ≤ t ≤ m. |
| Stored control | [Orbit.switch_balance](../checks/SpineOrbit.lean#L8524) | Equal directional entropies are equivalent to equal selector weights. | Positive data entropy, 1 < t ≤ m. |
| Stored control | [Orbit.switch_clear](../checks/SpineOrbit.lean#L8536) | The source clearing threshold subtracts the entropy of the controlled record. | The complete record is retained. |
| Stored control | [Orbit.switch_price](../checks/SpineOrbit.lean#L8546) | The reverse minus forward clearing threshold equals kT times the signed entropy difference. | The same bath and record protocol in both directions. |
| Directional records | [Orbit.head_cancel](../checks/SpineOrbit.lean#L8250) | Each configuration of controlled swaps is self-inverse. | A finite word of record slots. |
| Directional records | [Orbit.head_group](../checks/SpineOrbit.lean#L8261) | Head displacements compose by addition and reverse exactly. | Two supplied label functions and a blank symbol. |
| Directional records | [Orbit.head_local](../checks/SpineOrbit.lean#L8268) | A unit move leaves every slot away from the crossing unchanged. | Slots are addressed by distance from the origin. |
| Directional records | [Orbit.head_read](../checks/SpineOrbit.lean#L8281) | Tracing the word removes coherences between inputs with different recorded prefixes. | Initial pointer word is blank. |
| Directional records | [Orbit.head_budget](../checks/SpineOrbit.lean#L8309) | The recorded prefix entropy fixes the threshold for clearing the source given that prefix. | Coherent square-root preparation and conditional clearing. |
| Directional records | [Orbit.head_mirror](../checks/SpineOrbit.lean#L8325) | Exchanging the two label functions reverses the entropy profile. | The sign depends on the coupling. |
| Directional records | [Orbit.head_direction](../checks/SpineOrbit.lean#L8333) | Each slot has the same marginal in both directions. Full record entropies are mH and H. | Independent source values versus repeated access to one value. |
| Directional records | [Orbit.head_product](../checks/SpineOrbit.lean#L8359) | Applying separate functions to independent coordinates preserves independence. | Finite product law. |
| Directional records | [Orbit.head_growth](../checks/SpineOrbit.lean#L8373) | At distance t the two reduced entropies are tH and H. | Distances 1 through m. The two sides use different source correlations. |
| Pointer recurrence | [Orbit.travel_group](../checks/SpineOrbit.lean#L8120) | Integer pointer translations compose and reverse by changing the sign. | A bilateral line with label-dependent velocity. |
| Pointer recurrence | [Orbit.line_trace](../checks/SpineOrbit.lean#L8132) | The site sum gives the input at zero and removes coherences between distinct velocities otherwise. | One initially occupied site. The trace is an entrywise sum. |
| Pointer recurrence | [Orbit.line_rewind](../checks/SpineOrbit.lean#L8143) | The inverse translation recovers the full initial matrix. | Access to the pointer is required. |
| Pointer recurrence | [Orbit.bit_trace](../checks/SpineOrbit.lean#L8154) | Every nonzero step gives the same two-sector pinching. | Velocities zero and one on the integer line. |
| Pointer recurrence | [Orbit.ring_trace](../checks/SpineOrbit.lean#L8161) | The reduced input returns at multiples of N. Other steps give binary pinching. | N-site ring with a diagonal pointer state. |
| Pointer recurrence | [Orbit.ring_window](../checks/SpineOrbit.lean#L8177) | One finite phase average reproduces every line reading before step N. | Agreement concerns the reduced system. The finite pointer recurs. |
| Pointer recurrence | [Orbit.line_budget](../checks/SpineOrbit.lean#L8192) | The same residual state and clearing threshold apply at every nonzero step of either sign. | One bit of transfer information and the existing clearing model. |
| Pointer recurrence | [Orbit.line_history](../checks/SpineOrbit.lean#L8212) | No decoder of all the nonzero reduced states recovers every input. | Positive label entropy for one preparation. No pointer access or interventions. |
| Reversible pointer | [Orbit.write_reversible](../checks/SpineOrbit.lean#L7976) | The full write is its own inverse. | The pointer remains accessible for reversal. |
| Reversible pointer | [Orbit.write_basis](../checks/SpineOrbit.lean#L7983) | A blank pointer receives the chosen transfer label and the battery returns to zero. | Basis input and a prepared blank. |
| Reversible pointer | [Orbit.write_unitary](../checks/SpineOrbit.lean#L7991) | The full operation is unitary, conserves energy and restores every joint matrix on repetition. | All pointer levels have equal energy. |
| Reversible pointer | [Orbit.written_entry](../checks/SpineOrbit.lean#L8014) | The pointer indices select the labels of both matrix indices. | Initial battery and pointer are ready. |
| Reversible pointer | [Orbit.written_return](../checks/SpineOrbit.lean#L8026) | Ignoring the pointer reproduces the earlier pinching and reversal. | The controlled swap records only a function of charge. |
| Reversible pointer | [Orbit.written_pointer](../checks/SpineOrbit.lean#L8041) | The pointer marginal is diagonal with the transfer label distribution. | Arbitrary input density matrix. |
| Reversible pointer | [Orbit.write_obstruction](../checks/SpineOrbit.lean#L8064) | No decoder of the remaining joint system and battery recovers every input. | A preparation gives positive label entropy and the pointer is inaccessible. |
| Reversible pointer | [Orbit.written_budget](../checks/SpineOrbit.lean#L8089) | The same interaction gives global recovery, the pointer distribution, residual entropy and the conditional clearing threshold. | Square-root preparation and the existing clearing model. |
| Record survival | [Orbit.return_joint](../checks/SpineOrbit.lean#L7848) | Reversing the step restores the battery and removes system coherences across retained labels. | A copy of a function of charge is outside the reversal and traced out. |
| Record survival | [Orbit.retained_entropy](../checks/SpineOrbit.lean#L7859) | Entropy after grouping a coherent input equals the Shannon entropy of the group label. | Square-root amplitudes. Group sizes may differ. |
| Record survival | [Orbit.reuse_budget](../checks/SpineOrbit.lean#L7893) | The next entropy gain equals conditional transfer entropy and fixes the model’s clearing threshold. | Same involution, retained function and initially coherent system. |
| Record survival | [Orbit.reuse_shortfall](../checks/SpineOrbit.lean#L7933) | Both outward strokes give identical marginals. The second balance misses by kT times retained entropy. | Positive ladder spacing and balanced first stroke. Reversal returns the first energy transfer. |
| Reflected ladder | [Orbit.ladder_heat](../checks/SpineOrbit.lean#L7729) | Mean charge gain equals level spacing times mean rung displacement. | A reflected finite ladder and a battery starting at zero. |
| Reflected ladder | [Orbit.rung_separates](../checks/SpineOrbit.lean#L7740) | Every input has a distinct transfer. | Positive level spacing. |
| Reflected ladder | [Orbit.ladder_read](../checks/SpineOrbit.lean#L7758) | One interaction gives the phase average, the battery distribution and an entropy increase of H(p). | Coherent square-root preparation. |
| Reflected ladder | [Orbit.ladder_spacing](../checks/SpineOrbit.lean#L7781) | Balance selects a unique candidate spacing T H(p)/D. | Fixed population law and positive mean displacement D. The candidate must be positive. |
| Reflected ladder | [Orbit.ladder_field](../checks/SpineOrbit.lean#L7790) | Einstein’s equation is equivalent to spacing times displacement equalling T H(p) on each null pencil. | Supplied measurer field, flux identification and entropy–area match. |
| Reflected ladder | [Orbit.passive_drift](../checks/SpineOrbit.lean#L7815) | Nonincreasing populations give nonpositive mean displacement. | Reflection of the ladder. |
| Reflected ladder | [Orbit.passive_obstruction](../checks/SpineOrbit.lean#L7833) | The battery falls strictly short of T times entropy gain. | Nonincreasing populations, positive temperature, spacing and population entropy. |
| Transfer record | [Orbit.transfer_marginal](../checks/SpineOrbit.lean#L7600) | The reduced battery state is diagonal with the input distribution of energy transfers. | Finite involution and sharp initial charge. |
| Transfer record | [Orbit.transfer_system](../checks/SpineOrbit.lean#L7637) | Grouping the input by transfer before permutation gives the reduced system output. | Coherences within one transfer survive. |
| Transfer record | [Orbit.transfer_budget](../checks/SpineOrbit.lean#L7644) | The entropy of that battery record bounds system entropy gain. The clearing budget bounds both. Equality requires both steps to be tight. | Clearing uses a specified retained function and bath. |
| Transfer record | [Orbit.transfer_contrast](../checks/SpineOrbit.lean#L7680) | The same two output marginals permit full or zero system entropy gain. | Distinct transfers per input and coherent versus dephased preparation. |
| Transfer phases | [Orbit.energy_unitary](../checks/SpineOrbit.lean#L7413) | Each phase rotation generated by the specified energies is unitary | Finite basis and real energies |
| Transfer phases | [Orbit.transfer_echo](../checks/SpineOrbit.lean#L7428) | The transfer phase factors into opposite energy rotations and two applications of the system permutation | Involutive permutation and diagonal energy |
| Transfer phases | [Orbit.half_zero](../checks/SpineOrbit.lean#L7471) | Equal mixing of unchanged and half-turned matrices cancels one off-diagonal entry | Nonzero difference between the two phase frequencies |
| Transfer phases | [Orbit.gap_keeps](../checks/SpineOrbit.lean#L7481) | Every averaging step preserves entries within an equal-frequency class | Arbitrary finite sequence of times |
| Transfer phases | [Orbit.gap_kills](../checks/SpineOrbit.lean#L7489) | A single matching half-turn in the sequence suffices to kill an entry | Unequal frequencies |
| Transfer phases | [Orbit.gap_average](../checks/SpineOrbit.lean#L7499) | Finite binary averaging gives the exact reduced reservoir channel | One half-turn per distinct positive transfer gap and a sharp starting reservoir level |
| Transfer phases | [Orbit.gap_fixed](../checks/SpineOrbit.lean#L7520) | The reduced matrix is invariant under every transfer phase rotation | Constructed reservoir channel |
| Transfer phases | [Orbit.transfer_readout](../checks/SpineOrbit.lean#L7549) | Every additive phase-invariant readout faithful on stationary matrices gives the reservoir result | Invariance for the whole family of transfer phases |
| Transfer phases | [Orbit.transfer_spine](../checks/SpineOrbit.lean#L7570) | Energy conservation, exact finite averaging, readout uniqueness and the strict entropy criterion hold together | Finite diagonal energy and reversible involution, sharp reservoir level and the stated readout assumptions |
| Energy reservoir | [Orbit.battery_ready](../checks/SpineOrbit.lean#L7164) | A ready reservoir records the energy difference of the chosen transition | Finite system and specified diagonal energy |
| Energy reservoir | [Orbit.battery_involution](../checks/SpineOrbit.lean#L7169) | The reservoir and system return to their input after two steps | Involutive system permutation |
| Energy reservoir | [Orbit.battery_energy](../checks/SpineOrbit.lean#L7192) | System and reservoir energy sum is unchanged on each basis state | Reservoir levels are signed energy differences about a common reference |
| Energy reservoir | [Orbit.basis_unitary](../checks/SpineOrbit.lean#L7207) | The matrix of the finite injective basis map is unitary | Finite basis |
| Energy reservoir | [Orbit.battery_pinching](../checks/SpineOrbit.lean#L7237) | Ignoring the reservoir removes precisely the coherences between distinct transfers | Sharp initial reservoir level and the constructed permutation |
| Energy reservoir | [Orbit.battery_entropy](../checks/SpineOrbit.lean#L7270) | Reduced von Neumann entropy grows strictly iff the input has coherence across different transfers | Density matrix input and sharp initial reservoir level |
| Energy reservoir | [Orbit.battery_average](../checks/SpineOrbit.lean#L7293) | The reduced channel equals a complete phase average after the system permutation | Periodic phases must distinguish exactly the energy-transfer classes |
| Energy reservoir | [Orbit.share_unitary](../checks/SpineOrbit.lean#L7309) | The joint sharing operation is unitary and commutes with the total energy operator | Any specified diagonal energy on the visible and auxiliary registers and a matched finite reservoir |
| Energy reservoir | [Orbit.reservoir_span](../checks/SpineOrbit.lean#L7340) | The reservoir needs at least twice the number of tail slots times the single-copy energy range | Every basis input, common initial charge, identical additive energies and degenerate auxiliary slots |
| Energy reservoir | [Orbit.charge_span](../checks/SpineOrbit.lean#L7350) | The constructed reservoir fits inside the matching interval | Single-copy energies lie between the stated extrema |
| Energy reservoir | [Orbit.clock_span](../checks/SpineOrbit.lean#L7372) | The required span diverges and its product with squared drive tends to twice the affine rate times the gap | Positive fixed energy range, reference budget and the normalized matched-path model |
| Reversible sharing | [Orbit.share_involution](../checks/SpineOrbit.lean#L6960) | Applying the classical sharing operation twice restores the entire input | One auxiliary slot per tail entry |
| Reversible sharing | [Orbit.share_law](../checks/SpineOrbit.lean#L6988) | The visible output has exactly the shared-copy distribution | Independent input draws and blank auxiliary slots |
| Reversible sharing | [Orbit.share_energy](../checks/SpineOrbit.lean#L6997) | Every additive visible observable has unchanged expectation | One term per visible copy, excluding interactions and auxiliary costs |
| Reversible sharing | [Orbit.hidden_entropy](../checks/SpineOrbit.lean#L7013) | An injective realization leaves exactly m times the single-copy entropy conditional on the visible output | m + 1 independent draws become replicas of one draw. The auxiliary alphabet must accommodate the conditional entropy |
| Reversible sharing | [Orbit.auxiliary_reset](../checks/SpineOrbit.lean#L7034) | The conditional clearing threshold is kT times the missing entropy | The visible batch remains available during clearing |
| Reversible sharing | [Orbit.sharing_price](../checks/SpineOrbit.lean#L7049) | For finite gate pointers the auxiliary threshold equals m individual array reset prices | Independent modes and m + 1 independent copies |
| Reversible sharing | [Orbit.sharing_clock](../checks/SpineOrbit.lean#L7075) | The auxiliary reset threshold diverges at the same leading rate as the independent batch price | Reference energy budget and normalized matched path in the current model |
| Reversible sharing | [Orbit.sharing_balance](../checks/SpineOrbit.lean#L7109) | Restoring the auxiliary marginal consumes exactly the missing visible entropy in mutual information | Any reversible permutation with the given input and output marginals |
| Reversible sharing | [Orbit.fresh_obstruction](../checks/SpineOrbit.lean#L7130) | A reversible operation producing the shared law cannot restore an initially independent auxiliary distribution | At least two independent positive-entropy draws and no additional system |
| Joint records | [Orbit.joint_ledger](../checks/SpineOrbit.lean#L6755) | The two clearing thresholds apply to one encoder of the entire batch | Deterministic encoder, finite source and code, no additional side information at final clearing |
| Joint records | [Orbit.joint_capacity](../checks/SpineOrbit.lean#L6769) | The thresholds sum to the original entropy price. Deferred cost is at most kT times log code size | Finite joint record at fixed bath temperature |
| Joint records | [Orbit.joint_threshold](../checks/SpineOrbit.lean#L6815) | Clearing both stages is affordable exactly at or above the source entropy price | Same bath for both stages |
| Joint records | [Orbit.copy_marginals](../checks/SpineOrbit.lean#L6783) | Every individual copy has the same distribution in the independent and fully shared constructions | Coordinate projection of either classical distribution |
| Joint records | [Orbit.copy_prices](../checks/SpineOrbit.lean#L6806) | Independent entropy grows linearly while fully shared entropy equals one copy | Nonempty batch |
| Joint records | [Orbit.array_entropy](../checks/SpineOrbit.lean#L6831) | One array of independent mode pointers has the contact address price | Finite gate settings and product law across modes |
| Joint records | [Orbit.independent_price](../checks/SpineOrbit.lean#L6836) | Independent batches have exactly the additive address price even with joint clearing | Product law across modes and copies |
| Joint records | [Orbit.shared_limit](../checks/SpineOrbit.lean#L6882) | The fully shared joint reset price approaches one array baseline | Growing batch of replicas of one draw |
| Joint records | [Orbit.joint_growth](../checks/SpineOrbit.lean#L6849) | Bounded immediate clearing forces both deferred price and log code size to diverge | Independent growing batches and arbitrary finite deterministic joint encoders |
| Joint records | [Orbit.joint_scale](../checks/SpineOrbit.lean#L6892) | Squared drive times deferred price approaches the scaled count limit times the baseline | Independent batches, converging scaled count and bounded immediate clearing |
| Joint records | [Orbit.joint_clock](../checks/SpineOrbit.lean#L6923) | The normalized affine rate fixes the leading deferred price for independent records. Shared records retain a bounded joint price | Reference energy budget, matched path, normalized current dynamics and a choice of joint law |
| Retained records | [Orbit.pointer_observed](../checks/SpineOrbit.lean#L6543) | The finite sign gate’s moved pointer has the observed contact distribution | No exact tuning required |
| Retained records | [Orbit.pointer_price](../checks/SpineOrbit.lean#L6554) | Summed individual pointer entropy prices equal the address price | Finite gate settings and a common bath |
| Retained records | [Orbit.pointer_clear](../checks/SpineOrbit.lean#L6569) | Immediate clearing is priced by entropy lost after keeping a deterministic side record | Binary pointer and conditional clearing rule |
| Retained records | [Orbit.retained_clear](../checks/SpineOrbit.lean#L6575) | Clearing the retained record alone costs its entropy times the bath factor | No further side information |
| Retained records | [Orbit.joint_clear](../checks/SpineOrbit.lean#L6584) | Clearing both stages is affordable exactly at the original pointer threshold or above | Two separate stages with the same bath |
| Retained records | [Orbit.copy_ledger](../checks/SpineOrbit.lean#L6611) | An exact copy permits zero immediate cost and carries the whole deferred price | Per-mode copy with later separate clearing |
| Retained records | [Orbit.finite_clearance](../checks/SpineOrbit.lean#L6623) | Full address pricing is necessary and sufficient for separately clearing every pointer and side record | Deterministic per-mode records and additive budgets |
| Retained records | [Orbit.retention_required](../checks/SpineOrbit.lean#L6686) | A bounded immediate budget eventually requires every side map to distinguish both outcomes | Growing batches, same deterministic bit map per mode across copies at each drive |
| Retained records | [Orbit.retention_cost](../checks/SpineOrbit.lean#L6705) | The total deferred clearing threshold grows without bound | Nonempty design, separate resets and bounded immediate budget |
| Retained records | [Orbit.retained_clock](../checks/SpineOrbit.lean#L6721) | The affine count ratio with bounded immediate clearing requires lossless per-bit retention and divergent deferred cost | Energy-priced batches, matched path, normalized current law and additive reset model |
| Reset costs | [Orbit.address_positive](../checks/SpineOrbit.lean#L6383) | The undriven limiting address charge is positive | Nonempty design and positive bath temperature |
| Reset costs | [Orbit.address_limit](../checks/SpineOrbit.lean#L6392) | The sum of individual address reset thresholds tends to a direction-independent baseline | Finite controller and contact depths diverging in the weak-drive limit |
| Reset costs | [Orbit.address_split](../checks/SpineOrbit.lean#L6409) | Full address price equals undriven price plus the incremental reset charge | Same controller and contact depth at nonzero drive |
| Reset costs | [Orbit.full_limit](../checks/SpineOrbit.lean#L6430) | Excitation plus separately charged full reset tends to the same positive baseline for nonempty arrays | Separate additive accounting |
| Reset costs | [Orbit.full_rate](../checks/SpineOrbit.lean#L6438) | Drive squared times the affordable count tends to zero | Full independent charge and fixed positive budget |
| Reset costs | [Orbit.full_plateau](../checks/SpineOrbit.lean#L6451) | The affordable count eventually equals m for every fixed direction | Budget strictly between m and m + 1 multiples of the baseline |
| Reset costs | [Orbit.extra_limit](../checks/SpineOrbit.lean#L6462) | Incremental reset changes the common coefficient of the information response | Matched vector and fixed bath |
| Reset costs | [Orbit.full_information](../checks/SpineOrbit.lean#L6473) | The sum of individual gate information readings tends to zero | Every positive fixed budget, including threshold values, with full independent resets |
| Reset costs | [Orbit.extra_clock](../checks/SpineOrbit.lean#L6491) | Adding incremental contact reset costs preserves the affine count ratio | Fixed bath, matched path, normalized current model and positive budget |
| Reset costs | [Orbit.reset_comparison](../checks/SpineOrbit.lean#L6512) | Incremental pricing recovers the affine rate while full pricing eventually gives ratio one | Separate additive charges and budget strictly between consecutive positive multiples of baseline |
| Gate counts | [Orbit.batch_affordable](../checks/SpineOrbit.lean#L6192) | The floor count is the largest affordable integer for sufficiently weak drive | Positive budget and positive limiting response, additive expected excitation costs |
| Gate counts | [Orbit.batch_remainder](../checks/SpineOrbit.lean#L6202) | Unused budget is less than one more gate’s cost | Identically priced copies and sufficiently weak drive |
| Gate counts | [Orbit.batch_spend](../checks/SpineOrbit.lean#L6212) | Maximum affordable counts spend the full budget in the limit | Per-copy cost is drive squared times a response with positive finite limit |
| Gate counts | [Orbit.batch_growth](../checks/SpineOrbit.lean#L6355) | The affordable count grows beyond every fixed integer | Fixed positive budget and positive limiting response |
| Gate counts | [Orbit.matched_limits](../checks/SpineOrbit.lean#L6247) | The limiting information and energy are positive and proportional on each matched path | Axis scan and nonzero matched probes |
| Gate counts | [Orbit.batch_information](../checks/SpineOrbit.lean#L6266) | Saturating the reference energy budget is equivalent to reaching the reference sum of gate information | Sums of individual readings at one label, with arbitrary drive-dependent integer counts |
| Gate counts | [Orbit.batch_clock](../checks/SpineOrbit.lean#L6279) | Spending the reference budget in the limit is equivalent to attaining the affine rate in scaled counts | Current model, matched path and unit initial scale |
| Gate counts | [Orbit.packing_ratio](../checks/SpineOrbit.lean#L6296) | The ratio of affordable counts tends to the inverse ratio of limiting costs | Same positive budget for both counts |
| Gate counts | [Orbit.ratio_clock](../checks/SpineOrbit.lean#L6313) | The ratio of affordable counts at a label and the origin approaches the affine clock rate | Any common positive budget, fixed label and normalized current profile |
| Gate counts | [Orbit.packing_spine](../checks/SpineOrbit.lean#L6332) | The corrected field profile gives the common count ratio limit and reference information sum | Axis scan, proposed dynamics, matched paths, weak drive and additive costs |
| Affine registration | [Orbit.reference_connection](../checks/SpineOrbit.lean#L5989) | The connection along the coordinate time line is the profile derivative times the identity | Time-dependent conformal metric in four dimensions |
| Affine registration | [Orbit.reference_scale](../checks/SpineOrbit.lean#L6011) | Parallel transport scales the initial vector by exp(f(0) − f(t)) | Transport along the reference coordinate line |
| Affine registration | [Orbit.matched_parallel](../checks/SpineOrbit.lean#L6034) | Parallelism of a matched path tests the current scale | Axis calibration, positive power, nonzero rate, normalized direction and current dynamics |
| Affine registration | [Orbit.clock_flux_iff](../checks/SpineOrbit.lean#L6059) | Parallel transport is equivalent to constancy of affine rate times limiting gate energy | Matched path, positive rate and trial conformal profile |
| Affine registration | [Orbit.flux_unique](../checks/SpineOrbit.lean#L6096) | The unique differentiable clock with zero origin and calibrated constant product is the affine clock | Positive scan, matched path, current law and unit initial scale |
| Affine registration | [Orbit.reference_unique](../checks/SpineOrbit.lean#L6129) | The compatible profiles are exactly the reconstructed profile plus arbitrary constants | Parallel transport of one nonzero matched ray in the time-dependent conformal class |
| Affine registration | [Orbit.clock_metric](../checks/SpineOrbit.lean#L6142) | The clock rate fixes the scale of the symmetric form vanishing on matched vectors | Identify minus the reference component with the affine clock rate |
| Affine registration | [Orbit.flux_spine](../checks/SpineOrbit.lean#L6159) | All matched paths select the same calibrated clock, whose rate fixes the metric used in the field equation | Proposed current dynamics, axis scan, transport law, clock calibration and metric convention |
| Axis calibration | [Orbit.axis_shape](../checks/SpineOrbit.lean#L5772) | Axis and pair-sum tests characterize the spatial quadratic response | Four channels, one designated reference, additive pair responses and equal spatial power in the weak-drive limit |
| Axis calibration | [Orbit.axis_scan](../checks/SpineOrbit.lean#L5815) | The axis calibration and the earlier null scan with a rest test are equivalent | Diverging feedback and contact depth |
| Axis calibration | [Orbit.match_cone](../checks/SpineOrbit.lean#L5828) | Nonzero vectors matching the reference information are exactly the null vectors | Positive axis calibration, reference threshold P times the squared reference component |
| Axis calibration | [Orbit.match_metric](../checks/SpineOrbit.lean#L5842) | A symmetric form vanishing on all matched directions is a scalar multiple of the Minkowski form | The scalar may vanish until a normalization is imposed |
| Axis calibration | [Orbit.orientation_from_continuity](../checks/SpineOrbit.lean#L5870) | The reference component retains its initial sign along a continuous nonzero null path | Continuity over the label line and no zero vectors |
| Axis calibration | [Orbit.matched_path_iff](../checks/SpineOrbit.lean#L5895) | Each matched initial vector has exactly one path, scaled by the reconstructed current wave | Continuous reference component, spatial current drive, matched readings and the current law |
| Axis calibration | [Orbit.readings_metric](../checks/SpineOrbit.lean#L5922) | The normalized form fitting the readings equals the coordinate metric of the conformal chart | The normalization fixes minus the reference component times the signal to the reference power |
| Axis calibration | [Orbit.measured_spine](../checks/SpineOrbit.lean#L5947) | One axis calibration and a current trajectory link ray transport, gate information, energy, the fitted metric and the corrected field | Four channels, positive power and rate, chosen hidden direction, proposed current and transport rules and metric normalization |
| Current transport | [Orbit.current_projection](../checks/SpineOrbit.lean#L5515) | Projecting the current equations yields the visible and hidden derivatives | Positive spatial response, normalized hidden direction and autonomous current law |
| Current transport | [Orbit.current_dynamics](../checks/SpineOrbit.lean#L5535) | The scale reconstructed from the hidden projection has the visible current as derivative | Nonzero rate and strictly positive reconstructed squared scale |
| Current transport | [Orbit.current_smooth](../checks/SpineOrbit.lean#L5556) | The reconstructed scale is smooth to every order | Follows by differentiating the closed projected equations |
| Current transport | [Orbit.current_frame](../checks/SpineOrbit.lean#L5582) | Initial spatial agreement propagates to all labels | Current law with spatial frame response |
| Current transport | [Orbit.current_profile](../checks/SpineOrbit.lean#L5598) | A normalized smooth profile realizes the original currents | Nonzero rate, spatial response and normalized hidden direction |
| Current transport | [Orbit.normalized_current](../checks/SpineOrbit.lean#L5614) | Every exchange array with unit initial scale satisfies the current equations | Same design, hidden direction and nonzero rate |
| Current transport | [Orbit.current_iff](../checks/SpineOrbit.lean#L5635) | The current law is equivalent to existence of a unique normalized profile realizing the exchange | Within this spatial response class at fixed nonzero rate and hidden direction |
| Current transport | [Orbit.spatial_drive](../checks/SpineOrbit.lean#L5657) | The current matrix acts on every spatial component by one scalar | Spatial frame and initial alignment |
| Current transport | [Orbit.transport_iff](../checks/SpineOrbit.lean#L5668) | A transported null ray is exactly the reconstructed scale times its initial vector | Current-driven spatial derivative, null preservation and unchanged time orientation |
| Current transport | [Orbit.current_spine](../checks/SpineOrbit.lean#L5708) | The same current path produces a normalized profile, limiting information and energy on transported rays, and the corrected field | Positive reference scan and rate, normalized hidden direction, proposed current and transport laws, weak-drive limit |
| Information scan | [Orbit.scan_shape](../checks/SpineOrbit.lean#L5332) | Null information readings and one zero timelike reading characterize the spatial response and its power | Fixed fan in four dimensions, weak drive with diverging feedback and contact depth |
| Information scan | [Orbit.shape_capacity](../checks/SpineOrbit.lean#L5354) | Three visible dimensions leave n − 3 independent invisible currents per column. A normalized hidden direction exists exactly when n > 3 | Positive power and spatial response shape |
| Information scan | [Orbit.scan_criterion](../checks/SpineOrbit.lean#L5380) | The changing history admits a positive-rate exchange array exactly when n > 3 and the full fitted curve passes | Positive information scan, three distinct levels of the exact limiting history and known mode count |
| Information scan | [Orbit.scan_response](../checks/SpineOrbit.lean#L5399) | One conformal ray and the reference scan determine the excitation tensor | Supplied temperature, normalization, area scale and probe convention |
| Information scan | [Orbit.scan_energy](../checks/SpineOrbit.lean#L5413) | The ray history predicts limiting energy along every conformal probe | Information scan, temperature and exact limiting signal |
| Information scan | [Orbit.scan_source](../checks/SpineOrbit.lean#L5424) | The unique source with the specified metric variation is the trace reversal of the scan response | Positive area scale and the adopted variation rule |
| Information scan | [Orbit.scan_coupling](../checks/SpineOrbit.lean#L5443) | The coupled matter term loses its dependence on the area scale | Positive fitted rate and power, calibrated coupling and measured source |
| Information scan | [Orbit.scan_field](../checks/SpineOrbit.lean#L5471) | Scan and passing full history determine the conformal profile and the corrected field equation | Assumes four-dimensional conformal probes, positive scan power, changing signal and exact curve test |
| Curve criterion | [Orbit.curve_forward](../checks/SpineOrbit.lean#L5127) | Every exchange traces a fixed curve of squared velocity against squared inverse scale | Smooth scalar exchange |
| Curve criterion | [Orbit.curve_product](../checks/SpineOrbit.lean#L5145) | The energy test forces velocity times the acceleration error to vanish | Exact curve at every point |
| Curve criterion | [Orbit.curve_flat](../checks/SpineOrbit.lean#L5166) | Where acceleration error is nonzero its derivative vanishes | Smooth profile and exact curve |
| Curve criterion | [Orbit.curve_converse](../checks/SpineOrbit.lean#L5186) | The full curve implies the scalar equations even at zero velocity | Smooth nonconstant inverse scale, exact energy identity |
| Curve criterion | [Orbit.curve_array](../checks/SpineOrbit.lean#L5211) | Some offset and balance fit exactly iff an array realization exists at that rate | Changing gate history, positive power, spatial shape, chosen normalized hidden direction and limiting gate regime |
| Curve criterion | [Orbit.curve_field](../checks/SpineOrbit.lean#L5228) | The fitted balance and rate fix the cosmological term and calibration for the corrected field | Full energy curve, positive rate and area scale, compatible spatial response and changing gate history |
| Curve criterion | [Orbit.curve_fit](../checks/SpineOrbit.lean#L5254) | Three distinct levels and velocities recover the rate, offset and balance | Positive scalar exchange rate |
| Curve criterion | [Orbit.gate_criterion](../checks/SpineOrbit.lean#L5273) | The fitted full curve passes iff some positive-rate exchange array realizes the same profile | Three distinct gate levels, known power, compatible spatial response, chosen normalized hidden direction and exact limiting history |
| Curve criterion | [Orbit.gate_prediction](../checks/SpineOrbit.lean#L5297) | The measured curve supplies the parameters in the corrected field equation | Positive power and area scale, spatial shape, changing gate history and full fitted curve test |
| Curve criterion | [Orbit.frame_excluded](../checks/SpineOrbit.lean#L5309) | The original positive-gain flow fails the fitted curve test | Global changing profile, positive power and limiting gate measurements |
| Finite readings | [Orbit.energy_slope](../checks/SpineOrbit.lean#L4934) | The secant slope of v² against w² equals a² − a(h₁ + h₂) | Scalar exchange and distinct levels |
| Finite readings | [Orbit.three_levels](../checks/SpineOrbit.lean#L4943) | Two secant slopes give the rate squared without a second derivative | Three pairwise distinct levels and their instantaneous velocities |
| Finite readings | [Orbit.fit_limit](../checks/SpineOrbit.lean#L4959) | The fitted squared rate converges as the levels and velocities converge | Three distinct limiting levels |
| Finite readings | [Orbit.sampled_wave](../checks/SpineOrbit.lean#L4974) | One normalized gate reading approaches the inverse scale | Positive power, diverging feedback and contact depth at weak drive |
| Finite readings | [Orbit.sample_speed](../checks/SpineOrbit.lean#L4987) | A forward difference of normalized gate readings approaches the velocity | The weak-drive threshold may depend on the sampling interval |
| Finite readings | [Orbit.noisy_samples](../checks/SpineOrbit.lean#L5009) | Estimated levels and velocities converge under additive errors in the recovered scale | Both errors and their first difference quotients must vanish |
| Finite readings | [Orbit.six_fit](../checks/SpineOrbit.lean#L5041) | Six scale readings recover rate squared, hidden amplitude at the first point and the cosmological term in the limit | Positive scalar exchange rate, convergent levels and velocities, three distinct levels |
| Finite readings | [Orbit.six_gate](../checks/SpineOrbit.lean#L5068) | Gate readings also recover the positive rate and the calibration for fixed c | Array exchange, positive parameters, known power, ordered limits and vanishing scale and slope errors |
| Finite readings | [Orbit.finite_gate](../checks/SpineOrbit.lean#L5089) | All four estimates simultaneously meet any positive tolerance with nonzero denominators | Sufficiently small spacing then sufficiently weak drive under the same assumptions, with no explicit cutoff |
| Gate history | [Orbit.history_iff](../checks/SpineOrbit.lean#L4769) | The limiting gate signal L equals the inverse scale squared times array power | One conformal ray, diverging feedback and contact depth in the weak-drive limit |
| Gate history | [Orbit.history_wave](../checks/SpineOrbit.lean#L4783) | The normalized square root of the signal recovers the inverse scale | Known positive power |
| Gate history | [Orbit.history_accel](../checks/SpineOrbit.lean#L4788) | Normalized second derivative measures a² − 2ah | Scalar exchange and recovered inverse scale |
| Gate history | [Orbit.history_square](../checks/SpineOrbit.lean#L4794) | Two distinct signal levels and local second derivatives determine a² | Exact history, positive power and scalar exchange |
| Gate history | [Orbit.history_mode](../checks/SpineOrbit.lean#L4802) | Recovered scale and a nonzero signed rate determine h | Exact second derivative under scalar exchange |
| Gate history | [Orbit.history_calibration](../checks/SpineOrbit.lean#L4810) | For fixed positive c the inferred η is the unique positive calibration | Positive exchange rate and power, exact nonconstant history |
| Gate history | [Orbit.history_field](../checks/SpineOrbit.lean#L4830) | Recovered rate and hidden projection supply the corrected field equation | Positive rate and c, compatible array law, nonconstant limiting gate history |
| Gate history | [Orbit.history_reverse](../checks/SpineOrbit.lean#L4849) | Reversal preserves the inferred rate squared and reverses the signed slope | Reversed profile and mirrored sample points |
| Gate history | [Orbit.history_static](../checks/SpineOrbit.lean#L4871) | The same constant gate history admits every rate | Compatible spatial array with a normalized hidden direction and unit inverse scale |
| Gate history | [Orbit.history_lambda](../checks/SpineOrbit.lean#L4895) | An inferred cosmological term equals three times the conserved balance | Positive rate and power, exact changing record |
| Gate history | [Orbit.history_prediction](../checks/SpineOrbit.lean#L4907) | The field equation uses the reconstructed cosmological term, calibration and correction | Assumes the array dynamics, spatial response, conformal chart and an exact changing history |
| Exchange limits | [Orbit.exchange_offset](../checks/SpineOrbit.lean#L4638) | The difference h − aw² stays constant | Scalar exchange law |
| Exchange limits | [Orbit.exchange_bound](../checks/SpineOrbit.lean#L4647) | The inverse scale has a uniform upper bound | Scalar exchange at nonzero rate |
| Exchange limits | [Orbit.bounded_clock](../checks/SpineOrbit.lean#L4659) | A bounded inverse scale permits endless affine registration | Global profile with a positive upper bound on w² |
| Exchange limits | [Orbit.array_clocks](../checks/SpineOrbit.lean#L4682) | Both orientations permit endless registration | Global array exchange at nonzero rate, positive power, spatial shape and normalized hidden direction |
| Exchange limits | [Orbit.exchange_turn](../checks/SpineOrbit.lean#L4709) | At some point the inverse scale has nonpositive second derivative | Global scalar exchange at nonzero rate, including stationary profiles |
| Exchange limits | [Orbit.exchange_deficit](../checks/SpineOrbit.lean#L4720) | At one event the correction has negative density and negative null contraction, and the area response is nonpositive | Global nonzero exchange and positive area scale, fixed frame and test ray |
| Exchange limits | [Orbit.array_gap](../checks/SpineOrbit.lean#L4738) | The limiting gate information strictly exceeds the uncorrected area prediction somewhere | Global calibrated nonzero array exchange, positive parameters, spatial shape, normalized hidden direction and diverging feedback and contact depth |
| Array exchange | [Orbit.unit_exists](../checks/SpineOrbit.lean#L4469) | A normalized direction invisible to all frame readings exists | Positive gain and power, compatible frame flow, more than three modes |
| Array exchange | [Orbit.hidden_modes](../checks/SpineOrbit.lean#L4521) | Weighted projection recovers the hidden amplitude | Normalized invisible direction and positive power |
| Array exchange | [Orbit.lift_law](../checks/SpineOrbit.lean#L4547) | Every scalar exchange lifts to array currents with the same hidden amplitude | Isotropic spatial response, positive power and a chosen normalized hidden direction |
| Array exchange | [Orbit.array_reduction](../checks/SpineOrbit.lean#L4563) | Two current projections recover the scalar exchange dynamics | Proposed array law with the same response and normalization assumptions |
| Array exchange | [Orbit.lift_load](../checks/SpineOrbit.lean#L4585) | Scaled load per spatial column equals v² + h² | For the constructed lift, which has no additional hidden offsets |
| Array exchange | [Orbit.array_field](../checks/SpineOrbit.lean#L4601) | One stress correction from the hidden projection accounts for both the field equation and the area discrepancy | Array law, spatial response, normalized direction, calibrated rate, gate source and diverging feedback and contact depth |
| Array exchange | [Orbit.array_bounce](../checks/SpineOrbit.lean#L4617) | Array currents realize the bounce and its load, and violate the original flow law | Requires a compatible positive gain and power design with more than three modes |
| Continuous exchange | [Orbit.exchange_conserved](../checks/SpineOrbit.lean#L4268) | The squared velocity plus squared hidden amplitude minus the squared scaled wave stays constant. | Proposed scalar exchange law. The conserved difference is indefinite. |
| Continuous exchange | [Orbit.exchange_reverse](../checks/SpineOrbit.lean#L4278) | Reversing time preserves the exchange law with the hidden amplitude even under reversal. | This specifies the reversal convention for the added variable. |
| Continuous exchange | [Orbit.exchange_continuity](../checks/SpineOrbit.lean#L4335) | The extra density obeys the homogeneous continuity equation with the exchange flux. | The gravitational coupling is absorbed in this extra source. |
| Continuous exchange | [Orbit.exchange_field](../checks/SpineOrbit.lean#L4349) | The corrected field equation holds with Λ equal to three times the conserved difference. | Requires the spatial response shape and the calibrated rate. |
| Continuous exchange | [Orbit.exchange_area](../checks/SpineOrbit.lean#L4439) | The same correction controls the discrepancy between sign-gate correlations and area. | Weak-drive limit and diverging feedback and contact lengths. |
| Continuous exchange | [Orbit.bounce_law](../checks/SpineOrbit.lean#L4309) | The log-cosh profile with hidden amplitude a times the squared inverse scale solves the exchange law. | An explicit symmetric trajectory. |
| Continuous exchange | [Orbit.bounce_clocks](../checks/SpineOrbit.lean#L4378) | An endless affine registrar exists in each orientation. | Two clock witnesses. No preferred direction follows. |
| Continuous exchange | [Orbit.bounce_stress](../checks/SpineOrbit.lean#L4401) | The profile satisfies a zero-Λ field equation with an extra term scaling as the inverse fourth power of the scale factor. | The trace-reversed gate source alone omits this term. |
| Continuous exchange | [Orbit.bounce_density](../checks/SpineOrbit.lean#L4430) | The extra source has strictly negative time-time component at the turn. | Positive characteristic rate. This concerns the correction alone. |
| Current exchange | [Orbit.reflect_target](../checks/SpineOrbit.lean#L4087) | A reflection maps equal-load column vectors to each other. | The normal uses both vectors. |
| Current exchange | [Orbit.switch_laws](../checks/SpineOrbit.lean#L4105) | Applying the same exchange twice restores all columns and each weighted load is preserved. | The time column is left unchanged. |
| Current exchange | [Orbit.boundary_exchange](../checks/SpineOrbit.lean#L4131) | A hidden spatial load can be mapped to the visible currents of an expanding solution with the same weighted load. | More than three modes. The operator is chosen from the endpoints. |
| Current exchange | [Orbit.fixed_term_clock](../checks/SpineOrbit.lean#L4195) | With the gate source, an endless clock exists in some orientation exactly when Λ is zero. | Normalized active frame solutions satisfying the field equation. |
| Current exchange | [Orbit.switch_obstruction](../checks/SpineOrbit.lean#L4208) | A pair of solutions with and without an endless orientation cannot share one Λ under the fixed gate source. | Applies to any such pair, independently of the reflection. |
| Current exchange | [Orbit.offset_required](../checks/SpineOrbit.lean#L4228) | The change in squared initial slope fixes the difference between metric offsets required for a common Λ. | Each branch solves the profile equation. This is an endpoint comparison. |
| Hidden rotation | [Orbit.turn_undo](../checks/SpineOrbit.lean#L3877) | The opposite angle undoes the rotation of the two hidden columns. | The angle is supplied. |
| Hidden rotation | [Orbit.spin_readout](../checks/SpineOrbit.lean#L3901) | The visible currents agree at every time for every angle schedule. | Both starting offsets must lie in the readout kernel, as must the unchanged columns. |
| Hidden rotation | [Orbit.pair_load](../checks/SpineOrbit.lean#L3923) | The combined squared load splits into constant hidden load and twice the profile contribution. | The load in an individual column can vary. |
| Hidden rotation | [Orbit.spin_law](../checks/SpineOrbit.lean#L3951) | The rotated current satisfies a driven differential equation with a quarter-turn term. | The angular velocity is the derivative of the chosen phase. |
| Hidden rotation | [Orbit.stationary_iff](../checks/SpineOrbit.lean#L3974) | The original frame law holds exactly when the rotated offsets stay constant. | A nontrivial rotation needs an added interaction. |
| Hidden rotation | [Orbit.hidden_oscillator](../checks/SpineOrbit.lean#L3992) | Above three modes a hidden rotation can run at a selected array frequency with unchanged readout. | The mode index is chosen externally. The combined load still tracks the wave. |
| Hidden rotation | [Orbit.rotating_field](../checks/SpineOrbit.lean#L4024) | The clock and field tests use the same signed projection after rotation. | Uses a base frame solution, the same profile and the prescribed energy variation. |
| Hidden currents | [Orbit.current_split](../checks/SpineOrbit.lean#L3674) | Every current equals the profile-driven current plus a constant offset invisible to the coupling rows. | Active normalized coupling scales with positive gain. |
| Hidden currents | [Orbit.shift_currents](../checks/SpineOrbit.lean#L3691) | Adding a stationary invisible offset preserves the same frame evolution. | The shift lies in the readout kernel in each column. |
| Hidden currents | [Orbit.hidden_dimension](../checks/SpineOrbit.lean#L3738) | For n modes the spatial readout has rank three and kernel dimension n − 3. | Per column in an active four-dimensional frame model. |
| Hidden currents | [Orbit.load_split](../checks/SpineOrbit.lean#L3704) | Weighted squared current equals the hidden load plus squared wave velocity divided by T p. | Spatial columns only. |
| Hidden currents | [Orbit.projected_clock](../checks/SpineOrbit.lean#L3796) | An endless orientation exists exactly when the visible initial load equals the gain. | Subtract the stationary hidden load first. |
| Hidden currents | [Orbit.projected_field](../checks/SpineOrbit.lean#L3805) | The calibrated field fixes Λ by the visible deficit for any finite array size. | The specified variation fixes the source offset. |
| Hidden currents | [Orbit.arbitrary_hidden](../checks/SpineOrbit.lean#L3841) | Any nonnegative extra load is possible with identical design and geometry above three modes. | The construction uses a constant offset and no separate bound on the currents. |
| Clock and curvature | [Orbit.profile_source](../checks/SpineOrbit.lean#L3516) | Metric variation of the measured energy response uniquely gives its trace reversal for any profile. | Requires all directional energy limits and the specified variation rule. |
| Clock and curvature | [Orbit.profile_necessity](../checks/SpineOrbit.lean#L3571) | The field equation forces the profile equation through one null contraction. | Uses the active frame law and fixed source prescription. |
| Clock and curvature | [Orbit.deficit_field](../checks/SpineOrbit.lean#L3591) | The field equation is equivalent to gain calibration and Λ = −3 T p Δ. | Normalized three-mode frame solution with the source fixed by metric variation. |
| Clock and curvature | [Orbit.term_clock](../checks/SpineOrbit.lean#L3620) | The deficit contribution is nonpositive and vanishes exactly when one direction has an endless registrar. | This is a property of the specified model and source. |
| Clock and curvature | [Orbit.metric_shift](../checks/SpineOrbit.lean#L3635) | Adding a constant metric multiple to stress shifts Λ by the coupling times that constant. | The shifted source need not satisfy the original variation rule. |
| Clock and curvature | [Orbit.finite_field_window](../checks/SpineOrbit.lean#L3641) | For each N a full field solution allows N writes at unit rate with negative Λ and no endless clock. | The profile, initial currents and Λ vary with N. |
| Finite registration | [Orbit.persistent_deficit](../checks/SpineOrbit.lean#L3354) | The difference between the local saturation threshold and the weighted current load is constant. | Three modes, positive gain and response, and a normalized global frame solution. |
| Finite registration | [Orbit.finite_turn](../checks/SpineOrbit.lean#L3390) | A translated symmetric profile has no endless affine clock in either direction. | The derivative vanishes at the turning point for a positive characteristic rate. |
| Finite registration | [Orbit.turning_budget](../checks/SpineOrbit.lean#L3400) | The affine interval up to the turning point is at least the coordinate interval. | The turning point lies at nonnegative coordinate time. |
| Finite registration | [Orbit.long_finite](../checks/SpineOrbit.lean#L3425) | For any N a calibrated triad solution can complete at least N writes by time N with neither endless orientation. | The service rate is one. The initial solution varies with N. |
| Finite registration | [Orbit.writes_bound](../checks/SpineOrbit.lean#L3462) | The number of writes times the saturation deficit has a fixed upper bound. | Uses a finite-rate registrar starting at zero work. |
| Clock orientation | [Orbit.initial_projection](../checks/SpineOrbit.lean#L3188) | At the normalized origin every spatial column gives the same signed current projection. | The projection is minus the initial profile derivative. |
| Clock orientation | [Orbit.clock_sign](../checks/SpineOrbit.lean#L3193) | Negative and positive extremal currents select opposite clock directions. | Requires a normalized global frame solution with positive gain and response. |
| Clock orientation | [Orbit.minimal_load](../checks/SpineOrbit.lean#L3229) | With three modes the squared projection equals temperature times response power times weighted current load. | Uses the orthogonality forced at minimum spatial rank. |
| Clock orientation | [Orbit.minimal_clock](../checks/SpineOrbit.lean#L3272) | The initial load is at most the gain. Equality is equivalent to an endless clock in exactly one direction. | Three modes in the four-dimensional model. |
| Clock orientation | [Orbit.initial_field](../checks/SpineOrbit.lean#L3291) | At saturation the signed projection chooses the orientation for the area law and expanding field solution. | The initial state and gain calibration remain inputs. |
| Clock orientation | [Orbit.symmetric_no_clock](../checks/SpineOrbit.lean#L3325) | An explicit symmetric triad satisfies the calibrated area series with no endless clock either way. | The initial spatial loads are zero. Finite registration remains possible. |
| Current bounds | [Orbit.current_change](../checks/SpineOrbit.lean#L3013) | The change in weighted squared current equals the gain times the change in squared inverse scale. | Each spatial column separately obeys the identity. |
| Current bounds | [Orbit.current_branch](../checks/SpineOrbit.lean#L3055) | A spatial column returns below a fixed bound arbitrarily late exactly on the expanding branch. | Positive gain and response, normalized global profile and a chosen future direction. |
| Current bounds | [Orbit.current_clock](../checks/SpineOrbit.lean#L3087) | This recurrence condition is equivalent to the existence of an endless affine registrar. | The clock is an existence result. |
| Current bounds | [Orbit.finite_drawdown](../checks/SpineOrbit.lean#L3099) | A finite limiting drop in weighted squared current must equal the gain. | The initial squared current can include a persistent component. |
| Current bounds | [Orbit.current_criterion](../checks/SpineOrbit.lean#L3133) | One limiting current drop is equivalent to both the clock condition and the area series. | The target depends on the specified entropy density, pencil weight and temperature. |
| Current bounds | [Orbit.current_field](../checks/SpineOrbit.lean#L3147) | The calibrated current drop selects expansion and the conserved zero-Λ field solution. | Assumes the frame law and trace-reversed source. |
| Current bounds | [Orbit.arbitrary_drawdown](../checks/SpineOrbit.lean#L3164) | The same three-probe design supports every positive limiting drop as the gain varies. | The current law with free gain cannot determine the area calibration. |
| Frame dynamics | [Orbit.reverse_frame](../checks/SpineOrbit.lean#L2842) | Reversing the profile and negating the reversed currents preserves the flow. | The spatial projector is fixed in advance. |
| Frame dynamics | [Orbit.frame_shape](../checks/SpineOrbit.lean#L2880) | The entropy response is proportional to the spatial projector and fixes the profile equation. | One scalar wave drives every component and the gain is positive. |
| Frame dynamics | [Orbit.flow_observations](../checks/SpineOrbit.lean#L2895) | The directional scan and zero time-axis response follow from the current law. | The current coefficients use the limiting oscillator energy weights. |
| Frame dynamics | [Orbit.flow_area_iff](../checks/SpineOrbit.lean#L2907) | The area series holds exactly when twice the entropy density times pencil weight, gain and temperature equals one. | Requires positive coupling and nonzero response. |
| Frame dynamics | [Orbit.one_area](../checks/SpineOrbit.lean#L2983) | The origin test on one normalized ray is equivalent to the full time series. | The profile is normalized at zero. The test is an exact weak-drive limit. |
| Frame dynamics | [Orbit.flow_field](../checks/SpineOrbit.lean#L2923) | The calibrated flow gives the area series, expanding profile, continuity and the field equation with zero cosmological constant. | Uses a future affine clock with unbounded registration and the trace-reversed source. |
| Frame dynamics | [Orbit.triad_flow](../checks/SpineOrbit.lean#L2959) | Three equal-length spatial probes support explicit currents and an endless clock for any positive gain. | This construction chooses the expanding branch. |
| Conformal chart | [Orbit.origin_balance](../checks/SpineOrbit.lean#L2685) | A common directional coefficient on the origin fan determines balance throughout the null cone. | Finite feedback and increasing contact depth in the weak-drive limit. |
| Conformal chart | [Orbit.rest_test](../checks/SpineOrbit.lean#L2705) | Vanishing excitation response along the time axis is equivalent to spatial coupling rows. | The time axis is an additional non-null probe. |
| Conformal chart | [Orbit.series_iff](../checks/SpineOrbit.lean#L2726) | One null direction along the time axis suffices for the conformal profile equation. | The area relation holds at every conformal time. |
| Conformal chart | [Orbit.chart_source](../checks/SpineOrbit.lean#L2756) | Metric variation of the measured energy tensor gives its trace reversal. | Uses all probe directions to identify the symmetric tensor. |
| Conformal chart | [Orbit.chart_field](../checks/SpineOrbit.lean#L2781) | The profile is linear in conformal time and its conserved source solves Einstein’s equation at zero cosmological constant. | Four-dimensional conformal chart, active origin scan, zero time-axis response, area series and endless future registration. |
| Conformal chart | [Orbit.triad_tests](../checks/SpineOrbit.lean#L2803) | Three equal-length spatial probes satisfy the chart tests for arbitrary initial detunings. | Uses the constructed expanding profile. |
| Sign gate | [Orbit.sign_flux_exact](../checks/SpineOrbit.lean#L2591) | The sign gate leaves the measured excitation flux unchanged at every depth. | This compares diagonal populations only. |
| Sign gate | [Orbit.flip_decomposition](../checks/SpineOrbit.lean#L2483) | A qubit with the same diagonal and real coherence multiplier is a mixture of a pinched state and a phase conjugate. | The multiplier has absolute value at most one. |
| Sign gate | [Orbit.residual_cost](../checks/SpineOrbit.lean#L2503) | The entropy still available from pinching is at most the absolute coherence multiplier times the original gain. | Uses convexity of pinching gain for the two-state mixture. |
| Sign gate | [Orbit.sign_gap](../checks/SpineOrbit.lean#L2520) | The missing mutual information lies between zero and the absolute residual times the full entropy gain. | Finite sign gate with the specified reservoir and rotated probe. |
| Sign gate | [Orbit.moving_information](../checks/SpineOrbit.lean#L2556) | The scaled mutual information approaches the selected response at arbitrary relative rates. | Both feedback steps and contact depth diverge as drive tends to zero. |
| Sign gate | [Orbit.gate_field](../checks/SpineOrbit.lean#L2619) | Energy and mutual information from the same sign interaction give the finite fan field criterion. | Requires the horizon field, calibration, bath identification and limiting flux match. |
| Feedback | [Orbit.moving_ground](../checks/SpineOrbit.lean#L2272) | The ground probability tends to one minus the limiting odds. | The limiting odds lie strictly between zero and one. Each run has constant odds. |
| Feedback | [Orbit.moving_last](../checks/SpineOrbit.lean#L2298) | The final spent probe approaches the selected excited population. | Contact depth diverges as the odds converge. |
| Feedback | [Orbit.running_base](../checks/SpineOrbit.lean#L2371) | Finite feedback sets the contact odds and approaches the exact sign bias from any starting detuning. | The word length and update rule are given. |
| Feedback | [Orbit.running_heat](../checks/SpineOrbit.lean#L2383) | The excitation response approaches the selected energy form. | The same iterate sets frequency and preparation odds. |
| Feedback | [Orbit.running_reset](../checks/SpineOrbit.lean#L2397) | The excess reset response approaches the selected entropy form times kT. | Driven and idle runs share the finite controller state. |
| Feedback | [Orbit.running_field](../checks/SpineOrbit.lean#L2414) | The finite fan criterion survives simultaneous feedback, contact and weak-drive limits. | Requires the field, calibration, bath identification and limiting flux match. |
| Null directions | [Orbit.finite_field](../checks/SpineOrbit.lean#L2202) | A finite set of directions per point suffices for the flux hypothesis and area criterion for Einstein’s equation. | Requires exact limits, the supplied field and one responsive calibration per point. |
| Null directions | [Orbit.fan_flux](../checks/SpineOrbit.lean#L2164) | The energy form agrees with scaled stress up to a metric term exactly when the flux tests pass. | The tests use null directions. |
| Null directions | [Orbit.fan_area](../checks/SpineOrbit.lean#L2172) | The entropy form agrees with scaled Ricci up to a metric term exactly when the excess reset area tests pass. | Uses a positive bath scale and increasing contact depth. |
| Null directions | [Orbit.tensor_unique](../checks/SpineOrbit.lean#L2237) | One more contraction fixes a symmetric tensor given its metric ambiguity. | Requires independent data in a non-null direction. |
| Drive | [Orbit.least_reset](../checks/SpineOrbit.lean#L2038) | The ring threshold is the least feasible reset budget. | The earlier record remains available. |
| Drive | [Orbit.contact_load](../checks/SpineOrbit.lean#L2009) | The first recorded outcome has binary entropy given by the rotated population. | One spent probe with a two-label measurement. |
| Drive | [Orbit.contact_excess](../checks/SpineOrbit.lean#L2043) | The driven threshold minus the idle threshold equals kT times the quantum entropy gain. | Compare equal contact depths at the same bath. |
| Drive | [Orbit.raw_diverges](../checks/SpineOrbit.lean#L2053) | The absolute threshold divided by squared drive tends to infinity. | Contact depth diverges and the limiting population is mixed. |
| Drive | [Orbit.excess_limit](../checks/SpineOrbit.lean#L2084) | The sum of excess thresholds per squared drive converges to the entropy quadratic form times kT. | Separate resets for a finite array with prescribed rows and frequencies. |
| Drive | [Orbit.calibrated_iff](../checks/SpineOrbit.lean#L2098) | Agreement with excitation energy in one responsive direction fixes the bath energy scale. | A row must have nonzero projection on the test direction. |
| Drive | [Orbit.excess_field](../checks/SpineOrbit.lean#L2114) | The excess reset area test is equivalent to Einstein’s equation. | Supplied horizon field, bath identification, calibration and flux matching. |
| Horizon construction | [Orbit.device_info](../checks/SpineOrbit.lean#L1588) | The ring’s conditional information equals the increase in sequential outcome entropy. | The ring size is the product of used sector counts through the stop step. |
| Horizon construction | [Orbit.device_heat](../checks/SpineOrbit.lean#L1597) | The model’s write process exports zero heat throughout the selected interval. | Tight endpoints, initially blank ring, no reuse or preparation charge. |
| Horizon construction | [Orbit.reserve_minimal](../checks/SpineOrbit.lean#L1645) | The starting capacity is the smallest consistent with the endpoint entropy bounds and prescribed area change. | Capacity here means a real entropy allowance. It can differ from log register size. |
| Horizon construction | [Orbit.realize_mergeFree](../checks/SpineOrbit.lean#L1732) | No two supported input pairs merge during the interval. | Safe ring construction and matched flux. |
| Horizon construction | [Orbit.realize_tight](../checks/SpineOrbit.lean#L1726) | The threshold for clearing the later address while keeping the earlier one equals crossing flux. | A reversible emitter timed to match history information. |
| Horizon construction | [Orbit.saturation_balance](../checks/SpineOrbit.lean#L1762) | Both endpoint allowances are filled exactly when the local ledger balances. | Minimal starting allowance and a schedule matched to crossing flux. |
| Horizon construction | [Orbit.scheduled_field](../checks/SpineOrbit.lean#L1829) | Einstein balance is equivalent to filling both endpoint allowances on every null pencil. | Supplied region in dimension at least three, with a matching schedule at each point. |
| Horizon construction | [Orbit.reading_iff](../checks/SpineOrbit.lean#L1805) | A reading exists exactly when every null crossing flux is nonnegative. | Fitting a one-step outcome law separately to each flux is allowed. No area test is imposed. |
| Horizon construction | [Orbit.calibrated_price](../checks/SpineOrbit.lean#L1877) | The fitted reading attains the entropy bound, writes at zero heat and resets at crossing flux. | Input distribution chosen from nonnegative flux. Reset retains an earlier address. |
| Horizon construction | [Orbit.one_balances](../checks/SpineOrbit.lean#L1859) | The same schedule fits every member of a positive-flux family but only one fills both allowances. | Local three-dimensional tensor example with identity stress and Ricci equal to a scalar multiple of the identity. |
| Horizon construction | [Orbit.local_iff](../checks/SpineOrbit.lean#L1931) | A schedule admits a local matched, saturated model exactly when its entropy growth is quadratic on the null cone. | The constructive direction chooses local units and equal stress and Ricci matrices. No metric or conservation law is constructed. |
| Horizon construction | [Orbit.unbounded_ring](../checks/SpineOrbit.lean#L1975) | Positive growth forces arbitrarily large register sizes on rescaled null vectors. | The quadratic test allows arbitrary positive rescaling. This is not a bound for normalized directions. |
| Readable history | [Orbit.blank_slice](../checks/SpineOrbit.lean#L1138) | The quantum block at a path address equals the unnormalized sequential measurement branch. | Blank ring, supported schedule and arbitrary intervening system unitaries. |
| Readable history | [Orbit.read_law](../checks/SpineOrbit.lean#L1195) | The diagonal readout law is the encoded sequential outcome distribution. | The ring starts blank and addresses stay distinct throughout the prefix. |
| Readable history | [Orbit.read_entropy](../checks/SpineOrbit.lean#L1216) | The ring reading has exactly the Shannon entropy of the complete outcome sequence. | The encoding is injective on positive probability words. |
| Readable history | [Orbit.register_law](../checks/SpineOrbit.lean#L1423) | The classical update process reproduces the quantum ring reading at each protected step. | A classical displacement update and an independent initial blank. |
| Readable history | [Orbit.register_decodes](../checks/SpineOrbit.lean#L1442) | The classical register recovers every supported previous word. | Protected address schedule up to the stated depth. |
| Readable history | [Orbit.write_heat](../checks/SpineOrbit.lean#L1465) | Each protected write exports zero heat in the constructed process. | Tight second-law endpoints and initially blank storage. No preparation cost included. |
| Readable history | [Orbit.charge_later](../checks/SpineOrbit.lean#L1481) | The exact reset threshold equals bath energy times the accumulated conditional information. | An earlier classical address survives. The later one is cleared. |
| Readable history | [Orbit.split_bounds](../checks/SpineOrbit.lean#L1495) | The readable record entropy increment lies between correlation growth and the information in lost registrations. | Two preparations of the same shift schedule on a supplied quantum horizon reading. |
| Readable history | [Orbit.affordable](../checks/SpineOrbit.lean#L1301) | The crossing flux meets the separate endpoint reset threshold. | Comparison on a null pencil. This does not allocate the same energy twice. |
| Readable history | [Orbit.read_tight](../checks/SpineOrbit.lean#L1379) | The reset threshold equals crossing flux when the cut can decode past outcomes and emitters are reversible. | Decoder required on supported histories at every charged step. |
| Readable history | [Orbit.read_field](../checks/SpineOrbit.lean#L1333) | Einstein balance is equivalent to an area law for the readable entropy increment. | Region of dimension at least three, supplied readings and tight endpoint reset price. |
| Register reuse | [Orbit.reuse](../checks/SpineOrbit.lean#L731) | The system marginal agrees with the measured history at every protected step. | A diagonal initial register and a schedule that prevents later shifts from cancelling earlier distinctions. |
| Register reuse | [Orbit.safe_schedule](../checks/SpineOrbit.lean#L787) | Successive place values based on the number of used labels give such a schedule. | The ring size is a multiple of the product of those counts. |
| Register reuse | [Orbit.minimum_ring](../checks/SpineOrbit.lean#L865) | The smallest safe ring has one position for every combination of step labels. | Requires separation of all label sequences, even combinations with zero probability. |
| Register reuse | [Orbit.blind_register](../checks/SpineOrbit.lean#L921) | A uniform register remains uniform after every step regardless of the shift schedule. | Initially independent register, system unitaries and controlled translations. |
| Register reuse | [Orbit.hidden_history](../checks/SpineOrbit.lean#L941) | A single register realizes every reduced phase state through the target depth with a constant register marginal. | Minimum safe size and a uniform initial register. |
| Register reuse | [Orbit.accumulated](../checks/SpineOrbit.lean#L1027) | Mutual information equals the system entropy change since the initial product state. | Uniform register and reversible joint dynamics. No schedule restriction. |
| Register reuse | [Orbit.monotone_prefix](../checks/SpineOrbit.lean#L1060) | Mutual information never decreases while the schedule protects successive distinctions. | Finite protected interval. Equality is possible. |
| Register reuse | [Orbit.area_capacity](../checks/SpineOrbit.lean#L993) | Entropy density times area change is bounded by the log of the ratio of final to initial register capacities. | Phase entropy–area matching and the finite measurement history. |
| Register reuse | [Orbit.correlation_field](../checks/SpineOrbit.lean#L1046) | Einstein balance is equivalent to an area law for the change in system–register mutual information. | Supplied measured geometry, quantum readings and both gaps closed, with one finite register per null pencil. |
| Cyclic pointer | [Orbit.effective_average](../checks/SpineOrbit.lean#L406) | Tracing out the translated pointer gives the full phase average for its Fourier mode. | Finite cyclic pointer with a diagonal initial state independent of the system. |
| Cyclic pointer | [Orbit.recurrence](../checks/SpineOrbit.lean#L414) | The unobserved pointer and system regain the original reduced system state after one full cycle. | Repeated translation on the same pair with no intermediate interventions. |
| Cyclic pointer | [Orbit.identifies](../checks/SpineOrbit.lean#L421) | A measurement partition is realized exactly when its classes agree with equal net displacements. | Equality of channels on all matrices, including coincident displacements after wraparound. |
| Cyclic pointer | [Orbit.joint_label](../checks/SpineOrbit.lean#L343) | The joint diagonal law of displacement and pointer reading is a shifted copy of the input pointer law weighted by sector probability. | The displacement is the recorded sector, which may contain many basis states. |
| Cyclic pointer | [Orbit.mixed_state](../checks/SpineOrbit.lean#L577) | The entire reduced pointer state stays uniform for every system input. | Uniform initial pointer. Joint correlations can remain. |
| Cyclic pointer | [Orbit.blank_price](../checks/SpineOrbit.lean#L381) | Keeping the pointer permits clearing a separate displacement record at zero heat. | Initially blank pointer. This leaves the final pointer intact. |
| Cyclic pointer | [Orbit.mixed_price](../checks/SpineOrbit.lean#L372) | Clearing the same record while retaining a uniform pointer costs its full Shannon entropy times kT. | Independent uniform initial pointer, classical reset model. |
| Cyclic pointer | [Orbit.minimum](../checks/SpineOrbit.lean#L542) | The minimum of normalized reset heat plus initial pointer entropy deficit equals outcome entropy. | Fresh diagonal cyclic pointer, exact channel on all inputs and a separately stored displacement. |
| Cyclic pointer | [Orbit.area_cost](../checks/SpineOrbit.lean#L484) | The sum of these budgets bounds entropy density times area change. | Fresh pointers at each step and the oscillator entropy–area law. |
| Cyclic pointer | [Orbit.track_orbit](../checks/SpineOrbit.lean#L569) | Successive translations with fresh pointers reproduce the phase orbit at every depth. | Supplied mixing unitaries and sector labels, coded on a cycle with one extra position. |
| Cyclic pointer | [Orbit.pointer_field](../checks/SpineOrbit.lean#L613) | Einstein balance is equivalent to the area law computed from translated pointer histories. | Given measured region in dimension at least three, quantum reading and both gaps closed. |
| Orbit funding | [Orbit.supply](../checks/SpineOrbit.lean#L70) | Phase entropy of at least n bits suffices for an n-channel cut and run. | Quantum realization and identified emitter flux on a null pencil. |
| Orbit funding | [Orbit.capacity](../checks/SpineOrbit.lean#L94) | The least recorder fits exactly when the orbit supplies its bit count. | Both information and crossing flux bounds are equalities. |
| Orbit funding | [Orbit.depth_bound](../checks/SpineOrbit.lean#L101) | Log dimension times stretch length bounds the funded information. | Reversible emitters. The quantum dimension can vary by generator. |
| Orbit funding | [Orbit.ceiling](../checks/SpineOrbit.lean#L119) | Orbit entropy cannot exceed the signed area allowance. | Balance of the same measurer, without a tightness assumption. |
| Orbit funding | [Orbit.noGap](../checks/SpineOrbit.lean#L83) | Reversible emitters and tight memory accounting close both gaps. | The cut heat and the horizon flux are different quantities. |
| Orbit funding | [Orbit.field](../checks/SpineOrbit.lean#L150) | Einstein balance is equivalent to the phase entropy–area law. | Measured field of dimension at least three with both bounds attained. |
| Orbit funding | [Orbit.field_gaps](../checks/SpineOrbit.lean#L159) | Einstein balance is equivalent to saturation of both bounds. | Same measured field and an assumed phase entropy–area law on every null pencil. |
| Orbit funding | [Orbit.threshold_reset](../checks/SpineOrbit.lean#L237) | A retained copy permits an extra pointer reset that fails without side information. | Exact channel threshold, both bounds attained, separate charges, exact sign gate, deep preparation and sufficiently weak nonzero drive. |
| Compact spine | [repacked_spine](../checks/SpineCompact.lean#L132) | Repacking preserves the chosen area change and channel count and gives exact discard and heat for the replacement. | Starts from a full spine witness. The replacement can change microscopic behavior. |
| Compact spine | [depth_separation](../checks/SpineFlowSignal.lean#L817) | An adaptive observation window succeeds almost surely where every fixed finite window fails under positive noise tolerance. | Constructed source, recorder and dilation with a supplied spine witness. |
| Compact spine | [controller_decodes](../checks/SpineInvariant.lean#L32) | The final controller record decodes its past exactly when at most one supported request has completed. | Counter and command history with the specified completion rule. |
| Compact spine | [balanced_loss](../checks/SpineInvariant.lean#L49) | Einstein balance can coexist with positive heat and a missing terminal decoder on every null pencil. | One-point witness in dimension at least three, with a prescribed fraction below one stored. |
| Compact spine | [joint_clear_iff](../checks/SpineInvariant.lean#L5692) | Clearing the full phase log jointly costs two bits for any length at least two. | Uniform initial phase and the specified sign readings. |
| Compact spine | [revisit_cost](../checks/SpineInvariant.lean#L6891) | The reset threshold counts the axes seen in the first scan and missing from the second. | Uniform tape, retained later scan and resolution in [0,1). |
| Compact spine | [replay_zero](../checks/SpineInvariant.lean#L7034) | A zero heat reset is feasible exactly when reversible replay can return both registers to blank on the support. | Replay can recompute the later reading from the unchanged input. |
| Compact spine | [deadline_price](../checks/SpineInvariant.lean#L7122) | After d reads and e further reads the reset price in bits is min(d, n − e) with truncated subtraction. | Consecutive scans of the same n-port cycle and resolution in [0,1). |
| Compact spine | [deadline_tolman](../checks/SpineInvariant.lean#L7287) | Agreement across locations on all zero heat deadlines is equivalent to constant temperature times lapse. | Positive first scan length, static lapse and the specified registration clock. |
| Orbit | [average_eq](../lean/mathlib/Unification/RegistrationHeat/PhaseOrbit.lean#L238) | A full uniform phase average gives block dephasing. | Common period and prescribed phase classes. The averaging rule needs a physical origin. |
| Orbit | [orbit_eq](../lean/mathlib/Unification/RegistrationHeat/PhaseOrbit.lean#L496) | The averaged orbit reproduces each supplied quantum state. | A quantum history fixes the measurement and its blocks. |
| Accounting | [squeeze](../lean/mathlib/Unification/RegistrationHeat/PhaseOrbit.lean#L534) | Registered information lies between quantum entropy growth and heat divided by kT plus memory growth. | Quantum realization and lost labels on a null pencil. |
| Accounting | [witness](../lean/mathlib/Unification/RegistrationHeat/PhaseOrbit.lean#L574) | A growing record can absorb positive quantum entropy growth at zero exported heat. | An append model. Reusing the memory requires separate accounting. |
| Horizon | [einstein_iff_orbit](../lean/mathlib/Unification/RegistrationHeat/PhaseOrbit.lean#L552) | The orbit entropy–area law is equivalent to the field equation under the stated horizon conditions. | Geometry, common density, reversible emitters and tight accounting on every null pencil. |
| Storage | [implementation_iff](../lean/mathlib/Unification/RegistrationHeat/RecordMemory.lean#L196) | The largest number of inputs merging to one output fixes the minimum number of auxiliary states. | A blank register and a finite model. State count alone does not determine heat. |
| Storage | [clear_given_iff](../lean/mathlib/Unification/RegistrationHeat/RecordRecovery.lean#L38) | Conditional entropy times kT sets the clearing budget when the later record is kept. | The finite second-law process model and a specified source distribution. |
| Storage | [clear_storage](../lean/mathlib/Unification/RegistrationHeat/RecordMemory.lean#L202) | Clearing the hidden register has the same threshold as the efficient absorption step. | A reversible implementation and the visible absorbed record. |
| Thermal modes | [wedge_record](../lean/mathlib/Unification/RegistrationHeat/ThermalDigits.lean#L80) | A finite digit readout of the wedge distribution has the specified record law. | Energy basis, wedge preparation and digit readout. |
| Thermal modes | [necessary](../lean/mathlib/Unification/RegistrationHeat/ThermalDigits.lean#L908) | Matching the thermal entropy response to area forces a scalar curvature equation. | Temporal coupling rows, conformal chart and a nonzero null test. |
| Thermal modes | [Collective.normalization](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L1410) | Matching fixes the collective gain normalization. | A specified reversible linear coupling and positive response strength. |
| Thermal modes | [SpectrumTest.unique_tuning](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L4292) | A positive common tuning exists uniquely above a sharp strength threshold. | A shared chart interval and fixed coupling rows. This does not select the phase averaging measure. |
| Recording | [Capacity.exact_count](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L4426) | A reset clock can make n writes exactly when its service rate exceeds n times the directional cutoff. | Bounded service on a chosen affine parameter. |
| Recording | [Capacity.prediction](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L4475) | Two directional thresholds determine the oscillator response contrast and geometric contribution to the field equation. | Access to a family of clocks. A free pressure offset remains. |
| Recording | [InitialData.global_iff](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L4631) | A bound on the projected initial mode amplitudes characterizes global solutions. | The collective rate and active coupling are supplied. |
| Feedback | [Programming.unbiased](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L4944) | Under fair tie bits the two eventual branches have equal probability for almost every thermal tape. | Repeated preparations, fresh inputs and a chosen feedback rule. |
| Feedback | [ReturnRisk.tie_probability](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5795) | A lead of d returns to a tie with probability qᵈ. | Fresh thermal inputs with 0 < q < 1. |
| Feedback | [ReturnRisk.switch_probability](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5826) | The probability of reaching a first tie and leaving it with the opposite sign is qᵈ/2. | Independent fair tie bits. Later switches are possible. |
| Feedback | [ReturnRisk.launch](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5881) | The opposite sign at launch reverses the controller profile. | This compares initializations. A reset during a running trajectory remains open. |
| Continuous history | [Driven.unchanged_iff](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5037) | The original entropy–area match survives exactly when projected forcing vanishes. | Calibrated gain and temporal couplings. |
| Continuous history | [Driven.field](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5075) | The projected source determines a correction to the field equation. | The specified pressure law and conformal geometry. |
| Continuous history | [Driven.negative_area](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5262) | From rest, a changing profile with endless registration has a negative area target somewhere. | A nonzero null test and the affine clock convention. |
| Continuous history | [PhaseGate.orientation](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5542) | One signed quadrature controller allows endless recording only forward. | Chosen gain law, signed clock rate and initially quiescent collective modes. |
| Continuous history | [PhaseGate.transient](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5514) | Both additional stress coefficients vanish in the forward limit. | This limit does not give exact matching throughout the transition. |
| Shared ray | [HorizonTest.mismatch](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5951) | At half contrast the geometric entropy target is −23/16 times the positive oscillator response. | The specific gain polynomial, calibrated rate, temporal array and zero initial modes. |
| Shared ray | [HorizonTest.excluded](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L5998) | Negative area on a shared ray excludes the field equation with one lost-registrar heat ledger. | Positive density and the ledger flux identification. Reversibility and quantum tightness are unnecessary. |
| Shared ray | [HorizonTest.incompatible](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6017) | The controller transition excludes both the single-ledger field and its tight orbit entropy law. | Only the future Ricci contraction on one null ray is shared. The orbit equivalence uses tightness and reversibility. |
| Shared ray | [HorizonTest.signed_iff](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6064) | The field equation is equivalent to an area law for the difference between two orbit entropy contributions. | Separate tight reversible streams at a common local temperature, with net flux identified as their difference. |
| Shared ray | [HorizonTest.required_inflow](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6078) | At half contrast, inward entropy must exceed outward entropy by 23/16 times the thermal response. | The signed exchange hypothesis, calibration and field equation. |
| Shared ray | [HorizonTest.reversal](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6097) | Inward entropy dominates at half contrast and outward entropy dominates sufficiently late. | The same streams and null direction throughout. A local construction appears below. |
| Paired probes | [QuadratureStreams.append_heat](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6210) | Each append operation exports zero heat while memory grows. | The cut heat differs from the horizon energy flux. Clearing storage is a separate process. |
| Paired probes | [QuadratureStreams.area_law](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6240) | The two orbit entropy contributions differ by the conformal entropy–area target. | Calibrated collective coupling and initial rest. Each local witness is constructed separately. |
| Paired probes | [QuadratureStreams.measured](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6266) | Both orbit entropy values are weak response limits on one array. | Temporal coupling rows and phase-dependent probe amplitudes. |
| Paired probes | [QuadratureStreams.field_iff](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6325) | The field equation is equivalent to the net measured energy flux test. | A supplied spacetime horizon field with matching Ricci tensor and temperature. |
| Paired probes | [QuadratureStreams.observed_stress](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6387) | The energy response difference equals the null flux of the fluid plus the controller correction. | A specified pressure law and calibrated gain. |
| Paired probes | [QuadratureStreams.crossing](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6401) | At half contrast the outward and inward responses are S/4 and 27S/16. | S is the positive unsplit entropy response. The individual values depend on the chosen split. |
| Paired probes | [QuadratureStreams.late_outward](../lean/mathlib/Unification/RegistrationHeat/ThermalClock.lean#L6412) | Outward entropy eventually dominates on every nonzero null test. | Positive rate and active array. No global field equation is used. |
| Memory reuse | [StreamReset.budget](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L25) | Clearing costs at least temperature times the conditional entropy of the labels. | Finite distribution, deterministic retained record and abstract thermal process. |
| Memory reuse | [StreamReset.exceeds_net](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L119) | Heat plus temperature times retained entropy exceeds the magnitude of the net flux. | Any joint law with the two probe marginals on a nonzero null test. |
| Memory reuse | [StreamReset.half_bound](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L133) | Clearing requires at least 27/23 of the absolute net flux. | Half contrast, no retained record, any coupling. |
| Memory reuse | [StreamReset.half_independent](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L152) | The exact heat threshold is 31/23 of the absolute net flux. | Half contrast, independent labels and no retained record. |
| Memory reuse | [StreamReset.neutral](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L194) | The net flux vanishes while clearing still requires positive heat. | Zero chart time and no retained record. |
| Memory reuse | [StreamReset.area_cost](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L179) | Clearing costs more than the absolute temperature-scaled entropy–area target. | Calibrated coupled controller with specified initial data and no retained record. |
| Memory reuse | [StreamReset.reuse_correlated](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L236) | Cumulative heat plus the temperature-scaled sum of mutual information obeys a linear lower bound. | Fixed probes, finite memory and the same two marginals at every step. |
| Memory reuse | [StreamReset.unbounded_heat](../lean/mathlib/Unification/RegistrationHeat/StreamReset.lean#L253) | Cumulative heat tends to infinity. | Each incoming pair is independent of the current finite memory at a fixed probe setting. |
| Ladder contact | [PairBalance.reversible](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L25) | Repeating the contact undoes it. | Keep the same probe and ladder. |
| Ladder contact | [PairBalance.conserves](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L29) | Total excitation count stays fixed. | The probe gap equals one ladder step. |
| Ladder contact | [PairBalance.classification](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L91) | The ladder marginal returns exactly for geometric weights. | Independent input with positive excitation odds q. |
| Ladder contact | [PairBalance.joint](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L102) | Stationarity of the ladder restores the joint input law. | Independent probe and stationary ladder marginal. |
| Ladder contact | [PairBalance.long_run](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L136) | The limiting average distribution is stationary. | Fresh identical probes and normalized pointwise limits of time averages. |
| Ladder contact | [PairBalance.digits](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L168) | The measured digits have the independent thermal law. | Stationarity and residue-class readout. |
| Ladder contact | [PairBalance.observed_schedule](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L187) | The limiting law fixes the digit entropy limit. Separation and passivity select powers of the radix. | Normalized average limit, residue readout and a phase law representing the outgoing spectrum. |
| Ladder contact | [PairBalance.coalescence](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L236) | Any two initial laws approach the same cumulative probabilities at every fixed level. | Fresh independent probes, fixed odds strictly between zero and one. |
| Ladder contact | [PairBalance.converges](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L276) | Each level population converges to its geometric weight. | Arbitrary normalized starting ladder and subcritical probes. |
| Ladder contact | [PairBalance.total_variation](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L296) | The sum of absolute population errors tends to zero. | No finite initial energy or entropy bound required. The same contact assumptions apply. |
| Ladder contact | [PairBalance.readout](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L325) | Each finite register converges to the thermal digit distribution. | Read the residue classes after each contact. |
| Ladder contact | [PairBalance.register_entropy](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L350) | Entropy converges at every fixed register depth. | Finite alphabet and the same residue readout. |
| Ladder contact | [PairBalance.thermal_readout](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L360) | The limiting register entropies approach Bose entropy. Separation and passivity select the radix powers. | Take the contact limit first. The schedule criterion also uses the supplied spectral representation. |
| Probe supply | [Supply.rewind](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L420) | The newest output bit and final level undo the latest contact before earlier ones. | Keep every spent bit in order. |
| Probe supply | [Supply.consistent](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L450) | Summing out the newest input recovers the shorter input law. | Independent bits with common positive odds. |
| Probe supply | [Supply.realizes](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L473) | Summing over the outgoing words yields exactly the contact recurrence. | The initial ladder and input word are independent. |
| Probe supply | [Supply.invariant](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L489) | At equilibrium the full output distribution is the original product law. | Stationary ladder marginal and product preparation. |
| Probe supply | [Supply.preserved](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L507) | The joint output retains the initial statistical distance between two ladder laws. | The two preparations use the same probe distribution. |
| Probe supply | [Supply.separation](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L528) | The ladder approaches equilibrium while the joint distance from equilibrium stays uniformly positive. | Subcritical positive odds and at least one initial population mismatch. |
| Spent probes | [Supply.improves](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L579) | The estimated starting level never decreases or exceeds the true level. | Rewind the entire spent word from terminal level zero. |
| Spent probes | [Supply.at_ground](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L712) | The estimate is exact when the ladder reaches zero. | The actual level is used to prove correctness only. |
| Spent probes | [Supply.retained](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L716) | An exact estimate stays exact after another contact. | Append the newest output or update the two counters. |
| Spent probes | [Supply.finite_floor](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L696) | Any decoder has error at least (q/(1+q))ⁿ on at least one of any two distinct starting levels. | Finite word of n independent probes with positive odds. |
| Spent probes | [Supply.risk_bound](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L641) | The error at fixed starting level i is bounded by rⁱ times ((qr + 1/r)/(1+q))ⁿ. | Choose 1 < r < 1/q for exponential decay. |
| Spent probes | [Supply.recovery](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L682) | Average error tends to zero for any initial ladder distribution. | Independent probe word with fixed odds strictly between zero and one. |
| Spent probes | [Supply.local_and_recorded](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L722) | The ladder thermalizes while its initial level becomes recoverable from the spent word alone. | Same preparation for both limits and access to each output in order. |
| Online recovery | [Counter.formula](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L760) | Two counters reproduce the rewind estimate for every candidate final level. | Process the outputs in arrival order. |
| Online recovery | [Counter.distinguish](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L793) | Two counter states agree exactly when every all-excited continuation gives the same estimate. | The number of further outputs is arbitrary. |
| Online recovery | [Counter.reachable](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L808) | The reachable pairs have sum at most n and the same parity as n. | All Boolean output histories at depth n. |
| Online recovery | [Counter.minimum](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L904) | At least (⌊n/2⌋+1)(⌈n/2⌉+1) states are necessary. | Preserve the exact estimate for every future run of excited outputs. |
| Online recovery | [Counter.online](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L918) | The rectangular grid attains the bound using only the previous cell and next bit. | Depth n is known. The grid type changes with depth. |
| Online recovery | [Counter.packed_recovery](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L925) | The compressed estimate has vanishing error for any starting distribution. | Fresh independent probes with fixed odds between zero and one. |
| Online recovery | [Counter.ceiling](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L935) | The tight reset of the grid costs at most kBT times the logarithm of its state count. | Only the grid is cleared. |
| Online recovery | [Counter.clearing](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L946) | Tight clearing of the raw word given the grid, then the grid, costs kBT times the word entropy. | Both resets use the same bath and no additional side information. |
| Online recovery | [Counter.lower](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L960) | Every pair of second-law processes with those endpoints pays at least this amount. | The initial grid is a deterministic function of the word. |
| Update heat | [Update.implements](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1008) | Updating the old grid with the newest bit gives the correct new grid distribution. | Arbitrary joint law of spent bits. |
| Update heat | [Update.least_step](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1228) | The tight update minimizes heat at its specified endpoints. | Clear the old grid and incoming bit, keep the new grid and no other side information. |
| Update heat | [Update.gap_nonneg](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1037) | Using only the grid to predict the next bit cannot reduce uncertainty relative to the full past. | Conditional entropy under the actual spent-word law. |
| Update heat | [Update.cycle](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1078) | Updates and final reset cost kBT times word entropy plus the accumulated prediction penalty in nats. | Tight processes at one bath temperature. |
| Update heat | [Update.thermal_cycle](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1150) | At stationarity the output bits are independent and the total heat is kBT times n times the single-bit entropy. | Stationary ladder, independent incoming probes and tight resets. |
| Update heat | [Update.spent_entropy](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1198) | The spent word retains at least the input word entropy minus log(2n+1). | Any finite distribution over initial levels independent of the probe word. |
| Update heat | [Update.update_floor](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1222) | Even before final reset, the update heat has a linear lower bound with two logarithmic deductions. | Finite initial support, fixed probe odds and the specified clearing endpoints. |
| Update heat | [Update.upper](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1235) | Updates plus final reset cost at most n kBT log 2. | Any binary word law and tight updates. |
| Prediction | [Predict.tilt](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1299) | The likelihood relative to the stationary process depends only on the reconstructed initial level. | The contact permutation and positive subcritical probe odds. |
| Prediction | [Predict.aligned](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1330) | Within one grid cell the output word weights are proportional to the equilibrium word weights. | Any normalized ladder preparation independent of the probes. |
| Prediction | [Predict.endpoints](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1351) | The counters preserve the conditional joint distribution of initial and current levels. | Compare positive-probability words at the same depth. |
| Prediction | [Predict.prediction](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1393) | The counters and full history give the same conditional probability for the newest bit. | Positive-probability past and a word law satisfying the proportionality condition. |
| Prediction | [Predict.exact_cycle](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1435) | Tight online updates and final reset cost exactly kBT times output word entropy. | Any normalized initial ladder and independent probe word with 0 < q < 1. |
| Prediction | [Predict.minimal_endpoints](../lean/mathlib/Unification/RegistrationHeat/PairBalance.lean#L1453) | Even at equilibrium no smaller finite memory retains every joint endpoint probability. | Preserve exact conditional probabilities at known depth n. |
| Contact field | [ContactField.outgoing](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L27) | The last probe is excited with probability (1 − ground population)/(1+q). | Sum over final ladder levels and earlier outputs. |
| Contact field | [ContactField.prepared](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L41) | The emitted probability tends to q/(1+q) for every initial ladder. | Independent input probes with fixed odds 0 < q < 1. |
| Contact field | [ContactField.white](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L248) | The normalized centered input correlation vanishes at every nonzero lag. | The same independent input word used in contact. |
| Contact field | [ContactField.common](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L293) | The unique spectral law is uniform for every positive bias. | Represent the input correlations by Fourier moments on a circle of fixed period. |
| Contact field | [ContactField.readout](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L286) | This spectral law produces the dephased quantum history of the outgoing bit. | Diagonal preparation, specified rotations and the shared phase readout. |
| Contact field | [ContactField.weak_gain](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L135) | The quantum entropy response converges as depth grows and drive shrinks simultaneously. | No relative rate assumption. Positive subcritical odds and a fixed coupling. |
| Contact field | [ContactField.first_law](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L206) | The difference between limiting excitation response and temperature times entropy response vanishes. | A finite array with prescribed frequencies, rows and spectral readout. |
| Contact field | [ContactField.supply_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L301) | The weak entropy–area test is equivalent to Einstein’s equation with a cosmological constant. | Supplied horizon field, temperature and flux identifications, spectral prescription and diverging contact depth. |
| Finite dephasing | [ContactField.finite_depth](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L334) | A finite pair of independent input words has tie probability at most one half for a suitable length. | Any fixed positive finite excitation odds. |
| Finite dephasing | [ContactField.ties](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L339) | The tie probability is the single-pair collision probability raised to the word length. | Independent words from the same probe distribution. |
| Finite dephasing | [ContactField.cancelled](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L383) | The average phase factor is exactly zero. | Use opposite phases under word exchange and an angle calibrated to the tie probability. |
| Finite dephasing | [ContactField.unit](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L418) | The controlled diagonal interaction is unitary. | One two-level system and two words of the same length. |
| Finite dephasing | [ContactField.unchanged](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L435) | Every joint basis population stays fixed during the gate. | Any input matrix. The preceding drive is a separate operation. |
| Finite dephasing | [ContactField.undo](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L462) | The adjoint restores the whole input matrix. | Retain joint access to system and auxiliaries. |
| Finite dephasing | [ContactField.dephase](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L444) | Tracing out the two words produces exact dephasing for every two-level input. | Independent diagonal auxiliary state and tuned finite gate. |
| Finite dephasing | [ContactField.direct_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L519) | The field test uses the reduced state of the finite interaction. | The same horizon, temperature, weak drive and excitation flux assumptions. |
| Finite dephasing | [ContactField.auxiliary](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L564) | The auxiliary marginal is unchanged. | The input qubit and fresh words start in a product state. |
| Finite dephasing | [ContactField.information](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L570) | The entropy gain equals the quantum mutual information created by the interaction. | Includes the unitary drive and one diagonal interaction. |
| Finite dephasing | [ContactField.correlation_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L586) | The limiting mutual information per squared drive equals the entropy–area target on all null tests exactly when the field equation holds. | Supplied horizon field, temperature and flux identifications, diverging contact depth and fixed mode data. |
| Fixed sign gate | [ContactField.coherence](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L630) | The off-diagonal entry is multiplied by twice the tie probability minus one. | Fixed π phase on unequal words and independent auxiliary preparations. |
| Fixed sign gate | [ContactField.sign_iff](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L638) | The channel dephases every input exactly if and only if the tie probability is one half. | Exact channel equality for the sign rule. |
| Fixed sign gate | [ContactField.depth_needed](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L672) | Each auxiliary word needs at least two bits. | Strictly positive subcritical odds and exact dephasing. |
| Fixed sign gate | [ContactField.unique_bias](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L679) | Each length from two onward selects one bias between zero and one. | The parameter k counts extra bits beyond two. |
| Fixed sign gate | [ContactField.ratio_increases](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L740) | The selected frequency divided by κ strictly increases with word length. | The supplied Rindler relation converts bias to frequency. |
| Fixed sign gate | [ContactField.frequency_iff](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L745) | A row dephases exactly if and only if its frequency is κ times the selected ratio. | Positive ω and κ, fixed sign gate and independent words. |
| Fixed sign gate | [ContactField.bank_exact](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L767) | The array constructed from integer lengths satisfies exact dephasing in every row. | Lengths, scales and coupling rows are inputs. |
| Fixed sign gate | [ContactField.responses](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L821) | The fixed gate gives the required entropy and excitation signals at every drive strength. | Mutual information of the actual joint state and energy of its system marginal. |
| Fixed sign gate | [ContactField.sign_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L842) | The weak correlation–area law is equivalent to Einstein’s equation for the selected array. | Supplied horizon field, temperature and flux matching, integer lengths, coupling rows and diverging contact depth. |
| Feedback | [ContactField.signal](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L867) | The signed residual multiplies the off-diagonal matrix entry. | The fixed sign gate uses k+2 bits per auxiliary word. |
| Feedback | [ContactField.adjustment](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L911) | The coordinate change equals the residual at the new setting. | Implicit update using the exact channel response. |
| Feedback | [ContactField.inward](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L942) | Each detuned update moves strictly toward the target without crossing it. | Real controller coordinate with sigmoid bias. |
| Feedback | [ContactField.no_capture](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L961) | An exactly dephasing finite iterate must have started exactly tuned. | The update is a bijection. |
| Feedback | [ContactField.convergent](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L967) | Every initial coordinate converges to the same target at fixed length. | Choose the forward direction of the feedback rule. |
| Feedback | [ContactField.finite_error](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L1030) | Step count times residual magnitude is bounded by the initial coordinate distance. | The bound concerns the channel multiplier, not the frequency error. |
| Feedback | [ContactField.fades](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L1001) | The actual off-diagonal output tends to zero for every fixed input. | The gate receives auxiliary words at the current bias. |
| Feedback | [ContactField.frequency_limit](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L1042) | The oscillator frequency tends to the selected ratio times κ. | The Rindler bias relation fixes the frequency scale. |
| Feedback | [ContactField.design_limit](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L1119) | Every row of the integer design realizes the feedback limit from every seed. | Fixed length and scale per row. |
| Feedback | [ContactField.feedback_field](../lean/mathlib/Unification/RegistrationHeat/ContactField.lean#L1099) | The limiting array gives the conditional correlation–area and Einstein equivalence. | Take the controller limit before the weak-drive test. Horizon data, flux and temperature matching remain inputs. |
| Contact geometry | [ContactGeometry.criterion](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L84) | Matching every null ray is equivalent to aggregate balance and a profile equation. | A four-dimensional conformal chart, settled feedback, deep contacts and positive scales. |
| Contact geometry | [ContactGeometry.select](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L111) | An active balanced array selects a linear expanding profile with slope fixed by its response. | Normalize at zero and require unbounded finite-rate registration in the chosen direction. |
| Contact geometry | [ContactGeometry.spatial](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L176) | The four equal-length coordinate probes sense spatial directions. | One probe per coordinate. |
| Contact geometry | [ContactGeometry.example_array](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L182) | That same array is balanced and active. | Equal lengths and unit scales. |
| Contact geometry | [ContactGeometry.realization](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L201) | The same array design gives the area response, energy flux and an Einstein solution. | Balance, the expanding branch and a chosen zero cosmological constant pressure. |
| Contact geometry | [ContactGeometry.ambiguity](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L224) | Null flux determines the tensor up to a metric multiple at each event. | Symmetry, balance, deep contacts and positive scale. |
| Contact geometry | [ContactGeometry.conserved_shift](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L277) | The metric multiple is constant across the chart. | Add the line continuity law to the flux test. |
| Contact geometry | [ContactGeometry.reconstruction](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L301) | Flux and continuity are equivalent to the Einstein equation with a unique cosmological constant for a given tensor. | Fixed expanding profile, symmetric tensor and balanced array. |
| Contact geometry | [ContactGeometry.calibrated](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L333) | One event’s density determines the remaining constant. | An independent density value, continuity and null flux. |
| Contact geometry | [ContactGeometry.joint](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L349) | The area, clock, flux and continuity tests together characterize the expanding Einstein solutions in this chart. | Symmetric tensor, active array, normalized profile, deep contacts and positive scales. |
| Contact geometry | [ContactGeometry.all_probes](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L381) | The raw form gives the limiting energy response in every direction. | Settled feedback, deep contacts and a linear profile. |
| Contact geometry | [ContactGeometry.same_flux](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L398) | Every trace correction in the family preserves all null flux readings. | The probe direction is null. |
| Contact geometry | [ContactGeometry.continuity_test](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L418) | Continuity reduces to one scalar equation for the correction coefficient. | Balanced array and positive expansion rate. |
| Contact geometry | [ContactGeometry.raw_fails](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L448) | The raw form fails continuity. | Active balanced array and positive expansion rate. |
| Contact geometry | [ContactGeometry.trace_test](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L460) | Trace reversal satisfies continuity exactly when the time component of the raw form vanishes. | Balanced array and positive expansion rate. |
| Contact geometry | [ContactGeometry.triad_unique](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L493) | Only the half-trace correction satisfies continuity within this family. | Three equal spatial probes and positive expansion rate. |
| Contact geometry | [ContactGeometry.four_fails](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L505) | Adding an equal time probe makes trace reversal fail continuity. | Four coordinate probes and positive expansion rate. |
| Contact geometry | [ContactGeometry.triad_solution](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L514) | The array supplies a conserved source and a zero cosmological constant Einstein solution. | Spatial triad, trace reversal, expanding chart, positive scales and deep contacts. |
| Contact geometry | [ContactGeometry.observed_iff](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L625) | Readings in all directions fix one symmetric energy form. | Settled feedback, deep contacts, positive normalization and a linear profile. |
| Contact geometry | [ContactGeometry.metric_derivative](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L566) | Varying the inverse metric yields the trace-reversed quadratic response. | Freeze the measured form and use the volume-weighted trace density. |
| Contact geometry | [ContactGeometry.from_variation_iff](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L641) | The only symmetric tensor representing every derivative is the half-trace prescription. | Full probe data and the local metric variation rule. |
| Contact geometry | [ContactGeometry.variation_continuity](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L669) | Continuity holds exactly when every coupling row has zero time component. | Balanced array, positive expansion and the variation rule. |
| Contact geometry | [ContactGeometry.spatial_iff_solution](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L698) | Zero time coupling for all rows characterizes existence of a unique stress satisfying the joint tests. | Active balanced array, expanding profile, full readings, positive scales and the chosen density. |
| Contact geometry | [ContactGeometry.triad_variation](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L717) | Three spatial probes realize the unique stress and the zero cosmological constant field equation. | Equal word lengths, coordinate probes, expanding chart, deep contacts and the chosen density. |
| Contact geometry | [ContactGeometry.flat_null](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L856) | A null dyad has zero flat scalar by reflection symmetry and quadratic scaling. | Symmetric linear contraction and frame covariance. |
| Contact geometry | [ContactGeometry.flat_trace](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L882) | The normalized flat scalar is the Minkowski trace. | One spatial unit normalization and the frame law. |
| Contact geometry | [ContactGeometry.density_law](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L895) | The volume-weighted trace satisfies the frame law. | Invertible changes of frame. |
| Contact geometry | [ContactGeometry.frame_unique](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L907) | Every admissible density agrees on inverse metrics obtained from the reference frame. | Normalized symmetric linear contraction and weight-one transport. |
| Contact geometry | [ContactGeometry.path_unique](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L913) | All metric test paths lie locally in the domain of uniqueness. | A rank-one inverse metric perturbation near zero. |
| Contact geometry | [ContactGeometry.frame_solution](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L937) | All admissible densities give the same criterion for a unique conserved source passing the field and measurement tests. | Active balanced array, expanding chart, frame law, fixed response during variation and deep contacts. |
| Contact geometry | [ContactGeometry.weighted_derivative](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1001) | The slope of the transport weight at one sets the trace correction. | Normalized flat contraction, multiplicative weight and differentiability at one. |
| Contact geometry | [ContactGeometry.weight_global](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1033) | A multiplicative weight with unit slope equals the identity at every positive scale. | Normalization and differentiability at one. |
| Contact geometry | [ContactGeometry.weight_selected](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1058) | A conserved spatial readout forces ordinary Jacobian transport. | Active balanced spatial array, positive expansion, deep contacts and the weight law. |
| Contact geometry | [ContactGeometry.weight_field](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1084) | A conserved readout yields the ordinary rule and a unique source passing the field and measurement tests. | Spatial array, positive scales and selected expanding profile. |
| Contact geometry | [ContactGeometry.weight_iff](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1104) | A conserved readout exists exactly for ordinary Jacobian transport. | Active balanced spatial array, positive scales and selected expanding profile. |
| Contact geometry | [ContactGeometry.double_law](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1125) | A second density transforms with the squared Jacobian. | An additional inverse volume factor. |
| Contact geometry | [ContactGeometry.four_double](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1159) | The four equal coordinate probes satisfy continuity with this second rule. | Time coupling allowed, positive expansion and deep contacts. |
| Contact geometry | [ContactGeometry.rank_budget](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1194) | The response rank cannot exceed the number of coupling rows. | Positive entropy weights and the measured Gram form. |
| Contact geometry | [ContactGeometry.slope_relation](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1220) | The spatial response b and transport slope β obey 2b + P = β(4b − P). | Balanced array and conserved weighted readout in the expanding chart. |
| Contact geometry | [ContactGeometry.time_only_slope](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1334) | A purely temporal response would require slope −1. | Active response, expanding chart and conserved weighted readout. |
| Contact geometry | [ContactGeometry.rank_cases](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1235) | Rank three forces spatial rows and slope one. Rank four requires time coupling and slope above one. | Active balanced response, conserved weighted readout, nonnegative slope and positive expansion. |
| Contact geometry | [ContactGeometry.minimal_axes](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1298) | At three rows the weighted spatial vectors are mutually orthogonal and equally long. | Active balanced response and spatial coupling. |
| Contact geometry | [ContactGeometry.three_probe_field](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1310) | Three rows force spatial axes, ordinary transport and the zero cosmological constant field equation. | Normalized profile, area and oriented clock tests, positive response, conserved weighted readout and nonnegative slope. |
| Contact geometry | [ContactGeometry.least_count](../lean/mathlib/Unification/RegistrationHeat/ContactGeometry.lean#L1352) | Three rows are necessary and sufficient for an active balanced conserved readout in the selected chart. | Nonnegative slope, positive scales and deep contacts. The triad works at every common word length. |
| Dimension | [ContactDimension.realization](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L300) | One spatial probe per axis realizes the area, flux, continuity and Einstein tests for every m ≥ 2. | Equal word length, linear expanding chart, trace reversal, positive scales and deep contacts. |
| Dimension | [ContactDimension.pressure](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L176) | Spatial pressure is strictly negative exactly for m ≥ 3. | Equal spatial probes, positive normalization and the trace-reversed source. |
| Dimension | [ContactDimension.row_bound](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L29) | A positive isotropic spatial block needs at least m coupling rows. | The spatial response is a positive multiple of the identity. |
| Dimension | [ContactDimension.origin_rank](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L235) | The field equation at the origin requires at least m coupling rows, even with temporal coupling allowed. | Positive slope and scale, m ≥ 2, trace reversal and zero cosmological constant. |
| Dimension | [ContactDimension.dimension_selected](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L256) | The chart has exactly three spatial directions and the array has three rows. | Origin field test, m ≥ 2, positive slope and scale, at most three rows and strictly negative pressure on one spatial axis. |
| Dimension | [ContactDimension.examples](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L292) | Three spatial axes satisfy the selection test. Two axes satisfy the field equation but fail strict negativity. | Equal coordinate probes with positive scales. |
| Dimension | [ContactDimension.cell_limit](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L355) | Volume-weighted mutual information divided by exp((m − 2) a t) tends to the drive squared times the spatial response. | Fixed positive external drive, redshift, homogeneous probe density, positive expansion and increasing depth. |
| Dimension | [ContactDimension.growth_iff](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L372) | The cell reading grows without bound exactly for m ≥ 3. | At least two directions and an active probe in the cell model. |
| Dimension | [ContactDimension.energy_formula](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L400) | Energy in the comoving cell scales as exp((m − 2) a t). | Equal spatial probes and the trace-reversed source. |
| Dimension | [ContactDimension.info_energy](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L419) | The ratio of the cell reading to cell energy has a finite positive limit. | Equal spatial probes, positive scales, redshift and deep contacts. |
| Dimension | [ContactDimension.growth_pressure](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L499) | Unbounded cell information is equivalent to strictly negative pressure. | Equal spatial probes with positive expansion and deep contacts. |
| Dimension | [ContactDimension.fixed_population](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L483) | The sum of readings from a fixed number of probe arrays tends to zero. | Same redshift and contact depth, fixed population. |
| Dimension | [ContactDimension.optimum](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L461) | The least feasible number of rows is three, attained only at three spatial dimensions. | Minimize rows for unbounded cell information under the origin field test and m ≥ 2. |
| Population | [ContactDimension.pool_cycle](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L523) | Resizing the allocated prefix is reversible and composes exactly. | An existing countable reserve with its unused tail retained. |
| Population | [ContactDimension.supply_iff](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L575) | The finite sum grows without bound exactly when N(t) / exp(2 a t) tends to infinity. | Identically prepared arrays, active direction, positive drive, expanding chart and deep contacts. |
| Population | [ContactDimension.batch_minimum](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L690) | The integer population gives the same minimum of three rows and three spatial directions. | One array per physical volume unit rounded down, growth target and origin field test. |
| Population | [ContactDimension.fixed_cost](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L613) | Any positive fixed cost per active array eventually exceeds the cell energy in aggregate. | Equal spatial probes, population rounded down from physical volume. |
| Population | [ContactDimension.exchange_limit](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L628) | The ratio of summed contact energy change to cell energy tends to 2 c ε² / m. | Equal spatial probes with positive scales, redshift and deep contacts. |
| Population | [ContactDimension.exchange_below](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L660) | The summed energy change eventually falls below the cell energy. | The limiting ratio is below one. |
| Repeated observations | [ContactDimension.repeated_limit](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L807) | Cumulative batch exchange divided by current cell energy tends to the one-batch fraction divided by fractional energy growth. | At least three spatial directions, positive limiting chart gap, identical preparations and no recovery. |
| Repeated observations | [ContactDimension.chart_budget](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L868) | Strict comparison of the two fractions determines the eventual budget regime. | Regular positive chart spacing and at least three spatial directions. |
| Repeated observations | [ContactDimension.two_overrun](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L891) | The cumulative ratio diverges at every schedule tending to late times. | Two spatial directions, positive drive and no recovery. |
| Repeated observations | [ContactDimension.shrinking_overrun](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L825) | The cumulative ratio diverges as chart gaps shrink to zero. | Late observations, at least two spatial directions and positive drive. |
| Repeated observations | [ContactDimension.equal_ticks](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L850) | Logarithmic chart times give constant increments on the comoving clock. | The clock rate is the scale factor. |
| Repeated observations | [ContactDimension.clock_overrun](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L857) | Cumulative exchange at these equal clock increments outgrows cell energy. | At least two spatial directions, positive drive, deep contacts and no recovery. |
| Recovery | [ContactDimension.Reuse.increment](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L929) | The modeled cell gains the same energy K at every equal comoving tick. | Three spatial directions and linear expansion. |
| Recovery | [ContactDimension.Reuse.transfer_limit](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L938) | Measured batch exchange divided by k + 1 tends to R = 2 c ε² K / 3. | Equal spatial probes, population rounded down from volume, positive drive and deep contacts. |
| Recovery | [ContactDimension.Reuse.tick_iff](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L980) | The net exchange plus conditional reset price must fit into K. | One finite record cleared per tick, with the later label retained. |
| Recovery | [ContactDimension.Reuse.necessary](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L1026) | A recovery fraction capped at one must converge to one if every late tick balances. | Each tick uses only its own energy increment. |
| Recovery | [ContactDimension.Reuse.attainable](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L1103) | An admissible numerical recovery schedule exists exactly when reset price is at most K. | Free choice of recovery fraction in [0,1] and the abstract second-law process model. |
| Recovery | [ContactDimension.Reuse.cumulative](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L1050) | The cumulative cost fraction tends to (λ R + H) / K. | The unrecovered share times k + 1 tends to λ. H is the fixed conditional reset price. |
| Recovery | [ContactDimension.Reuse.retention](../lean/mathlib/Unification/RegistrationHeat/ContactDimension.lean#L1073) | At λ R = K, failure to predict the earlier label forces a cumulative overrun. | A fixed source and label pair, with the later label retained at reset. |
| Gate reversal | [ContactRecovery.coherent](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L31) | Undoing the sign gate leaves a product state. Inverting the drive restores the initial probe. | Access to the entire joint state and both inverse gates. |
| Gate reversal | [ContactRecovery.passive](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L46) | A unitary on an isolated diagonal qubit cannot lower its excited population below the initial value. | Excitation probability at most one half. |
| Gate reversal | [ContactRecovery.separation](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L96) | The gate generates positive mutual information. Coherent reversal removes it, while every probe-only unitary leaves excitation above the input. | Exact sign condition, nonzero coupling, sufficiently weak nonzero drive and deep contacts. |
| Gate reversal | [ContactRecovery.local_obstruction](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L180) | Individual probe unitaries cannot cover the late per-tick budget, even with zero reset cost. | Three-axis clock, positive external drive, identical preparations, no joint operations or ancillary credit. |
| Gate reversal | [ContactRecovery.full_credit](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L197) | Crediting the entire exchange leaves only the conditional reset cost. | Usable energy credit and a separate retained record are assumptions. |
| Gate reversal | [ContactRecovery.batch_reversal](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L231) | The drop in probe energy under joint reversal equals the whole modeled batch transfer. | Ideal inverse gates, identical preparations and positive external drive. |
| Pointer | [ContactRecovery.eraseBit](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L245) | Undoing the excitation write restores the blank and the joint state. | Coherent access to the probe and pointer. |
| Pointer | [ContactRecovery.kept_obstruction](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L295) | Keeping a record of the excitation blocks isolated recovery of the original population even after gate reversal. | Exact sign gate, deep preparation and sufficiently weak nonzero drive. The pointer is inaccessible. |
| Pointer | [ContactRecovery.moved_state](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L343) | Controlled feedback clears the excitation and transfers the full probe marginal to the pointer. | Blank two-state pointer and reversible control. |
| Pointer | [ContactRecovery.recorded_gain](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L362) | Pointer entropy equals input label entropy plus the mutual information created by the gate. | Exact sign gate and excitation readout after feedback. |
| Pointer | [ContactRecovery.reset_budget](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L374) | The minimum model heat for clearing the label is kT times that sum. | Classical reset with no side information under the entropy balance criterion. |
| Pointer | [ContactRecovery.reset_with_copy](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L383) | A retained identical label permits zero heat for this reset. | The copy remains in memory. |
| Pointer | [ContactRecovery.reuse_overrun](../lean/mathlib/Unification/RegistrationHeat/ContactRecovery.lean#L389) | The sum of separate pointer reset budgets eventually exceeds the cell energy. | One such label per array, no side information, fixed positive bath temperature, deep preparation and exponential drive decay. |

## How the proofs connect

In the first export, the proof of `einstein_iff_orbit` uses `tight_bits`, which uses `squeeze`. From there the graph reaches `density`, `orbit_eq`, `evolve_eq` and `average_eq`. The latter steps explain why the quantum state agrees with the averaged orbit. The saturation hypothesis enters at `tight_bits`.

The first export showed two separate results. The new joint theorem `HorizonTest.incompatible` depends on both `PhaseGate.orientation` and `PhaseOrbit.einstein_iff_orbit`. When the two constructions share even one future null direction’s Ricci contraction, the controller requires a negative area change somewhere. The original lost registrars require nonnegative heat. The field equation equates that heat with a positive multiple of the area change, so the two requirements conflict.

A candidate extension assigns independent heat ledgers to outgoing and incoming streams. Their **difference** is the net heat. Under this extra hypothesis, `HorizonTest.reversal` requires a change in which stream dominates. No individual stream needs a negative count. The reversal concerns the net transfer, while the preferred direction of registration stays fixed. The factor 23/16 comes from evaluating this controller’s gain at half contrast. It is model dependent. The local witnesses below realize that reversal.

## Which arrays fit a conformal chart?

The feedback rule fixes frequencies from word lengths. Each mode also has a coupling vector. Sum their outer products weighted by entropy response to get a matrix M. The null rays only see M up to a multiple of the Minkowski metric. Balance means that every null ray k gives the same response after dividing by the square of its time component.

Four equal coordinate probes give a simple example. On a null ray the sum of the three squared spatial components equals the squared time component. The four probes together therefore give twice the single time probe response.

The measured response fixes the profile equation. Requiring a clock to keep registering indefinitely in one direction selects the expanding solution for a positive response. This direction remains an input. Energy flux fixes the null contractions of stress. The construction chooses the remaining pressure term for zero cosmological constant.

### What can the energy measurements determine?

Start with any symmetric frame tensor. The null flux measurements determine all its components except for a multiple of the metric at each event. This follows from the same null-cone argument used for the array. In particular, all compatible tensors have the same spatially uniform enthalpy.

The additional continuity law specifies the change in density along every straight chart line. It combines zero spatial pressure gradient with the fluid energy equation for the selected expansion rate. Subtract the density of the zero-constant solution. The difference has zero derivative along every line, so the freedom reduces to one constant throughout the chart.

For each full tensor passing these tests there is exactly one cosmological constant. Different tensors can pass the same flux tests. An independent density measurement at one event fixes the remaining freedom. The model supplies neither that measurement nor a derivation of the continuity law from contact dynamics.

### Can the oscillator response itself supply a conserved source?

Let A be the normalized energy response measured in all directions. Consider candidate sources of the form A − q tr(A) g, using the Minkowski metric and its trace in the local frame. Every choice of q agrees on null rays because the metric vanishes there. Off the null cone these tensors can differ from the measured response.

Write the balanced form before normalization as b g + P e₀₀. On the expanding branch the chart continuity test becomes

    b + P/2 = q (4b − P).

The raw reading (q = 0) fails for every active balanced array. For three equal spatial probes b = P > 0, so q = 1/2 is the only solution in this family. With this choice the constructed source satisfies continuity and the Einstein equation with zero cosmological constant. Adding a fourth equal probe along the time axis preserves balance but defeats this same prescription.

This example takes the probe design, chart, expansion branch and stress prescription as inputs. Continuity follows for that construction. The general reconstruction above allows other sources, including constant metric shifts, so the example does not predict a universal cosmological constant.

### Where does the half come from?

The previous test started with a family of candidate stress tensors. A second route starts with a choice of local scalar density. Use readings in **all** directions to reconstruct the symmetric covariant response A. Hold A fixed and vary the inverse metric G from the Minkowski frame metric along each direction v vᵀ. The density is

    tr(G A) / √(−det G).

The numerator contributes the measured quadratic response. Differentiating the volume factor contributes the negative half-trace term. The derivatives for all v determine a unique symmetric tensor by polarization. Null probes alone would miss the volume contribution.

For a balanced array with positive expansion, the resulting tensor satisfies chart continuity exactly when every probe has zero time coupling in this frame. Each mode contributes a positive weight times a squared time component, so different modes cannot cancel one another there. Three equal spatial probes give a concrete solution.

This argument assumes the local density and the rule that holds A fixed during variation. It does not derive those choices from the reversible gate. Uniqueness concerns the stress for fixed measurements and chart. The result leaves the choice of chart, probe count and spatial couplings open.

### Which assumptions fix the density?

The frame argument starts with an unknown symmetric linear contraction of A in a Minkowski frame. Normalize it to one on the first spatial unit dyad. Require the local density to transform with the absolute Jacobian under every invertible frame change.

Two metric-preserving reflections take a nonzero null vector v to twice itself. The scalar assigned to v vᵀ must stay unchanged, while linearity multiplies it by four. It therefore vanishes. The null-cone theorem fixes the contraction up to scale, and the spatial normalization fixes that scale. This concerns the contracted scalar of a null dyad. A physical probe can still measure positive energy on a light ray.

Transport to any frame with inverse metric G = P η Pᵀ gives the volume factor because −det G = (det P)². Every rank-one metric path used by the derivative test admits such a frame near zero, including perturbations along null directions. Thus the frame law suffices for the same stress criterion without prescribing a formula for the density.

The argument assumes a Minkowski reference frame, linear contraction, weight-one transport and a response held fixed during variation. It leaves open how the contact dynamics could enforce those assumptions.

### Does continuity select the transport rule?

Replace the absolute Jacobian x by an unknown weight J(x). Assume J(1) = 1, composition multiplies weights, and J has a derivative β at one. Keep the normalized flat contraction and hold the measured tensor fixed during variation. The resulting stress has trace coefficient q = β/2.

For an active balanced array with purely spatial coupling, continuity requires q = 1/2. This fixes β = 1. Multiplicativity then makes J(exp t)/exp t constant, so J(x) = x for every positive scale. Conversely, ordinary Jacobian transport supplies a conserved solution in the selected expanding chart. The equal spatial triad is one example.

- Three equal spatial probes pass continuity with the ordinary Jacobian and fail with the squared Jacobian.
- Four equal coordinate probes including time fail with the ordinary Jacobian and pass with the squared Jacobian.

The four-probe case uses an explicit density with an additional inverse volume factor. These are local chart tests. They do not establish that the squared rule gives an invariant spacetime integral. Selecting the ordinary rule here requires an independent reason for spatial coupling. Inferring spatial coupling from the ordinary rule and feeding it back into this test would be circular.

### Can a probe budget select spatial coupling?

In the given four-dimensional chart, a balanced response has diagonal entries P − b, b, b, b. It is the Gram matrix of the coupling rows after multiplying each by the square root of its entropy weight. Its rank cannot exceed the number of rows. Continuity for a weighted readout gives

    2b + P = β (4b − P).

For positive P the time-only case b = 0 would require β = −1. Assume the transport weight has nonnegative slope at the identity. Then all three spatial entries are positive. If any row senses time, the time entry is positive too and the rank rises to four.

Three rows therefore force zero time coupling. Their weighted spatial vectors are mutually orthogonal with squared length P. The transport rule is the ordinary Jacobian. The coordinate triad attains the minimum at every common contact word length. The row count does not fix that length or the orientation of the axes.

This gives a route from a resource bound to spatial coupling. It assumes the chart already has three spatial directions, and it leaves open why a system would use the minimum number of rows. The nonnegative slope condition and the oriented clock in the profile selection remain inputs.

### What changes when the spatial dimension varies?

Let m count spatial directions and n count probe rows. The auxiliary word length remains independent. With m ≥ 2, one equal-length probe along each spatial axis works in a chart with m spatial coordinates and one time coordinate. The expansion rate changes with m. The contact entropy and energy limits match the null area and flux tests, and the trace-reversed source obeys the chart continuity and Einstein equations.

This family shows why the earlier minimum of three rows depended on fixing the dimension. The spatial pressure is (1 − m/2) times a positive amplitude. It vanishes for two spatial directions and is strictly negative for every m ≥ 3.

For arbitrary rows, even ones that sense time, the zero cosmological constant field equation at the origin fixes a positive isotropic spatial block in the measured form. Trace reversal is invertible here, and the spatial block has rank m. Thus m ≤ n. If n ≤ 3 and pressure on one spatial axis must be strictly negative, the two-direction case is excluded and both counts must be three.

The cap and strict pressure condition are independent inputs. This test assumes a linear expanding conformal chart, trace reversal, positive coupling and m ≥ 2. A two-axis example survives without strict negativity. Higher dimensions survive without the cap.

### What grows in a comoving cell?

Take a unit coordinate cell in the expanding chart. Its physical volume is exp(m a t). A fixed external drive ε becomes ε exp(−a t) locally. The model evaluates the contact depth at this decreasing drive, so depth tends to infinity. Sum the gate mutual information over the rows at one point and multiply by the physical volume. This assumes a homogeneous population of arrays at fixed physical density.

The local response decays quadratically in the drive. The volume-weighted reading therefore scales as exp((m − 2) a t). At m = 2 it approaches a finite positive value for an active probe. Above two it grows without bound. For the equal spatial probes, the comoving energy has the same exponential factor and the growth condition coincides with negative pressure.

For any fixed finite population the summed reading tends to zero. The volume-weighted quantity counts simultaneous local correlations. The model does not establish independent records, persistent memory or a mechanism that supplies the additional arrays.

One can now minimize the number of coupling rows **per array** across all m ≥ 2 under the origin field test and unbounded cell reading. The rank bound gives n ≥ m and growth gives m ≥ 3. Equal spatial probes attain n = m = 3. This conditional optimum assumes the growth target and a preference for fewer rows. It leaves the cost of population growth and increasing contact depth outside the objective.

### How many arrays must be supplied?

Allocate the first N(t) slots of an existing countable reserve and retain the unused tail. Changing the allocation is reversible. For identically prepared slots the sum of their local mutual information readings grows without bound exactly when N(t) / exp(2 a t) tends to infinity. Taking the integer part of the physical volume preserves the earlier minimum of three spatial directions and three coupling rows per array.

This allocation only changes how the reserve is partitioned. It assumes the preparations are available and does not restore spent probes or prove that the local readings store independent records.

For the equal spatial probes, compare the modeled cell energy with one batch of contacts at the same time. The summed change in probe energy divided by cell energy tends to 2 c ε² / m. Here c is the positive area scale and ε the external drive. If that ratio is below one, the measured exchange eventually fits inside this budget. Meanwhile the cell energy per active array tends to zero. A fixed positive cost per array would eventually exceed the budget in aggregate.

The comparison covers one batch at a time. It does not account for cumulative expenditure, preparation, reset or the increasing contact depth.

### Can the cell cover repeated contacts?

Sum the measured energy changes for batches 1 through k and divide by the cell energy at observation k. Each batch uses the same preparations. This accounting retains every transfer and credits no recovery. It compares with the modeled cell energy without feeding the withdrawals back into the geometry.

For m ≥ 3 and chart intervals tending to a positive δ, the cumulative ratio tends to q/g, where

    q = 2 c ε² / m
    g = 1 − exp(−(m − 2) a δ).

The one-batch fraction q must be compared with the fraction g of current energy gained since the previous observation. For regular chart intervals, q < g puts the cumulative ratio eventually below one. For q > g it eventually exceeds one. Equality gives a limit of one and leaves the side of approach open.

If the chart intervals shrink to zero while chart time tends to infinity, the ratio diverges for every m ≥ 2. A comoving clock with rate exp(a t) gives an example. Sampling at chart times log(k + 1)/a gives equal elapsed increments 1/a on this clock. For m = 2, the cell energy stays constant and the ratio diverges for any schedule tending to late times.

These results apply to the sum of measured probe energy changes. They leave the recoverable fraction, preparation cost and supply of fresh arrays open. Divergence of this sum alone does not establish irreversible heat production.

### How much energy must be recovered to reuse a record?

On the three-axis comoving clock, cell energy at tick k is (k + 1) K. Each tick adds K. Measured probe exchange divided by k + 1 tends to R = 2 c ε² K / 3. Suppose a fraction f(k) is recovered and the rest charged to the cell. Add one finite record reset per tick at the minimum heat H allowed by the second-law model. H equals the bath energy scale times the conditional entropy of the earlier label given the retained label.

If each late tick must balance separately, f(k) must approach one. A schedule in [0, 1] exists exactly when H ≤ K. The explicit schedule reserves H first and caps the remaining charge at K − H. This is a calculation of the required recovery, with no mechanism for implementing it assumed.

For the cumulative comparison, if (k + 1)(1 − f(k)) tends to λ, then the total charge through tick k divided by current cell energy tends to (λ R + H) / K. At λ R = K, this limit is one exactly when the later record determines the earlier one on the support of the source. Otherwise the ratio eventually exceeds one. A limit of one allows either side of approach.

The record law is supplied separately from the contact state. The model assumes repeated preparations and an additive cost for clearing one such label per tick. It leaves open how the gate writes the retained label, how long it survives, what it costs to keep and whether recovery preserves it.

### Which operations can supply the recovery credit?

For an active weakly driven probe, the exact sign gate creates positive mutual information between the probe and auxiliary words. Applying the inverse gate to their joint state returns a product and removes that mutual information. Inverting the drive then restores the original probe. Summed over the integer population, the drop in probe energy equals the measured batch exchange.

If only the probe marginal remains accessible, its late state is diagonal with excited probability below one half. No unitary on that qubit can lower its energy. Even allowing a separate choice for each probe at each tick, the resulting energy credit cannot cover the three-axis per-tick budget. This test excludes collective operations, ancillary systems and feedback from external records.

The energy decrease under joint reversal does not by itself establish useful work extraction. The full-credit budget assumes a way to capture the energy and an independently retained record. The original probe–auxiliary mutual information is gone after reversal. Preserving a copy elsewhere would require modeling the additional interaction and its effect on the inverse.

### What survives gate reversal?

Start with a blank pointer and write the excitation into it. Undoing the write restores the blank. Keeping the pointer out of reach leaves a dephased probe even when the sign gate is reversed. With access to the pointer, reversible feedback can instead clear the probe and leave its state in memory.

The distinction matters for the energy budget. As the drive weakens, the label still contains the uncertainty of the prepared input. Charging a separate reset for every array eventually exceeds the cell energy. A surviving copy changes this calculation because it can determine the label being cleared. This comparison does not price the preparation of fresh blanks, establish the cost of a joint reset or select a global direction of time.

## From the contact word to the field equation

### Finite phase interaction

Prepare two additional independent words of k bits with the same bias as the incoming probes. Their probability of matching is p = (Pr(0)² + Pr(1)²)ᵏ. Choose k large enough that p ≤ 1/2. For the excited component of the driven qubit, equal words receive phase zero. Unequal words receive opposite phases under exchange, with cos θ = −p/(1−p). Their average phase factor is p + (1−p) cos θ = 0.

Tracing out the words therefore removes the off-diagonal entries exactly. Every joint basis population and the entire auxiliary marginal stay unchanged. The system entropy gain equals the quantum mutual information created with the auxiliaries. Joint access permits exact reversal. An unchanged marginal does not establish that the same words can be reused independently.

The field test can now use that mutual information directly. The finite gate replaces the spectral assumption for this one-step trial. Its design, fresh auxiliary preparation and angle calibration are supplied. The bound on k depends on the bias. It is separate from the growing number of contacts used to prepare the driven qubit.

### What a fixed gate selects

Fix the angle at π. Equal words do nothing and unequal words flip the sign of the excited amplitude. The remaining coherence factor is 2p − 1. Exact dephasing of every input requires

    ((1 + q²)/(1 + q)²)ᴸ = 1/2.

Here L is the length of each of the two words. At L = 1 this would require q = 1, outside the positive-frequency regime. For every L ≥ 2 the left side decreases continuously from 1 to 2⁻ᴸ as q increases from 0 to 1. It crosses one half exactly once. With the model’s q = exp(−2πω/κ), this fixes ω/κ. Longer words select larger ratios. The Lean parameter extra is L − 2.

This is conditional selection. The result uses the sign rule and exact dephasing as a design constraint. A separate controller can drive the bias toward this condition. The word lengths, absolute scale, coupling rows and spacetime horizon field remain inputs. In particular the length L is independent of the growing contact depth in the weak response limit.

### Reversible feedback

Write q = 1/(1+exp(−u)) for the bias and R(u) = 2p − 1 for the signed coherence multiplier. Choose the next coordinate v by the rule

    v − u = R(v).

The target frequency does not enter the update. The inverse sends v to v − R(v). This inverse is strictly increasing and onto because R decreases continuously and stays bounded. Each forward step moves toward the unique zero of R. At finite depth distinct settings remain distinct. Only in the limit do they converge to the same setting.

For N positive updates the remaining multiplier has magnitude at most the initial coordinate distance from the target divided by N. This is an ideal feedback rule that assumes access to the exact response. It leaves the implementation, measurement noise and the choice of forward direction open. The field theorem uses the limiting frequencies first, then takes the contact and weak-drive limit. It does not cover simultaneous detuning and measurement.

### Spectral representation

The independent input word plays two roles. Its centered correlations have a unique Fourier representation by uniform phase averaging. Its last outgoing bit supplies the populations of a diagonal two-level state. The representation rule and conversion of a classical distribution into a diagonal state are modelling choices. The proof does not identify a microscopic device that performs them.

Let the drive strength t tend to zero while the number of earlier contacts grows without bound. At each t the trial compares the rotated and dephased state to its own initial state. This subtraction lets the normalized quantum entropy gain converge without requiring the preparation error to be smaller than t². The same calculation gives the limiting excitation energy. Their ratio where defined is the array temperature.

The field theorem identifies this excitation response with horizon flux by hypothesis. This quantity is distinct from the recorder reset heat in the update section. The normalized input correlations are identical across biases, so they cannot determine the physical mode frequencies. The theorem still requires the frequency and coupling arrays and a spacetime horizon field.

## Where the thermal law comes from

An excited two-state probe gives a ladder one quantum. A ground-state probe takes one if available. Repeating the exchange with the same probe undoes it. Replacing the probe with a fresh independent one defines a different experiment.

Suppose the average level populations in the second experiment converge and retain total mass one. Shifting the average by one contact changes only its endpoints, so the limiting marginal is stationary. Balance at the ground level and then each successive level gives p(n+1) = q p(n), where q is the probe’s excited-to-ground odds. Normalization forces q below one and fixes p(0) = 1 − q.

For 0 < q < 1 the snapshots themselves converge from any normalized starting distribution. Compare the probabilities of lying below level n for two starting laws. After a contact this difference is a weighted average of the differences at n−1 and n+1, with zero difference at the lower boundary. A decaying exponential bound plus an arbitrarily small tail allowance makes the difference vanish at fixed n. Comparing with the stationary law and summing the absolute errors gives convergence in total variation.

At fixed register depth the digit probabilities and entropy therefore converge. Increasing the depth **after** this limit gives the Bose entropy. This argument leaves open simultaneous growth of the two indices and convergence of the full ladder entropy. The harmonic spacing result still requires separation and passivity at every depth. It selects relative harmonics for encoding records. The probe odds, the absolute physical frequency and the link to horizon geometry remain separate inputs or open questions.

## Where the initial distinction survives

Prepare the ladder and a finite word of independent probe bits together. The newest bit is stored first. A permutation exchanges one quantum at a time and returns the final level with the entire outgoing word. The input distributions agree across lengths when the newest bit is summed out. Summing over the spent bits gives exactly the ladder recurrence used above.

Take two different initial ladder populations and use the same probe law for each. At every word length, the total variation distance between their joint outputs equals the original distance. When one population is thermal, its output is again a product. For 0 < q < 1, the other ladder alone approaches that same thermal population. The full distinction remains accessible in principle to a joint observer.

An observer with only the ordered spent bits can estimate the initial level. Start from zero as a guess for the final level and undo the contacts newest first. Each additional bit can raise the estimate but cannot push it above the initial level. When the ladder reaches zero the estimate is exact, and extending the record preserves that answer. The observer need not see the ladder or know when this happened.

At any finite depth an all-excited input yields an all-ground output for every starting level. Its probability gives a lower bound on the worst error for any pair of starting levels. For 0 < q < 1 the rewind estimate nevertheless has vanishing error for every fixed initial distribution. The exponential bound depends on the initial level. The proof uses a growing record and gives no uniform recovery time over all levels.

The supply is a consistent family of finite preparations. Independence and the choice of incoming side enter at preparation. The permutation by itself does not select a direction of time.

## How much history must the observer keep?

Start both counters at zero. A ground output increments the second counter. An excited output decrements the second counter if positive and otherwise increments the first. The first counter is the estimate. The second determines how many further excited outputs it can absorb before the estimate rises.

After n outputs the exact number of reachable states is (⌊n/2⌋+1)(⌈n/2⌉+1). For example, 100 outputs require 2,601 states, which fit in 12 bits if depth is known. Every distinct pair gives a different answer for some continuation consisting entirely of excited outputs. This proves minimality for reproducing the exact decoder under arbitrary continuation. Approximate recovery alone may require less memory.

The grid reset has a logarithmic heat ceiling in the tight second-law model. If the observer also stores and clears the raw word, clearing it while retaining the grid and then clearing the grid costs at least kBT times the original word entropy. The tight processes attain equality. These are endpoint budgets.

## What does each update discard?

Consider a recorder that receives one spent bit, writes the next grid into blank space, then clears both the old grid and the bit. It keeps no other side information. At the second-law minimum, the total heat for n updates and a final grid reset, divided by kBT, equals the word entropy plus a prediction penalty. At each step that penalty adds the conditional entropy of the new bit given the counters minus its conditional entropy given the whole past. Each difference is nonnegative.

For the ladder’s own output with 0 < q < 1, **the penalty is zero even away from equilibrium**. Reversing a word from a specified final level recovers the starting level. The ratio of the actual joint probability to the equilibrium joint probability is the ratio of the two starting populations at that recovered level. Words in the same grid cell reconstruct the same starting level for every candidate final level. Their next-bit probabilities therefore agree. The tight cycle costs exactly kBT times the output word entropy, which may include correlations.

The same argument preserves the conditional joint law of both ladder endpoints. At equilibrium the final level alone is independent of the spent word. Yet every distinct grid cell gives a different conditional relation between starting and final levels. Preserving that relation requires the full grid even though predicting the next equilibrium bit requires no memory.

For a stationary ladder the spent bits are independent. The penalty vanishes and the cycle costs n kBT h, where h is the entropy of one incoming probe. For any finitely supported initial ladder law, write G for the grid size at depth n. Even before resetting the last grid, the tight updates cost at least kBT times

    n h − log(2n+1) − log G.

The ladder moves by at most n levels. Knowing the initial label, the signed displacement and the output word allows exact reversal, so at most log(2n+1) nats of input entropy can be missing from the word. The grid retains at most log G more. This prices the specified clearing protocol. A physical implementation, the cost of tracking depth and recovery of the probes without local clearing remain separate questions.

## What the two probes measure

For the common quadrature contrast m, choose the outward weight m⁴ + (1−m)²(1−m²) and the inward weight (1+m)²(1−m²). Both are positive at finite chart times. Subtracting them gives the controller gain m⁴ − 4m(1−m²). This split is a choice. The gain alone leaves the common background undetermined.

The probes scale the same array input by the square roots of these weights. Their weak entropy and energy responses match the orbit entropy and horizon flux of two explicit local append witnesses. Each witness gets a dust density chosen from its weighted response. The net energy signal agrees with the corrected fluid stress on null tests. The memory register grows in this construction, so zero heat for the append step does not price cyclic operation.

These results construct local witnesses at each point. What remains open is a single microscopic evolution that produces the two histories, funds or clears their registers, and supplies the global horizon geometry. The database distinguishes the conditional global theorem `field_iff` from the local measurement identity `observed_stress`.

## When the registers fill

At half contrast the two entropies are 4S/16 and 27S/16. Their difference has magnitude 23S/16. The joint record contains at least the larger entropy, and independent labels give the sum, 31S/16. This explains the two heat ratios for the chosen split when nothing is retained. The witnesses specify the separate distributions and leave their coupling open. The lower bound need not be attainable. At neutral phase the fluxes cancel while both labels still carry information.

At a fixed setting, finite memory can absorb at most the logarithm of its state count in entropy. A fresh pair at each step eventually forces unbounded cumulative heat. Correlations with the current memory can offset this cost. The bounds use an abstract second-law process and leave the physical reset mechanism open.

## Rebuild and search

From a clean source checkout with the project toolchain, build the registration entries and the six compact spine checks. Run the exporter only on trusted Lean modules. It loads compiled initializers.

```sh
set -e
mkdir -p .lake
(
  set -eu
  cd lean/mathlib
  lake build Unification.RegistrationHeat.StreamReset Unification.RegistrationHeat.ContactGeometry Unification.RegistrationHeat.ContactRecovery Unification.RegistrationHeat.RecordMemory \
    Unification.SpineWitnessCurved Unification.SpineEmergentTime Unification.AreaFromCut \
    Unification.Geometry Unification.LedgerFromRecords Unification.NearThreshold \
    Unification.RegistrationHeat.MergingHorizon Unification.RegistrationHeat.QuantumClausius \
    Unification.RegistrationHeat.TickAction Unification.RegistrationHeat.QuantumBound \
    Unification.WriteResetCycle Unification.RegistrationClock
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
  for name in SpineCompact SpineFlowSignal SpineDilation SpineCutBudget SpineInvariant SpineOrbit
  do
    lean --root=../../checks -o "$out/$name.olean" "../../checks/$name.lean"
  done
  lean --run scripts/RegistrationMap.lean ../../.lake/registration.jsonl
)
python3 tools/registration_map.py --build .lake/registration.jsonl --baseline origin/main
python3 tools/registration_map.py --find "zero exported"
python3 tools/registration_map.py --route Orbit.chart_field Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.chart_field Orbit.fan_response
python3 tools/registration_map.py --route Orbit.chart_field Affine.selection
python3 tools/registration_map.py --route Orbit.chart_field ContactGeometry.variation_field
python3 tools/registration_map.py --route Orbit.chart_source Orbit.running_heat
python3 tools/registration_map.py --route Orbit.triad_tests ContactGeometry.triad_form
python3 tools/registration_map.py --route Orbit.flow_field Orbit.frame_equation
python3 tools/registration_map.py --route Orbit.flow_field Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.flow_field Orbit.flow_area_iff
python3 tools/registration_map.py --route Orbit.one_area Orbit.frame_shape
python3 tools/registration_map.py --route Orbit.triad_flow Orbit.frame_sum
python3 tools/registration_map.py --route Orbit.flow_field ContactGeometry.variation_field
python3 tools/registration_map.py --route Orbit.current_field Orbit.current_change
python3 tools/registration_map.py --route Orbit.current_field Orbit.wave_escape
python3 tools/registration_map.py --route Orbit.current_field Orbit.flow_area_iff
python3 tools/registration_map.py --route Orbit.current_field Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.arbitrary_drawdown Orbit.triad_flow
python3 tools/registration_map.py --route Orbit.current_clock Affine.selection
python3 tools/registration_map.py --route Orbit.initial_field Orbit.minimal_load
python3 tools/registration_map.py --route Orbit.initial_field ContactGeometry.minimal_axes
python3 tools/registration_map.py --route Orbit.initial_field Orbit.reverse_frame
python3 tools/registration_map.py --route Orbit.initial_field Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.symmetric_no_clock Orbit.flow_area_iff
python3 tools/registration_map.py --route Orbit.symmetric_no_clock Orbit.minimal_clock
python3 tools/registration_map.py --route Orbit.long_finite Orbit.current_change
python3 tools/registration_map.py --route Orbit.long_finite Orbit.minimal_clock
python3 tools/registration_map.py --route Orbit.long_finite Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.long_finite Affine.past
python3 tools/registration_map.py --route Orbit.writes_bound Affine.finite_writes
python3 tools/registration_map.py --route Orbit.writes_bound Orbit.minimal_load
python3 tools/registration_map.py --route Orbit.deficit_field Orbit.minimal_load
python3 tools/registration_map.py --route Orbit.deficit_field TwoBranches.first_integral
python3 tools/registration_map.py --route Orbit.deficit_field Orbit.profile_energy
python3 tools/registration_map.py --route Orbit.finite_field_window Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.finite_field_window Orbit.writes_bound
python3 tools/registration_map.py --route Orbit.finite_field_window Orbit.term_clock
python3 tools/registration_map.py --route Orbit.projected_field Orbit.load_split
python3 tools/registration_map.py --route Orbit.projected_field Orbit.profile_source
python3 tools/registration_map.py --route Orbit.projected_clock Orbit.clock_sign
python3 tools/registration_map.py --route Orbit.arbitrary_hidden Orbit.extra_current
python3 tools/registration_map.py --route Orbit.arbitrary_hidden Orbit.shift_currents
python3 tools/registration_map.py --route Orbit.hidden_dimension Orbit.frame_shape
python3 tools/registration_map.py --route Orbit.hidden_oscillator Orbit.extra_current
python3 tools/registration_map.py --route Orbit.hidden_oscillator Orbit.turn_invisible
python3 tools/registration_map.py --route Orbit.hidden_oscillator Orbit.stationary_iff
python3 tools/registration_map.py --route Orbit.hidden_oscillator Orbit.load_split
python3 tools/registration_map.py --route Orbit.rotating_field Orbit.projected_field
python3 tools/registration_map.py --route Orbit.rotating_field Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.boundary_exchange Orbit.arbitrary_hidden
python3 tools/registration_map.py --route Orbit.boundary_exchange Orbit.reflect_target
python3 tools/registration_map.py --route Orbit.switch_laws Orbit.reflect_load
python3 tools/registration_map.py --route Orbit.switch_obstruction Orbit.projected_field
python3 tools/registration_map.py --route Orbit.switch_obstruction Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.offset_required Orbit.metric_shift
python3 tools/registration_map.py --route Orbit.exchange_area Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.exchange_field Orbit.coupling_amplitude
python3 tools/registration_map.py --route Orbit.bounce_stress Orbit.exchange_conserved
python3 tools/registration_map.py --route Orbit.bounce_stress Orbit.bounce_law
python3 tools/registration_map.py --route Orbit.bounce_negative Orbit.exchange_equation
python3 tools/registration_map.py --route Orbit.bounce_clocks Affine.ray_registrar
python3 tools/registration_map.py --route Orbit.array_field Orbit.array_reduction
python3 tools/registration_map.py --route Orbit.array_field Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.array_field Orbit.profile_source
python3 tools/registration_map.py --route Orbit.array_bounce Orbit.extra_current
python3 tools/registration_map.py --route Orbit.array_bounce Orbit.lift_load
python3 tools/registration_map.py --route Orbit.array_bounce Orbit.bounce_law
python3 tools/registration_map.py --route Orbit.array_clocks Orbit.exchange_offset
python3 tools/registration_map.py --route Orbit.array_clocks Orbit.exchange_conserved
python3 tools/registration_map.py --route Orbit.array_clocks Orbit.bounded_clock
python3 tools/registration_map.py --route Orbit.array_gap Orbit.exchange_reverse
python3 tools/registration_map.py --route Orbit.array_gap Orbit.exchange_deficit
python3 tools/registration_map.py --route Orbit.array_gap Orbit.exchange_area
python3 tools/registration_map.py --route Orbit.history_prediction Orbit.exchange_offset
python3 tools/registration_map.py --route Orbit.history_prediction Orbit.running_correlations
python3 tools/registration_map.py --route Orbit.history_prediction Orbit.array_reduction
python3 tools/registration_map.py --route Orbit.history_prediction Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.history_prediction Orbit.history_lambda
python3 tools/registration_map.py --route Orbit.history_reverse Orbit.exchange_reverse
python3 tools/registration_map.py --route Orbit.history_static Orbit.lift_law
python3 tools/registration_map.py --route Orbit.finite_gate Orbit.exchange_offset
python3 tools/registration_map.py --route Orbit.finite_gate Orbit.exchange_conserved
python3 tools/registration_map.py --route Orbit.finite_gate Orbit.running_correlations
python3 tools/registration_map.py --route Orbit.finite_gate Orbit.array_reduction
python3 tools/registration_map.py --route Orbit.finite_gate Orbit.sample_speed
python3 tools/registration_map.py --route Orbit.finite_gate Orbit.three_levels
python3 tools/registration_map.py --route Orbit.gate_criterion Orbit.curve_flat
python3 tools/registration_map.py --route Orbit.gate_criterion Orbit.lift_law
python3 tools/registration_map.py --route Orbit.gate_criterion Orbit.array_reduction
python3 tools/registration_map.py --route Orbit.gate_criterion Orbit.three_levels
python3 tools/registration_map.py --route Orbit.gate_prediction Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.gate_prediction Orbit.curve_converse
python3 tools/registration_map.py --route Orbit.frame_excluded Orbit.exchange_turn
python3 tools/registration_map.py --route Orbit.scan_field Orbit.scan_shape
python3 tools/registration_map.py --route Orbit.scan_field Orbit.gate_prediction
python3 tools/registration_map.py --route Orbit.scan_field Orbit.scan_coupling
python3 tools/registration_map.py --route Orbit.scan_criterion Orbit.hidden_dimension
python3 tools/registration_map.py --route Orbit.scan_criterion Orbit.unit_exists
python3 tools/registration_map.py --route Orbit.scan_criterion Orbit.gate_criterion
python3 tools/registration_map.py --route Orbit.scan_energy Orbit.running_heat
python3 tools/registration_map.py --route Orbit.scan_source Orbit.profile_source
python3 tools/registration_map.py --route Orbit.current_spine Orbit.current_smooth
python3 tools/registration_map.py --route Orbit.current_spine Orbit.transport_iff
python3 tools/registration_map.py --route Orbit.current_spine Orbit.running_heat
python3 tools/registration_map.py --route Orbit.current_spine Orbit.running_correlations
python3 tools/registration_map.py --route Orbit.current_spine Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.current_spine Orbit.scan_shape
python3 tools/registration_map.py --route Orbit.current_iff Orbit.normalized_current
python3 tools/registration_map.py --route Orbit.transport_iff Orbit.current_frame
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.axis_shape
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.match_metric
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.orientation_from_continuity
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.current_spine
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.running_heat
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.running_correlations
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.measured_spine Orbit.transport_iff
python3 tools/registration_map.py --route Orbit.flux_spine Orbit.reference_connection
python3 tools/registration_map.py --route Orbit.flux_spine Orbit.match_metric
python3 tools/registration_map.py --route Orbit.flux_spine Orbit.flux_unique
python3 tools/registration_map.py --route Orbit.flux_spine Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.clock_flux_iff Orbit.reference_scale
python3 tools/registration_map.py --route Orbit.clock_flux_iff Orbit.running_heat
python3 tools/registration_map.py --route Orbit.flux_spine Orbit.current_profile
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.batch_affordable
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.batch_information
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.packing_ratio
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.flux_unique
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.running_heat
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.running_correlations
python3 tools/registration_map.py --route Orbit.packing_spine Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.batch_growth Orbit.batch_remainder
python3 tools/registration_map.py --route Orbit.reset_comparison Orbit.running_reset
python3 tools/registration_map.py --route Orbit.reset_comparison Orbit.ratio_clock
python3 tools/registration_map.py --route Orbit.reset_comparison Orbit.moving_last
python3 tools/registration_map.py --route Orbit.reset_comparison Orbit.contact_load
python3 tools/registration_map.py --route Orbit.reset_comparison Orbit.full_plateau
python3 tools/registration_map.py --route Orbit.full_information Orbit.running_correlations
python3 tools/registration_map.py --route Orbit.full_information Orbit.address_limit
python3 tools/registration_map.py --route Orbit.retained_clock Orbit.retention_required
python3 tools/registration_map.py --route Orbit.retained_clock Orbit.batch_growth
python3 tools/registration_map.py --route Orbit.retained_clock Orbit.pointer_observed
python3 tools/registration_map.py --route Orbit.retained_clock Orbit.address_limit
python3 tools/registration_map.py --route Orbit.retained_clock Orbit.ratio_clock
python3 tools/registration_map.py --route Orbit.finite_clearance Orbit.pointer_price
python3 tools/registration_map.py --route Orbit.finite_clearance Orbit.retained_clear
python3 tools/registration_map.py --route Orbit.copy_ledger Orbit.pointer_ledger
python3 tools/registration_map.py --route Orbit.joint_clock Orbit.joint_capacity
python3 tools/registration_map.py --route Orbit.joint_clock Orbit.batch_clock
python3 tools/registration_map.py --route Orbit.joint_clock Orbit.independent_price
python3 tools/registration_map.py --route Orbit.joint_clock Orbit.copy_prices
python3 tools/registration_map.py --route Orbit.joint_clock Orbit.address_limit
python3 tools/registration_map.py --route Orbit.joint_clock Orbit.pointer_observed
python3 tools/registration_map.py --route Orbit.joint_threshold Orbit.joint_ledger
python3 tools/registration_map.py --route Orbit.sharing_clock Orbit.share_involution
python3 tools/registration_map.py --route Orbit.sharing_clock Orbit.hidden_entropy
python3 tools/registration_map.py --route Orbit.sharing_clock Orbit.pointer_observed
python3 tools/registration_map.py --route Orbit.sharing_clock Orbit.batch_clock
python3 tools/registration_map.py --route Orbit.sharing_clock Orbit.address_limit
python3 tools/registration_map.py --route Orbit.share_energy Orbit.copy_marginals
python3 tools/registration_map.py --route Orbit.fresh_obstruction Orbit.sharing_balance
python3 tools/registration_map.py --route Orbit.share_unitary Orbit.share_involution
python3 tools/registration_map.py --route Orbit.share_unitary Orbit.battery_energy
python3 tools/registration_map.py --route Orbit.battery_entropy Orbit.battery_pinching
python3 tools/registration_map.py --route Orbit.battery_average Orbit.battery_involution
python3 tools/registration_map.py --route Orbit.reservoir_span Orbit.share_visible
python3 tools/registration_map.py --route Orbit.clock_span Orbit.batch_clock
python3 tools/registration_map.py --route Orbit.clock_span Orbit.batch_growth
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.transfer_echo
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.gap_keeps
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.half_zero
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.battery_pinching
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.battery_energy
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.transfer_readout
python3 tools/registration_map.py --route Orbit.transfer_spine Orbit.battery_entropy
python3 tools/registration_map.py --route Orbit.transfer_budget Orbit.transfer_marginal
python3 tools/registration_map.py --route Orbit.transfer_budget Orbit.battery_pinching
python3 tools/registration_map.py --route Orbit.transfer_contrast Orbit.transfer_system
python3 tools/registration_map.py --route Orbit.transfer_budget clear_given_iff
python3 tools/registration_map.py --route Orbit.transfer_budget vonNeumann_pinch_sub_le
python3 tools/registration_map.py --route Orbit.ladder_field Orbit.transfer_marginal
python3 tools/registration_map.py --route Orbit.ladder_field Orbit.gap_average
python3 tools/registration_map.py --route Orbit.ladder_field Orbit.ladder_heat
python3 tools/registration_map.py --route Orbit.ladder_spacing Orbit.transfer_contrast
python3 tools/registration_map.py --route Orbit.passive_obstruction Orbit.passive_drift
python3 tools/registration_map.py --route Orbit.passive_obstruction Orbit.ladder_read
python3 tools/registration_map.py --route Orbit.reuse_shortfall Orbit.return_joint
python3 tools/registration_map.py --route Orbit.reuse_shortfall Orbit.retained_entropy
python3 tools/registration_map.py --route Orbit.reuse_shortfall Orbit.ladder_read
python3 tools/registration_map.py --route Orbit.reuse_budget clear_given_iff
python3 tools/registration_map.py --route Orbit.reuse_budget Orbit.transfer_system
python3 tools/registration_map.py --route Orbit.written_budget Orbit.write_unitary
python3 tools/registration_map.py --route Orbit.written_budget Orbit.written_pointer
python3 tools/registration_map.py --route Orbit.written_budget Orbit.written_return
python3 tools/registration_map.py --route Orbit.written_budget Orbit.reuse_budget
python3 tools/registration_map.py --route Orbit.write_obstruction Orbit.retained_entropy
python3 tools/registration_map.py --route Orbit.write_obstruction Orbit.written_entry
python3 tools/registration_map.py --route Orbit.line_history Orbit.travel_group
python3 tools/registration_map.py --route Orbit.line_history Orbit.line_trace
python3 tools/registration_map.py --route Orbit.line_history Orbit.retained_entropy
python3 tools/registration_map.py --route Orbit.line_budget Orbit.written_return
python3 tools/registration_map.py --route Orbit.line_budget Orbit.reuse_budget
python3 tools/registration_map.py --route Orbit.ring_window Orbit.effective_average
python3 tools/registration_map.py --route Orbit.ring_window Orbit.ring_trace
python3 tools/registration_map.py --route Orbit.ring_window Orbit.line_trace
python3 tools/registration_map.py --route Orbit.head_group Orbit.head_cancel
python3 tools/registration_map.py --route Orbit.head_budget Orbit.head_read
python3 tools/registration_map.py --route Orbit.head_budget Orbit.retained_entropy
python3 tools/registration_map.py --route Orbit.head_budget clear_given_iff
python3 tools/registration_map.py --route Orbit.head_growth Orbit.head_mirror
python3 tools/registration_map.py --route Orbit.head_growth Orbit.head_product
python3 tools/registration_map.py --route Orbit.head_growth Orbit.copy_marginals
python3 tools/registration_map.py --route Orbit.head_direction Orbit.copy_prices
python3 tools/registration_map.py --route Orbit.switch_group Orbit.head_group
python3 tools/registration_map.py --route Orbit.switch_group Orbit.selector_cancel
python3 tools/registration_map.py --route Orbit.switch_arrow Orbit.switch_record
python3 tools/registration_map.py --route Orbit.switch_arrow Orbit.head_growth
python3 tools/registration_map.py --route Orbit.switch_arrow Orbit.tagged_entropy
python3 tools/registration_map.py --route Orbit.switch_balance Orbit.switch_split
python3 tools/registration_map.py --route Orbit.switch_clear clear_given_iff
python3 tools/registration_map.py --route Orbit.switch_price Orbit.switch_arrow
python3 tools/registration_map.py --route Orbit.oscillator_arrow Orbit.oscillator_bias
python3 tools/registration_map.py --route Orbit.oscillator_arrow Orbit.switch_arrow
python3 tools/registration_map.py --route Orbit.switch_field Orbit.running_field
python3 tools/registration_map.py --route Orbit.switch_field Orbit.scan_exact
python3 tools/registration_map.py --route Orbit.switch_field Orbit.scan_population
python3 tools/registration_map.py --route Orbit.switch_field Orbit.price_population
python3 tools/registration_map.py --route Orbit.switch_field Orbit.switch_price
python3 tools/registration_map.py --route Orbit.controller_field Orbit.switch_field
python3 tools/registration_map.py --route Orbit.controller_field Orbit.quantum_readings
python3 tools/registration_map.py --route Orbit.controller_field Orbit.gate_record_entropy
python3 tools/registration_map.py --route Orbit.controller_field Orbit.record_marginal
python3 tools/registration_map.py --route Orbit.controller_field Orbit.record_product
python3 tools/registration_map.py --route Orbit.controller_field Orbit.gate_control
python3 tools/registration_map.py --route Orbit.controller_field Orbit.switch_price
python3 tools/registration_map.py --route Orbit.orbit_field Orbit.controller_field
python3 tools/registration_map.py --route Orbit.orbit_field Orbit.orbit_population
python3 tools/registration_map.py --route Orbit.orbit_field Orbit.tick_next
python3 tools/registration_map.py --route Orbit.orbit_field Orbit.orbit_blank
python3 tools/registration_map.py --route Orbit.clock_reset Orbit.tick_return
python3 tools/registration_map.py --route Orbit.orbit_reading Orbit.scan_population
python3 tools/registration_map.py --route Orbit.orbit_field Orbit.perm_entry
python3 tools/registration_map.py --route Orbit.sweep_field Orbit.orbit_field
python3 tools/registration_map.py --route Orbit.sweep_field Orbit.sweep_pair
python3 tools/registration_map.py --route Orbit.sweep_field Orbit.edge_run
python3 tools/registration_map.py --route Orbit.sweep_field Orbit.slide_chain
python3 tools/registration_map.py --route Orbit.sweep_memory Orbit.switch_memory
python3 tools/registration_map.py --route Orbit.slide_slot Orbit.head_local
python3 tools/registration_map.py --route Orbit.sweep_reset Orbit.sweep_run
python3 tools/registration_map.py --route Orbit.hidden_gain Orbit.retain_state
python3 tools/registration_map.py --route Orbit.hidden_gain Orbit.retained_gain
python3 tools/registration_map.py --route Orbit.hidden_gain Orbit.first_datum
python3 tools/registration_map.py --route Orbit.hidden_gain Orbit.tick_pointer
python3 tools/registration_map.py --route Orbit.copied_population Orbit.retained_pair
python3 tools/registration_map.py --route Orbit.copied_population Orbit.edge_run
python3 tools/registration_map.py --route Orbit.reset_test Orbit.hidden_gain
python3 tools/registration_map.py --route Orbit.reset_test Orbit.return_collision
python3 tools/registration_map.py --route Orbit.score_frequency Orbit.copied_data
python3 tools/registration_map.py --route Orbit.score_frequency ContactField.frequency_iff
python3 tools/registration_map.py --route Orbit.score_frequency ContactField.ties
python3 tools/registration_map.py --route Orbit.selected_entropy Orbit.score_entropy
python3 tools/registration_map.py --route Orbit.intact_data Orbit.return_projector
python3 tools/registration_map.py --route Orbit.band_field Orbit.band_selection
python3 tools/registration_map.py --route Orbit.band_field Orbit.tie_rate
python3 tools/registration_map.py --route Orbit.band_field ContactField.feedback_field
python3 tools/registration_map.py --route Orbit.band_frequency Orbit.band_certificate
python3 tools/registration_map.py --route Orbit.tie_interval Orbit.tie_side
python3 tools/registration_map.py --route Orbit.tie_gap Orbit.sign_gap
python3 tools/registration_map.py --route Orbit.tie_frequency ContactField.frequency_iff
python3 tools/registration_map.py --route Orbit.batch_decision Orbit.tie_gap
python3 tools/registration_map.py --route Orbit.batch_decision Orbit.tie_interval
python3 tools/registration_map.py --route Orbit.batch_decision Orbit.tie_variance
python3 tools/registration_map.py --route Orbit.batch_decision Orbit.tie_covariance
python3 tools/registration_map.py --route Orbit.false_accept Orbit.bias_half
python3 tools/registration_map.py --route Orbit.tie_distance Orbit.power_separation
python3 tools/registration_map.py --route Orbit.search_budget Orbit.tie_tail
python3 tools/registration_map.py --route Orbit.search_budget Orbit.tie_ambiguous
python3 tools/registration_map.py --route Orbit.search_budget Orbit.rate_cover
python3 tools/registration_map.py --route Orbit.sampled_mode Orbit.trial_risk
python3 tools/registration_map.py --route Orbit.sampled_mode Orbit.search_range
python3 tools/registration_map.py --route Orbit.sampled_mode ContactField.frequency_iff
python3 tools/registration_map.py --route Orbit.search_certificate Orbit.tie_interval
python3 tools/registration_map.py --route Orbit.sampled_horizon Orbit.joint_risk
python3 tools/registration_map.py --route Orbit.sampled_horizon Orbit.search_certificate
python3 tools/registration_map.py --route Orbit.sampled_horizon Orbit.finite_field
python3 tools/registration_map.py --route Orbit.sampled_horizon Orbit.inferred_signal
python3 tools/registration_map.py --route Orbit.sampled_horizon Orbit.inferred_flux
python3 tools/registration_map.py --route Orbit.recorded_horizon Orbit.replay_law
python3 tools/registration_map.py --route Orbit.recorded_horizon Orbit.draw_event
python3 tools/registration_map.py --route Orbit.recorded_horizon Orbit.mode_event
python3 tools/registration_map.py --route Orbit.recorded_horizon Orbit.sampled_horizon
python3 tools/registration_map.py --route Orbit.recorded_horizon Orbit.search_certificate
python3 tools/registration_map.py --route Orbit.choices_reset Orbit.first_positive
python3 tools/registration_map.py --route Orbit.choices_reset Orbit.first_marginal
python3 tools/registration_map.py --route Orbit.choices_reset Orbit.record_clear
python3 tools/registration_map.py --route Orbit.choices_recover Orbit.decision_suffices
python3 tools/registration_map.py --route Orbit.copy_defers Orbit.joint_ledger
python3 tools/registration_map.py --route Orbit.controller_horizon Orbit.compute_clean
python3 tools/registration_map.py --route Orbit.controller_horizon Orbit.bank_events
python3 tools/registration_map.py --route Orbit.controller_horizon Orbit.read_replay
python3 tools/registration_map.py --route Orbit.controller_horizon Orbit.finite_field
python3 tools/registration_map.py --route Orbit.reuse_correlated Orbit.visit_law
python3 tools/registration_map.py --route Orbit.source_floor Orbit.first_marginal
python3 tools/registration_map.py --route Orbit.cycle_records Orbit.visit_law
python3 tools/registration_map.py --route Orbit.cycle_records Orbit.advance_iterate
python3 tools/registration_map.py --route Orbit.sharp_budget Orbit.cycle_law
python3 tools/registration_map.py --route Orbit.record_separation Orbit.atom_gap
python3 tools/registration_map.py --route Orbit.record_separation Orbit.first_positive
python3 tools/registration_map.py --route Orbit.record_separation Orbit.image_mass
python3 tools/registration_map.py --route Orbit.calibration_direction Orbit.visit_law
python3 tools/registration_map.py --route Orbit.calibration_direction Orbit.pair_match
python3 tools/registration_map.py --route Orbit.calibration_direction Orbit.feedback_reflect
python3 tools/registration_map.py --route Orbit.direction_iff Orbit.inspect_passive
python3 tools/registration_map.py --route Orbit.feedback_bound Orbit.trace_reflect
python3 tools/registration_map.py --route Orbit.calibration_direction Orbit.first_positive
python3 tools/registration_map.py --route Orbit.calibration_inverse Orbit.contact_reverse
python3 tools/registration_map.py --route Orbit.calibration_inverse Orbit.contact_ready
python3 tools/registration_map.py --route Orbit.calibration_inverse Orbit.contact_price
python3 tools/registration_map.py --route Orbit.calibration_inverse Orbit.visit_law
python3 tools/registration_map.py --route Orbit.calibration_inverse Orbit.first_positive
python3 tools/registration_map.py --route Orbit.calibration_inverse Orbit.pair_match
python3 tools/registration_map.py --route Orbit.noisy_calibration Orbit.visit_law
python3 tools/registration_map.py --route Orbit.noisy_calibration Orbit.mixed_clear
python3 tools/registration_map.py --route Orbit.noisy_calibration Orbit.mixed_symmetry
python3 tools/registration_map.py --route Orbit.noisy_calibration Orbit.direction_iff
python3 tools/registration_map.py --route Orbit.noisy_calibration Orbit.mixed_product
python3 tools/registration_map.py --route Orbit.mixed_local_balance Orbit.contact_reverse
python3 tools/registration_map.py --route Orbit.entropy_direction Orbit.mixed_info
python3 tools/registration_map.py --route Orbit.gate_peak Orbit.memory_growth
python3 tools/registration_map.py --route Orbit.gate_peak Orbit.contact_echo
python3 tools/registration_map.py --route Orbit.gate_peak Orbit.contact_reverse
python3 tools/registration_map.py --route Orbit.gate_peak Orbit.pair_match
python3 tools/registration_map.py --route Orbit.gate_peak Orbit.tie_rate
python3 tools/registration_map.py --route Orbit.walk_price Orbit.contact_walk
python3 tools/registration_map.py --route Orbit.gate_walk Orbit.lap_symmetry
python3 tools/registration_map.py --route Orbit.gate_latch Orbit.contact_echo
python3 tools/registration_map.py --route Orbit.gate_latch Orbit.saved_law
python3 tools/registration_map.py --route Orbit.gate_latch Orbit.saved_closed
python3 tools/registration_map.py --route Orbit.gate_latch Orbit.latch_echo
python3 tools/registration_map.py --route Orbit.gate_latch Orbit.first_positive
python3 tools/registration_map.py --route Orbit.latch_balance Orbit.latch_reverse
python3 tools/registration_map.py --route Orbit.saved_price Orbit.contact_price
python3 tools/registration_map.py --route Orbit.saved_gap Orbit.pair_match
python3 tools/registration_map.py --route Orbit.phase_contrast Orbit.latch_reverse
python3 tools/registration_map.py --route Orbit.phase_contrast Orbit.first_positive
python3 tools/registration_map.py --route Orbit.phase_contrast Orbit.saved_law
python3 tools/registration_map.py --route Orbit.phase_contrast Orbit.phase_first
python3 tools/registration_map.py --route Orbit.phase_contrast Orbit.phase_bound
python3 tools/registration_map.py --route Orbit.random_phase Orbit.direction_optimal
python3 tools/registration_map.py --route Orbit.phase_bound Orbit.latch_offset
python3 tools/registration_map.py --route Orbit.pair_contrast Orbit.effective_average
python3 tools/registration_map.py --route Orbit.pair_contrast Orbit.pair_preserved
python3 tools/registration_map.py --route Orbit.pair_contrast Orbit.phase_bound
python3 tools/registration_map.py --route Orbit.pair_contrast Orbit.tie_rate
python3 tools/registration_map.py --route Orbit.pair_resource Orbit.exchange_law
python3 tools/registration_map.py --route Orbit.pair_resource Orbit.shared_information
python3 tools/registration_map.py --route Orbit.exchange_bill Orbit.shared_uniform
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.pair_timing
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.phase_bound
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.pair_information
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.pair_factor
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.safe_schedule
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.field
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.movePair_entropy
python3 tools/registration_map.py --route Orbit.pair_contrast_field Orbit.first_positive
python3 tools/registration_map.py --route Orbit.readout_field Orbit.bit_readout
python3 tools/registration_map.py --route Orbit.readout_field Orbit.ring_required
python3 tools/registration_map.py --route Orbit.readout_field Orbit.pair_register
python3 tools/registration_map.py --route Orbit.readout_field Orbit.pair_information
python3 tools/registration_map.py --route Orbit.readout_field Orbit.phase_bound
python3 tools/registration_map.py --route Orbit.readout_field Orbit.field
python3 tools/registration_map.py --route Orbit.ring_entropy Orbit.independent_budget
python3 tools/registration_map.py --route Orbit.pair_required Orbit.bit_chance
python3 tools/registration_map.py --route Orbit.word_field Orbit.trit_law
python3 tools/registration_map.py --route Orbit.word_field Orbit.aux_law
python3 tools/registration_map.py --route Orbit.word_field Orbit.word_dephase
python3 tools/registration_map.py --route Orbit.word_field Orbit.word_match_law
python3 tools/registration_map.py --route Orbit.word_field Orbit.pair_register
python3 tools/registration_map.py --route Orbit.word_field Orbit.field
python3 tools/registration_map.py --route Orbit.word_quarter Orbit.swap_cancel
python3 tools/registration_map.py --route Orbit.word_quarter Orbit.flag_tie
python3 tools/registration_map.py --route Orbit.word_quarter Orbit.flag_mismatch
python3 tools/registration_map.py --route Orbit.word_quarter Orbit.end_reservoir
python3 tools/registration_map.py --route Orbit.quarter_limit Orbit.swap_cancel
python3 tools/registration_map.py --route Orbit.comparison_shortfall Orbit.comparison_entropy
python3 tools/registration_map.py --route Orbit.comparison_shortfall Orbit.comparison_price
python3 tools/registration_map.py --route Orbit.comparison_shortfall Orbit.quarter_account
python3 tools/registration_map.py --route Orbit.comparison_shortfall Orbit.swap_cancel
python3 tools/registration_map.py --route Orbit.comparison_shortfall Orbit.residual_cost
python3 tools/registration_map.py --route Orbit.quarter_field Orbit.swap_cancel
python3 tools/registration_map.py --route Orbit.quarter_field Orbit.quarter_account
python3 tools/registration_map.py --route Orbit.quarter_field Orbit.quarter_flux
python3 tools/registration_map.py --route Orbit.quarter_field Orbit.finite_field
python3 tools/registration_map.py --route Orbit.quarter_field Orbit.excess_limit
python3 tools/registration_map.py --route Orbit.quarter_fit Orbit.quarter_response
python3 tools/registration_map.py --route Orbit.read_rate_field Orbit.output_comparisons
python3 tools/registration_map.py --route Orbit.read_rate_field Orbit.recover_collision
python3 tools/registration_map.py --route Orbit.read_rate_field Orbit.tie_tail
python3 tools/registration_map.py --route Orbit.read_rate_field Orbit.quarter_account
python3 tools/registration_map.py --route Orbit.read_rate_field Orbit.quarter_field
python3 tools/registration_map.py --route Orbit.noisy_field Orbit.output_risk
python3 tools/registration_map.py --route Orbit.noisy_field Orbit.quarter_field
python3 tools/registration_map.py --route Orbit.noisy_field Orbit.noisy_test_iff
python3 tools/registration_map.py --route Orbit.noisy_field Orbit.noisy_flux_iff
python3 tools/registration_map.py --route Orbit.noisy_field Orbit.prob_sum
python3 tools/registration_map.py --route Orbit.noisy_field Orbit.swap_cancel
python3 tools/registration_map.py --route Orbit.counted_field Orbit.count_error
python3 tools/registration_map.py --route Orbit.counted_field Orbit.reference_count
python3 tools/registration_map.py --route Orbit.counted_field Orbit.shot_population
python3 tools/registration_map.py --route Orbit.counted_field Orbit.output_risk
python3 tools/registration_map.py --route Orbit.counted_field Orbit.quarter_account
python3 tools/registration_map.py --route Orbit.counted_field Orbit.count_transfer
python3 tools/registration_map.py --route Orbit.counted_field Orbit.finite_field
python3 tools/registration_map.py --route Orbit.count_einstein Orbit.count_energy_limit
python3 tools/registration_map.py --route Orbit.count_einstein Orbit.count_info_limit
python3 tools/registration_map.py --route Orbit.count_balance Orbit.counted_information
python3 tools/registration_map.py --route Orbit.source_family Orbit.canonical_conserved
python3 tools/registration_map.py --route Orbit.source_family Orbit.canonical_read
python3 tools/registration_map.py --route Orbit.source_family Orbit.conserved_shift
python3 tools/registration_map.py --route Orbit.source_family Orbit.output_risk
python3 tools/registration_map.py --route Orbit.counted_triad Orbit.metric_counts
python3 tools/registration_map.py --route Orbit.counted_triad Orbit.count_reversal
python3 tools/registration_map.py --route Orbit.counted_triad Orbit.count_focus_iff
python3 tools/registration_map.py --route Orbit.counted_triad Orbit.count_error
python3 tools/registration_map.py --route Orbit.metric_counts Orbit.cone_counts
python3 tools/registration_map.py --route Orbit.two_point_metric Orbit.count_focus_iff
python3 tools/registration_map.py --route Orbit.two_point_metric Orbit.wave_interpolate
python3 tools/registration_map.py --route Orbit.two_point_metric Orbit.level_counts
python3 tools/registration_map.py --route Orbit.two_point_metric Orbit.count_error
python3 tools/registration_map.py --route Orbit.reversal_level Orbit.level_unique
python3 tools/registration_map.py --route Orbit.load_geometry Orbit.load_deriv
python3 tools/registration_map.py --route Orbit.load_geometry Orbit.frame_shape
python3 tools/registration_map.py --route Orbit.load_geometry Orbit.two_point_metric
python3 tools/registration_map.py --route Orbit.load_geometry Orbit.profile_identity
python3 tools/registration_map.py --route Orbit.load_geometry Orbit.reversal_level
python3 tools/registration_map.py --route Orbit.triad_load Orbit.frame_load
python3 tools/registration_map.py --route Orbit.load_exists Orbit.frame_load
python3 tools/registration_map.py --route Orbit.load_unique Orbit.load_profile
python3 tools/registration_map.py --route Orbit.load_interval_field Orbit.load_range
python3 tools/registration_map.py --route Orbit.load_interval_field Orbit.load_clock
python3 tools/registration_map.py --route Orbit.load_interval_field Orbit.two_point_metric
python3 tools/registration_map.py --route Orbit.load_clock Orbit.one_direction
python3 tools/registration_map.py --route Orbit.hidden_threshold Orbit.hidden_dimension
python3 tools/registration_map.py --route Orbit.hidden_threshold Orbit.load_unique
python3 tools/registration_map.py --route Orbit.hidden_threshold Orbit.arbitrary_hidden
python3 tools/registration_map.py --route Orbit.hidden_threshold Orbit.count_error
python3 tools/registration_map.py --route Orbit.hidden_threshold Orbit.drive_projection
python3 tools/registration_map.py --route Orbit.hidden_threshold Orbit.level_unique
python3 tools/registration_map.py --route Orbit.hidden_channel Orbit.hidden_reversal
python3 tools/registration_map.py --route Orbit.hidden_channel Orbit.residual_fixed
python3 tools/registration_map.py --route Orbit.hidden_channel Orbit.write_involutive
python3 tools/registration_map.py --route Orbit.hidden_channel Orbit.polarity_majority
python3 tools/registration_map.py --route Orbit.hidden_channel Orbit.polarity_price
python3 tools/registration_map.py --route Orbit.hidden_channel Orbit.reversal_counts
python3 tools/registration_map.py --route Orbit.polarity_feedback Orbit.boundary_exchange
python3 tools/registration_map.py --route Orbit.polarity_feedback Orbit.polarity_majority
python3 tools/registration_map.py --route Orbit.polarity_feedback Orbit.control_hit
python3 tools/registration_map.py --route Orbit.control_price Orbit.control_hit
python3 tools/registration_map.py --route Orbit.reserve_unique Orbit.reserve_range
python3 tools/registration_map.py --route Orbit.reserve_unique Orbit.reserve_field
python3 tools/registration_map.py --route Orbit.reserve_field Orbit.load_split
python3 tools/registration_map.py --route Orbit.reserve_balance Orbit.metric_shift
python3 tools/registration_map.py --route Orbit.current_exchange_field Orbit.pressure_read
python3 tools/registration_map.py --route Orbit.current_exchange_field Orbit.live_field
python3 tools/registration_map.py --route Orbit.live_field Orbit.live_offset
python3 tools/registration_map.py --route Orbit.live_field Orbit.exchange_components
python3 tools/registration_map.py --route Orbit.exchange_needs_pressure Orbit.exchange_turn
python3 tools/registration_map.py --route Orbit.pressure_read Orbit.array_reduction
python3 tools/registration_map.py --route Orbit.fit_field Orbit.fit_array
python3 tools/registration_map.py --route Orbit.fit_field Orbit.history_prediction
python3 tools/registration_map.py --route Orbit.fit_array Orbit.fit_profile
python3 tools/registration_map.py --route Orbit.fit_array Orbit.fit_dynamics
python3 tools/registration_map.py --route Orbit.fit_array Orbit.fit_required
python3 tools/registration_map.py --route Orbit.fit_array Orbit.lift_law
python3 tools/registration_map.py --route Orbit.fit_pair Orbit.history_lambda
python3 tools/registration_map.py --route Orbit.count_gap_test Orbit.gap_counts
python3 tools/registration_map.py --route Orbit.count_gap_test Orbit.gap_decision
python3 tools/registration_map.py --route Orbit.count_gap_test Orbit.gap_stress
python3 tools/registration_map.py --route Orbit.gap_counts Orbit.level_counts
python3 tools/registration_map.py --route Orbit.noisy_gap Orbit.gap_acceleration
python3 tools/registration_map.py --route Orbit.gap_stress Orbit.exchange_equation
python3 tools/registration_map.py --route Orbit.finite_peak_test Orbit.probe_order
python3 tools/registration_map.py --route Orbit.finite_peak_test Orbit.gap_stress
python3 tools/registration_map.py --route Orbit.finite_peak_test Orbit.peak_budget
python3 tools/registration_map.py --route Orbit.peak_budget Orbit.tie_tail
python3 tools/registration_map.py --route Orbit.bounce_population Orbit.shot_population
python3 tools/registration_map.py --route Orbit.thermal_window Orbit.geometric_ready
python3 tools/registration_map.py --route Orbit.thermal_window Orbit.window_test
python3 tools/registration_map.py --route Orbit.window_test Orbit.window_alarm
python3 tools/registration_map.py --route Orbit.window_test Orbit.design_mono
python3 tools/registration_map.py --route Orbit.window_test Orbit.bounce_population
python3 tools/registration_map.py --route Orbit.window_alarm Orbit.free_pair
python3 tools/registration_map.py --route Orbit.window_alarm Orbit.finite_peak_test
python3 tools/registration_map.py --route Orbit.peak_blind Orbit.peak_swap
python3 tools/registration_map.py --route Orbit.ordered_center Orbit.moved_peak
python3 tools/registration_map.py --route Orbit.ordered_center Orbit.tie_tail
python3 tools/registration_map.py --route Orbit.moved_peak Orbit.probe_order
python3 tools/registration_map.py --route Orbit.moved_law Orbit.bounce_law
python3 tools/registration_map.py --route Orbit.moved_order Orbit.moved_wave
python3 tools/registration_map.py --route Orbit.relative_error Orbit.ordered_center
python3 tools/registration_map.py --route Orbit.relative_no_choice Orbit.batch_reversal
python3 tools/registration_map.py --route Orbit.oriented_law Orbit.batch_reversal
python3 tools/registration_map.py --route Orbit.relative_price Orbit.orientation_price
python3 tools/registration_map.py --route Orbit.relative_price Orbit.relative_symmetry
python3 tools/registration_map.py --route Orbit.relative_write Orbit.relative_symmetry
python3 tools/registration_map.py --route Orbit.network_risk Orbit.sample_exact
python3 tools/registration_map.py --route Orbit.network_risk Orbit.ordered_center
python3 tools/registration_map.py --route Orbit.network_risk Orbit.anchors_iff
python3 tools/registration_map.py --route Orbit.anchor_reset Orbit.record_components
python3 tools/registration_map.py --route Orbit.component_price Orbit.component_hidden
python3 tools/registration_map.py --route Orbit.crowd_align Orbit.align_local
python3 tools/registration_map.py --route Orbit.crowd_align Orbit.crowd_majority
python3 tools/registration_map.py --route Orbit.sample_align Orbit.align_relative
python3 tools/registration_map.py --route Orbit.sample_align Orbit.sample_exact
python3 tools/registration_map.py --route Orbit.crowd_uniform_price Orbit.crowd_fair
python3 tools/registration_map.py --route Orbit.crowd_price Orbit.align_inverse
python3 tools/registration_map.py --route Orbit.crowd_fair Orbit.align_reverse
python3 tools/registration_map.py --route Orbit.alignment_no_capture Orbit.alignment_stable
python3 tools/registration_map.py --route Orbit.alignment_no_capture Orbit.align_inverse
python3 tools/registration_map.py --route Orbit.bounce_board Orbit.pulse_consensus
python3 tools/registration_map.py --route Orbit.bounce_board Orbit.pulse_branches
python3 tools/registration_map.py --route Orbit.bounce_board Orbit.moved_balance
python3 tools/registration_map.py --route Orbit.bounce_board Orbit.bounce_current
python3 tools/registration_map.py --route Orbit.pulse_consensus Orbit.crowd_align
python3 tools/registration_map.py --route Orbit.board_inverse Orbit.pulse_inverse
python3 tools/registration_map.py --route Orbit.pulse_branches Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.pulse_branches Orbit.pulse_lift
python3 tools/registration_map.py --route Orbit.smooth_pulse Orbit.bounce_array_unique
python3 tools/registration_map.py --route Orbit.smooth_pulse Orbit.exchange_field
python3 tools/registration_map.py --route Orbit.smooth_pulse Orbit.bounce_load_path
python3 tools/registration_map.py --route Orbit.smooth_pulse Orbit.bounce_time
python3 tools/registration_map.py --route Orbit.bounce_array_unique Orbit.riccati_unique
python3 tools/registration_map.py --route Orbit.bounce_array_unique Orbit.balance_riccati
python3 tools/registration_map.py --route Orbit.no_common_wait Orbit.bounce_wait
python3 tools/registration_map.py --route Orbit.no_common_wait Orbit.crowd_align
python3 tools/registration_map.py --route Orbit.board_path Orbit.drive_field
python3 tools/registration_map.py --route Orbit.board_path Orbit.bounce_board
python3 tools/registration_map.py --route Orbit.board_path Orbit.blend_ends
python3 tools/registration_map.py --route Orbit.board_needs_drive Orbit.no_common_wait
python3 tools/registration_map.py --route Orbit.board_needs_drive Orbit.bounce_array_unique
python3 tools/registration_map.py --route Orbit.pulse_work Orbit.drive_work
python3 tools/registration_map.py --route Orbit.pulse_work Orbit.drive_match
python3 tools/registration_map.py --route Orbit.drive_array Orbit.curve_mode_deriv
python3 tools/registration_map.py --route Orbit.current_duration Orbit.bounce_current
python3 tools/registration_map.py --route Orbit.current_duration Orbit.return_budget
python3 tools/registration_map.py --route Orbit.fast_limit Orbit.drive_square
python3 tools/registration_map.py --route Orbit.fast_limit Orbit.pulse_speed
python3 tools/registration_map.py --route Orbit.fast_limit Orbit.pulse_ceiling
python3 tools/registration_map.py --route Orbit.pulse_budget Orbit.acceleration_budget
python3 tools/registration_map.py --route Orbit.challenge_capacity Orbit.transcript_bound
python3 tools/registration_map.py --route Orbit.challenge_identifies Orbit.challenge_count
python3 tools/registration_map.py --route Orbit.challenge_echo Orbit.align_inverse
python3 tools/registration_map.py --route Orbit.response_geometry Orbit.challenge_pivot
python3 tools/registration_map.py --route Orbit.response_geometry Orbit.component_hidden
python3 tools/registration_map.py --route Orbit.challenge_gap Orbit.area_boundary
python3 tools/registration_map.py --route Orbit.challenge_gap Orbit.challenge_single
python3 tools/registration_map.py --route Orbit.challenge_gap Orbit.history_iff
python3 tools/registration_map.py --route Orbit.single_reply Orbit.symmetric_reply
python3 tools/registration_map.py --route Orbit.single_reply Orbit.hidden_switch
python3 tools/registration_map.py --route Orbit.single_reply Orbit.response_average
python3 tools/registration_map.py --route Orbit.response_reset Orbit.response_geometry
python3 tools/registration_map.py --route Orbit.response_correct Orbit.response_geometry
python3 tools/registration_map.py --route Orbit.hidden_dephase Orbit.hidden_switch
python3 tools/registration_map.py --route Orbit.hidden_dephase Orbit.response_average
python3 tools/registration_map.py --route Orbit.response_symmetry Orbit.response_coherence
python3 tools/registration_map.py --route Orbit.energy_reply Orbit.qubit_switch
python3 tools/registration_map.py --route Orbit.energy_reply Orbit.single_reply
python3 tools/registration_map.py --route Orbit.switch_capacity Orbit.transcript_bound
python3 tools/registration_map.py --route Orbit.switch_capacity Orbit.switch_sectors
python3 tools/registration_map.py --route Orbit.switch_capacity Orbit.switch_reads_entry
python3 tools/registration_map.py --route Orbit.switch_capacity Orbit.sign_switch
python3 tools/registration_map.py --route Orbit.switch_sectors Orbit.switch_relative
python3 tools/registration_map.py --route Orbit.switch_relative Orbit.switch_diagonal
python3 tools/registration_map.py --route Orbit.thermal_components Orbit.joint_uniform
python3 tools/registration_map.py --route Orbit.thermal_components Orbit.word_average
python3 tools/registration_map.py --route Orbit.thermal_components Orbit.word_switch
python3 tools/registration_map.py --route Orbit.thermal_components Orbit.turn_group
python3 tools/registration_map.py --route Orbit.joint_uniform Orbit.turn_word
python3 tools/registration_map.py --route Orbit.word_average Orbit.word_cancel
python3 tools/registration_map.py --route Orbit.word_switch Orbit.sign_switch
python3 tools/registration_map.py --route Orbit.packet_control Orbit.wordUnit
python3 tools/registration_map.py --route Orbit.packet_control Orbit.packet_probe
python3 tools/registration_map.py --route Orbit.packet_complete Orbit.packet_entropy
python3 tools/registration_map.py --route Orbit.packet_complete Orbit.packet_pinched
python3 tools/registration_map.py --route Orbit.packet_reset Orbit.packet_balance
python3 tools/registration_map.py --route Orbit.packet_witness Orbit.packet_entry
python3 tools/registration_map.py --route Orbit.packet_joint_unit Orbit.word_cancel
python3 tools/registration_map.py --route Orbit.observer_field Orbit.observer_total
python3 tools/registration_map.py --route Orbit.observer_total Orbit.packet_balance
python3 tools/registration_map.py --route Orbit.observer_field Orbit.excess_field
python3 tools/registration_map.py --route Orbit.observer_prices Orbit.packet_reset
python3 tools/registration_map.py --route Orbit.observer_obstruction Orbit.observer_binary
python3 tools/registration_map.py --route Orbit.observer_obstruction Orbit.excess_limit
python3 tools/registration_map.py --route Orbit.pattern_window Orbit.target_window
python3 tools/registration_map.py --route Orbit.pattern_window Orbit.relative_pair
python3 tools/registration_map.py --route Orbit.pattern_gibbs Orbit.comparisonGibbs
python3 tools/registration_map.py --route Orbit.comparison_ceiling Orbit.relative_pair
python3 tools/registration_map.py --route Orbit.target_window Orbit.competition_iff
python3 tools/registration_map.py --route Orbit.target_window Orbit.target_between
python3 tools/registration_map.py --route Orbit.competition_iff Orbit.target_inverse
python3 tools/registration_map.py --route Orbit.overlap_window Orbit.target_window
python3 tools/registration_map.py --route Orbit.overlap_window Orbit.competition_iff
python3 tools/registration_map.py --route Orbit.overlap_window Orbit.overlap_rival
python3 tools/registration_map.py --route Orbit.overlap_window Orbit.overlap_sum
python3 tools/registration_map.py --route Orbit.overlap_energy_gap Orbit.overlap_bound
python3 tools/registration_map.py --route Orbit.overlap_energy_gap Orbit.overlap_site
python3 tools/registration_map.py --route Orbit.bath_selection Orbit.collective_balance
python3 tools/registration_map.py --route Orbit.bath_residual Orbit.thermal_jump
python3 tools/registration_map.py --route Orbit.collective_balance Orbit.jump_cancel
python3 tools/registration_map.py --route Orbit.port_window Orbit.port_unique
python3 tools/registration_map.py --route Orbit.port_steady Orbit.port_rates
python3 tools/registration_map.py --route Orbit.port_rates Orbit.port_scale
python3 tools/registration_map.py --route Orbit.current_selection Orbit.port_current
python3 tools/registration_map.py --route Orbit.port_current Orbit.port_unit
python3 tools/registration_map.py --route Orbit.interference_port Orbit.collectiveJump
python3 tools/registration_map.py --route Orbit.port_relaxes Orbit.port_decay
python3 tools/registration_map.py --route Orbit.port_capture Orbit.port_relaxes
python3 tools/registration_map.py --route Orbit.port_capture Orbit.ground_path
python3 tools/registration_map.py --route Orbit.selection_export Orbit.fill_derivative
python3 tools/registration_map.py --route Orbit.selection_export Orbit.port_window
python3 tools/registration_map.py --route Orbit.selection_export Orbit.port_current
python3 tools/registration_map.py --route Orbit.contact_selection Orbit.read_response
python3 tools/registration_map.py --route Orbit.read_response Orbit.exchange_diff
python3 tools/registration_map.py --route Orbit.port_energy Orbit.exchange_energy
python3 tools/registration_map.py --route Orbit.exchange_unit Orbit.exchange_adjoint
python3 tools/registration_map.py --route Orbit.contact_state_limit Orbit.factor_small
python3 tools/registration_map.py --route Orbit.contact_history_limit Orbit.phase_entry
python3 tools/registration_map.py --route Orbit.finite_survival Orbit.phase_contacts
python3 tools/registration_map.py --route Orbit.empty_contact Orbit.phase_entry
python3 tools/registration_map.py --route Orbit.batch_field Orbit.contact_history_limit
python3 tools/registration_map.py --route Orbit.batch_field Orbit.entropy_trace
python3 tools/registration_map.py --route Orbit.batch_budget Orbit.bounds
python3 tools/registration_map.py --route Orbit.history_density Orbit.phase_density
python3 tools/registration_map.py --route Orbit.energy_field Orbit.phase_resolve
python3 tools/registration_map.py --route Orbit.energy_limit Orbit.energy_classes
python3 tools/registration_map.py --route Orbit.phase_alias Orbit.phase_wrap
python3 tools/registration_map.py --route Orbit.energy_entropy Orbit.energy_density
python3 tools/registration_map.py --route Orbit.finite_gap_field Orbit.residual_hit
python3 tools/registration_map.py --route Orbit.gap_survives Orbit.residual_floor
python3 tools/registration_map.py --route Orbit.gap_gate Orbit.control_energy
python3 tools/registration_map.py --route Orbit.gap_history Orbit.gap_same
python3 tools/registration_map.py --route Orbit.reuse_criterion Orbit.triple_phase
python3 tools/registration_map.py --route Orbit.reuse_criterion Orbit.balanced_gap
python3 tools/registration_map.py --route Orbit.fresh_echo_loss Orbit.retained_inverse
python3 tools/registration_map.py --route Orbit.fresh_echo_loss Orbit.matched_gap
python3 tools/registration_map.py --route Orbit.cut_info_field Orbit.gap_auxiliary
python3 tools/registration_map.py --route Orbit.cut_info_bounds Orbit.gap_marginal
python3 tools/registration_map.py --route Orbit.cut_info_pos Orbit.gap_info_pos
python3 tools/registration_map.py --route Orbit.gap_info_relative Orbit.gap_information
python3 tools/registration_map.py --route Orbit.bank_field Orbit.bank_restored
python3 tools/registration_map.py --route Orbit.bank_field Orbit.bank_bit
python3 tools/registration_map.py --route Orbit.bank_recover Orbit.bank_unit
python3 tools/registration_map.py --route Orbit.interval_size Orbit.bank_size
python3 tools/registration_map.py --route Orbit.bank_list_info Orbit.gap_information
python3 tools/registration_map.py --route Orbit.maximum_field Orbit.hidden_maximum
python3 tools/registration_map.py --route Orbit.maximum_field Orbit.hidden_projection
python3 tools/registration_map.py --route Orbit.hidden_recovery Orbit.view_iff
python3 tools/registration_map.py --route Orbit.interval_split Orbit.bank_split
python3 tools/registration_map.py --route Orbit.partial_inverse Orbit.bank_recover
python3 tools/registration_map.py --route Orbit.path_area Orbit.linked_output
python3 tools/registration_map.py --route Orbit.path_maximum Orbit.hidden_maximum
python3 tools/registration_map.py --route Orbit.split_failure Orbit.path_attains
python3 tools/registration_map.py --route Orbit.path_area Orbit.cut_info_eq
python3 tools/registration_map.py --route Orbit.word_weighted Orbit.sector_law
python3 tools/registration_map.py --route Orbit.word_weighted Orbit.gap_info_step
python3 tools/registration_map.py --route Orbit.split_word_exceeds Orbit.weighted_steps
python3 tools/registration_map.py --route Orbit.word_gain_ambiguity Orbit.sector_blind
python3 tools/registration_map.py --route Orbit.branch_error Orbit.branch_first
python3 tools/registration_map.py --route Orbit.branch_unique Orbit.branch_test
python3 tools/registration_map.py --route Orbit.pulled_contacts Orbit.pulled_gain
python3 tools/registration_map.py --route Orbit.pulled_unpaid Orbit.pulled_words
python3 tools/registration_map.py --route Orbit.pulled_memory Orbit.pulled_branches
python3 tools/registration_map.py --route Orbit.scan_bank_field Orbit.retained_entropy
python3 tools/registration_map.py --route Orbit.scan_saturates Orbit.fresh_prediction
python3 tools/registration_map.py --route Orbit.resolved_exact Orbit.word_final
python3 tools/registration_map.py --route Orbit.bank_field_parts Orbit.ledger_parts
python3 tools/registration_map.py --route Orbit.bank_field_parts Orbit.interval_info
python3 tools/registration_map.py --route Orbit.pencil_exact Orbit.predictor_nonneg
python3 tools/registration_map.py --route Orbit.branch_bank_field Orbit.gram_entropy
python3 tools/registration_map.py --route Orbit.branch_saturation Orbit.gram_diagonal
python3 tools/registration_map.py --route Orbit.gram_relative Orbit.branch_product
python3 tools/registration_map.py --route Orbit.capacity_shortfall Orbit.word_capacity
python3 tools/registration_map.py --route Orbit.branch_registration Orbit.separate_prefix
python3 tools/registration_map.py --route Orbit.mixed_bank_field Orbit.mixed_exact
python3 tools/registration_map.py --route Orbit.mixed_relative Orbit.component_input
python3 tools/registration_map.py --route Orbit.mixed_relative Orbit.component_output
python3 tools/registration_map.py --route Orbit.mixed_registration Orbit.ledger_exact
python3 tools/registration_map.py --route Orbit.mixed_shortfall Orbit.mixed_capacity
python3 tools/registration_map.py --route Orbit.dimension_price Orbit.mixed_capacity
python3 tools/registration_map.py --route Orbit.thermal_shortfall Orbit.faithful_zero
python3 tools/registration_map.py --route Orbit.einstein_thermal_gap Orbit.bank_field_parts
python3 tools/registration_map.py --route Orbit.faithful_bank_gap Orbit.pencil_exact
python3 tools/registration_map.py --route Orbit.area_dimension Orbit.support_exp
python3 tools/registration_map.py --route Orbit.thermal_no_cross Orbit.thermal_return
python3 tools/registration_map.py --route Orbit.thermal_bank_price Orbit.gibbs_distance
python3 tools/registration_map.py --route Orbit.thermal_correction_bound Orbit.thermal_account
python3 tools/registration_map.py --route Orbit.thermal_field_account Orbit.bank_field_parts
python3 tools/registration_map.py --route Orbit.thermal_field_account Orbit.thermal_bank_account
python3 tools/registration_map.py --route Orbit.interval_gate_needed Orbit.gate_expansion
python3 tools/registration_map.py --route Orbit.gate_work_field Orbit.readout_neutral
python3 tools/registration_map.py --route Orbit.gate_work_field Orbit.gate_interval
python3 tools/registration_map.py --route Orbit.degenerate_budget Orbit.gate_witness
python3 tools/registration_map.py --route Orbit.gate_bank Orbit.gate_resource
python3 tools/registration_map.py --route Orbit.rate_contacts Orbit.rate_gap
python3 tools/registration_map.py --route Orbit.rate_contacts Orbit.balanced_gap
python3 tools/registration_map.py --route Orbit.rate_threshold Orbit.reference_split
python3 tools/registration_map.py --route Orbit.rate_transition Orbit.gate_expansion
python3 tools/registration_map.py --route Orbit.rate_interval Orbit.rate_reference
python3 tools/registration_map.py --route Orbit.micro_spectrum Orbit.micro_pair
python3 tools/registration_map.py --route Orbit.micro_contacts Orbit.balanced_gap
python3 tools/registration_map.py --route Orbit.micro_fit Orbit.micro_edge
python3 tools/registration_map.py --route Orbit.micro_normal Orbit.micro_column
python3 tools/registration_map.py --route Orbit.coherence_witness Orbit.different_coherence
python3 tools/registration_map.py --route Orbit.fresh_entropy Orbit.isolated_decay
python3 tools/registration_map.py --route Orbit.fresh_dephase Orbit.micro_balance
python3 tools/registration_map.py --route Orbit.fresh_entropy Orbit.contact_kraus
python3 tools/registration_map.py --route Orbit.fresh_neutral Orbit.contact_sector
python3 tools/registration_map.py --route Orbit.isolated_decay Orbit.micro_edge
python3 tools/registration_map.py --route Orbit.resonant_entropy Orbit.pair_boundary
python3 tools/registration_map.py --route Orbit.resonant_decay Orbit.contact_gap
python3 tools/registration_map.py --route Orbit.resonant_decay Orbit.block_single
python3 tools/registration_map.py --route Orbit.resonant_decay Orbit.pair_transfer
python3 tools/registration_map.py --route Orbit.resonant_dephase Orbit.contact_equilibrium
python3 tools/registration_map.py --route Orbit.finite_simulator_gap Orbit.power_returns
python3 tools/registration_map.py --route Orbit.finite_simulator_gap Orbit.resonant_decay
python3 tools/registration_map.py --route Orbit.late_separation Orbit.retained_replay
python3 tools/registration_map.py --route Orbit.retained_reversal Orbit.entropy_limit
python3 tools/registration_map.py --route Orbit.reuse_entropy_gap Orbit.kept_start
python3 tools/registration_map.py --route Orbit.spin_cycle Orbit.swap_product
python3 tools/registration_map.py --route Orbit.spin_extractable Orbit.bit_mixing
python3 tools/registration_map.py --route Orbit.rotation_bound Orbit.exchange_mean
python3 tools/registration_map.py --route Orbit.roll_obstruction Orbit.resonant_decay
python3 tools/registration_map.py --route Orbit.roll_depth Orbit.kept_first
python3 tools/registration_map.py --route Orbit.record_consistency Orbit.frame_remote
python3 tools/registration_map.py --route Orbit.roll_gain Orbit.output_step
python3 tools/registration_map.py --route Orbit.relay_optimal Orbit.equal_entropy_floor
python3 tools/registration_map.py --route Orbit.relay_floor Orbit.product_gibbs
python3 tools/registration_map.py --route Orbit.relay_yield Orbit.spin_work
python3 tools/registration_map.py --route Orbit.relay_storage Orbit.relay_transfer
python3 tools/registration_map.py --route Orbit.relay_budget Orbit.product_mean
python3 tools/registration_map.py --route Orbit.horizon_activation KerrNewman.first_law_hasDerivAt_J
python3 tools/registration_map.py --route Orbit.exterior_activation KerrNewman.omegaZAMO_tendsto_horizonOmega
python3 tools/registration_map.py --route Orbit.horizon_mean_window Orbit.spin_square
python3 tools/registration_map.py --route Orbit.horizon_mean_window Orbit.relay_yield
python3 tools/registration_map.py --route Orbit.horizon_activation Orbit.draw_window
python3 tools/registration_map.py --route Orbit.horizon_mismatch Orbit.spin_draw_strict
python3 tools/registration_map.py --route Orbit.exterior_activation Orbit.spin_work
python3 tools/registration_map.py --route Orbit.matched_horizon_draw Orbit.spin_draw_strict
python3 tools/registration_map.py --route Orbit.matched_horizon_draw Orbit.swap_levels
python3 tools/registration_map.py --route Orbit.matched_horizon_draw Orbit.exchange_mean
python3 tools/registration_map.py --route Orbit.next_step_lock Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.next_step_lock Orbit.detuned_lock
python3 tools/registration_map.py --route Orbit.rotor_threshold Orbit.spin_extractable
python3 tools/registration_map.py --route Orbit.spin_detunes Orbit.spin_square
python3 tools/registration_map.py --route Orbit.track_tapers Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.no_flat_receiver Orbit.track_required
python3 tools/registration_map.py --route Orbit.track_penrose KerrNewman.penrose_extractable_work_le
python3 tools/registration_map.py --route Orbit.track_directed Orbit.reciprocal_steps
python3 tools/registration_map.py --route Orbit.track_observables Orbit.basis_conserves
python3 tools/registration_map.py --route Orbit.track_cycle Orbit.track_transition
python3 tools/registration_map.py --route Orbit.registered_half Orbit.reciprocal_steps
python3 tools/registration_map.py --route Orbit.flight_cost Orbit.flight_match
python3 tools/registration_map.py --route Orbit.flight_cost Orbit.reciprocal_steps
python3 tools/registration_map.py --route Orbit.matched_readout Orbit.half_second
python3 tools/registration_map.py --route Orbit.matched_readout Orbit.half_entropy
python3 tools/registration_map.py --route Orbit.horizon_half Orbit.half_conserves
python3 tools/registration_map.py --route Orbit.half_registered Orbit.registered_paths
python3 tools/registration_map.py --route Orbit.transfer_surprise Orbit.label_surprise
python3 tools/registration_map.py --route Orbit.transfer_coarsen Orbit.flight_entry
python3 tools/registration_map.py --route Orbit.transfer_surprise Orbit.transfer_collision
python3 tools/registration_map.py --route Orbit.horizon_read_budget Orbit.transfer_collision
python3 tools/registration_map.py --route Orbit.horizon_read_budget Orbit.read_shell
python3 tools/registration_map.py --route Orbit.horizon_read_budget Orbit.track_increment
python3 tools/registration_map.py --route Orbit.horizon_read_budget Orbit.track_rises
python3 tools/registration_map.py --route Orbit.horizon_read_budget Orbit.mean_target_bounds
python3 tools/registration_map.py --route Orbit.local_work_optimum Orbit.bit_shell_entry
python3 tools/registration_map.py --route Orbit.local_work_optimum Orbit.bit_target
python3 tools/registration_map.py --route Orbit.local_work_optimum Orbit.bit_mixing
python3 tools/registration_map.py --route Orbit.resolved_half_passive Orbit.half_readout
python3 tools/registration_map.py --route Orbit.resolved_half_passive Orbit.bit_reduced
python3 tools/registration_map.py --route Orbit.feedback_optimal Orbit.bit_unitary_drop
python3 tools/registration_map.py --route Orbit.feedback_optimal Orbit.path_mass
python3 tools/registration_map.py --route Orbit.resolved_branch Orbit.bit_shell_entry
python3 tools/registration_map.py --route Orbit.split_clear Orbit.path_state
python3 tools/registration_map.py --route Orbit.split_feedback Orbit.split_branch
python3 tools/registration_map.py --route Orbit.split_joint Orbit.split_unit
python3 tools/registration_map.py --route Orbit.pointer_transfer Orbit.transfer_collision
python3 tools/registration_map.py --route Orbit.pointer_transfer Orbit.contact_dephase
python3 tools/registration_map.py --route Orbit.sign_transfer Orbit.pointer_blank
python3 tools/registration_map.py --route Orbit.sign_transfer Orbit.phase_contacts
python3 tools/registration_map.py --route Orbit.sign_transfer Orbit.half_second
python3 tools/registration_map.py --route Orbit.held_transfer Orbit.transfer_collision
python3 tools/registration_map.py --route Orbit.held_transfer Orbit.held_entry
python3 tools/registration_map.py --route Orbit.held_pointer Orbit.held_entry
python3 tools/registration_map.py --route Orbit.held_echo Orbit.held_entry
python3 tools/registration_map.py --route Orbit.held_entropy Orbit.held_limit
python3 tools/registration_map.py --route Orbit.held_entropy Orbit.held_positive
python3 tools/registration_map.py --route Orbit.held_single_entropy Orbit.held_unit
python3 tools/registration_map.py --route Orbit.shared_history Orbit.weight_limit
python3 tools/registration_map.py --route Orbit.shared_history Orbit.held_entry
python3 tools/registration_map.py --route Orbit.shared_history Orbit.finite_offsets
python3 tools/registration_map.py --route Orbit.shared_history Orbit.nonresonant_zero
python3 tools/registration_map.py --route Orbit.shared_history Orbit.weighted_integrable
python3 tools/registration_map.py --route Orbit.shared_reversal Orbit.held_echo
python3 tools/registration_map.py --route Orbit.shared_ratio_field Orbit.bounded_ratio
python3 tools/registration_map.py --route Orbit.shared_ratio_field Orbit.history_resonance_limit
python3 tools/registration_map.py --route Orbit.shared_ratio_field Orbit.ensemble_positive
python3 tools/registration_map.py --route Orbit.typical_history Orbit.finite_gap_roots
python3 tools/registration_map.py --route Orbit.typical_history Orbit.ratio_mean
python3 tools/registration_map.py --route Orbit.shared_ratio_field Orbit.field
python3 tools/registration_map.py --route Orbit.radix_field Orbit.window_cancel
python3 tools/registration_map.py --route Orbit.radix_field Orbit.radix_gap
python3 tools/registration_map.py --route Orbit.radix_field Orbit.radix_offset
python3 tools/registration_map.py --route Orbit.radix_field Orbit.field
python3 tools/registration_map.py --route Orbit.exact_radix_entropy Orbit.mean_step
python3 tools/registration_map.py --route Orbit.radix_distinct Orbit.radix_width
python3 tools/registration_map.py --route Orbit.exact_radix Orbit.separated_history
python3 tools/registration_map.py --route Orbit.driven_exact Orbit.exact_radix
python3 tools/registration_map.py --route Orbit.driven_exact Orbit.shift_read
python3 tools/registration_map.py --route Orbit.driven_exact Orbit.label_gate_unit
python3 tools/registration_map.py --route Orbit.no_finite_past Orbit.collapsed_roots
python3 tools/registration_map.py --route Orbit.past_clear Orbit.hidden_branches
python3 tools/registration_map.py --route Orbit.past_clear Orbit.past_read
python3 tools/registration_map.py --route Orbit.past_clear Orbit.phase_onto
python3 tools/registration_map.py --route Orbit.prepared_entry Orbit.shift_read
python3 tools/registration_map.py --route Orbit.prepared_entry Orbit.advanced_gate
python3 tools/registration_map.py --route Orbit.prepared_field Orbit.history_resonance_limit
python3 tools/registration_map.py --route Orbit.prepared_budget Orbit.bounds
python3 tools/registration_map.py --route Orbit.mixture_exact Orbit.cell_cancel
python3 tools/registration_map.py --route Orbit.mixture_exact Orbit.radix_separated
python3 tools/registration_map.py --route Orbit.mixture_exact Orbit.prepared_mixture
python3 tools/registration_map.py --route Orbit.uniform_depth Orbit.translate_law
python3 tools/registration_map.py --route Orbit.uniform_depth Orbit.cell_exact
python3 tools/registration_map.py --route Orbit.uniform_depth Orbit.spectral_left
python3 tools/registration_map.py --route Orbit.uniform_depth_entropy Orbit.density_subsequence
python3 tools/registration_map.py --route Orbit.moving_registration Orbit.uniform_depth
python3 tools/registration_map.py --route Orbit.moving_registration Orbit.entropy_limit
python3 tools/registration_map.py --route Orbit.readout_marginal Orbit.product_words
python3 tools/registration_map.py --route Orbit.readout_recover Orbit.tone_orthogonal
python3 tools/registration_map.py --route Orbit.readout_from_past Orbit.past_decode
python3 tools/registration_map.py --route Orbit.matched_beat_readout Orbit.exchange_iff_gap
python3 tools/registration_map.py --route Orbit.matched_beat_readout Orbit.product_words
python3 tools/registration_map.py --route Orbit.beat_leak Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.grid_slows Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.trigger_readout Orbit.first_beat_iff
python3 tools/registration_map.py --route Orbit.trigger_readout Orbit.track_rises
python3 tools/registration_map.py --route Orbit.shadow_capacity Orbit.hidden_branches
python3 tools/registration_map.py --route Orbit.three_rows_iff Orbit.chart_minimum
python3 tools/registration_map.py --route Orbit.paired_partial Orbit.mask_uniform
python3 tools/registration_map.py --route Orbit.paired_information Orbit.collective_injective
python3 tools/registration_map.py --route Orbit.quantum_record_control Orbit.full_correlation
python3 tools/registration_map.py --route Orbit.partial_price Orbit.partial_blind
python3 tools/registration_map.py --route Orbit.noisy_information Orbit.uniform_shift_joint
python3 tools/registration_map.py --route Orbit.noisy_information Orbit.collective_injective
python3 tools/registration_map.py --route Orbit.independent_target_budget Orbit.difference_cost
python3 tools/registration_map.py --route Orbit.sharp_target_budget Orbit.shift_entropy
python3 tools/registration_map.py --route Orbit.flat_target_blind Orbit.group_information
python3 tools/registration_map.py --route Orbit.local_information Orbit.pass_sum
python3 tools/registration_map.py --route Orbit.local_information Orbit.paired_information
python3 tools/registration_map.py --route Orbit.local_rotor_gate Orbit.add_matched_conserves
python3 tools/registration_map.py --route Orbit.matched_clear Orbit.partial_flat
python3 tools/registration_map.py --route Orbit.blank_depth Orbit.input_cone
python3 tools/registration_map.py --route Orbit.wheel_rotor Orbit.wheel_inverse
python3 tools/registration_map.py --route Orbit.lap_loss_return Orbit.wheel_motion
python3 tools/registration_map.py --route Orbit.full_lap_iff Orbit.scaled_information
python3 tools/registration_map.py --route Orbit.lap_measurement_iff Orbit.wheel_laps
python3 tools/registration_map.py --route Orbit.lap_measurement_iff Orbit.root_sum
python3 tools/registration_map.py --route Orbit.steady_measurement Orbit.load_inverse
python3 tools/registration_map.py --route Orbit.fixed_channel_iff Orbit.shift_moment
python3 tools/registration_map.py --route Orbit.stationary_load_iff Orbit.wheel_laps
python3 tools/registration_map.py --route Orbit.orbit_channel_limit Orbit.orbit_telescope
python3 tools/registration_map.py --route Orbit.observer_measurement Orbit.wheel_motion
python3 tools/registration_map.py --route Orbit.probe_conservation Orbit.wheel_preserves
python3 tools/registration_map.py --route Orbit.probe_first_lap Orbit.phase_power
python3 tools/registration_map.py --route Orbit.probe_first_lap Orbit.coherent_trace
python3 tools/registration_map.py --route Orbit.probe_first_lap Orbit.root_sum
python3 tools/registration_map.py --route Orbit.probe_revival Orbit.wheel_returns
python3 tools/registration_map.py --route Orbit.seed_density Orbit.coherent_norm
python3 tools/registration_map.py --route Orbit.held_return Orbit.kept_read
python3 tools/registration_map.py --route Orbit.held_return Orbit.probe_revival
python3 tools/registration_map.py --route Orbit.held_probe_entry Orbit.persistent_reduction
python3 tools/registration_map.py --route Orbit.archive_probability Orbit.frame_orthogonal
python3 tools/registration_map.py --route Orbit.archived_recovery Orbit.first_norm
python3 tools/registration_map.py --route Orbit.sent_protected Orbit.kept_read
python3 tools/registration_map.py --route Orbit.sent_distribution Orbit.archive_norm
python3 tools/registration_map.py --route Orbit.sent_distribution Orbit.line_carries
python3 tools/registration_map.py --route Orbit.port_recovery Orbit.symbol_return
python3 tools/registration_map.py --route Orbit.open_history_count Orbit.emission_inverse
python3 tools/registration_map.py --route Orbit.emitted_price Orbit.scatter_keeps
python3 tools/registration_map.py --route Orbit.emitted_price Orbit.word_restores
python3 tools/registration_map.py --route Orbit.packet_pinching Orbit.emitted_location
python3 tools/registration_map.py --route Orbit.pair_hidden Orbit.line_basis
python3 tools/registration_map.py --route Orbit.hidden_superpositions Orbit.word_restores
python3 tools/registration_map.py --route Orbit.hidden_superpositions Orbit.local_cross_zero
python3 tools/registration_map.py --route Orbit.line_readback Orbit.gather_inverse
python3 tools/registration_map.py --route Orbit.ray_threshold Orbit.accessible_iff
python3 tools/registration_map.py --route Orbit.rail_dephase Orbit.ray_backward
python3 tools/registration_map.py --route Orbit.ray_redundancy Orbit.ray_pattern
python3 tools/registration_map.py --route Orbit.copies_price Orbit.ray_pattern
python3 tools/registration_map.py --route Orbit.finite_copy_limit Orbit.ray_energy
python3 tools/registration_map.py --route Orbit.funded_visibility Orbit.ray_threshold
python3 tools/registration_map.py --route Orbit.funded_visibility Orbit.spin_curve_smooth
python3 tools/registration_map.py --route Orbit.funded_visibility Orbit.ray_energy
python3 tools/registration_map.py --route Orbit.funded_spin_accelerates Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.funded_gate Orbit.track_conserves
python3 tools/registration_map.py --route Orbit.spin_receipt Orbit.spin_transport
python3 tools/registration_map.py --route Orbit.spin_receipt Orbit.rail_bill
python3 tools/registration_map.py --route Orbit.spin_alphabet Orbit.funded_spin_accelerates
python3 tools/registration_map.py --route Orbit.spin_word_entropy Orbit.draw_writes
python3 tools/registration_map.py --route Orbit.spin_pinches Orbit.local_cross_zero
python3 tools/registration_map.py --route Orbit.draw_commutes Orbit.draw_balance
python3 tools/registration_map.py --route Orbit.mode_select Orbit.funded_spin_accelerates
python3 tools/registration_map.py --route Orbit.mode_evolution Orbit.mode_projection
python3 tools/registration_map.py --route Orbit.mode_unitary Orbit.draw_unitary
python3 tools/registration_map.py --route Orbit.mode_conserves Orbit.draw_balance
python3 tools/registration_map.py --route Orbit.mode_rotor Orbit.first_beat_iff
python3 tools/registration_map.py --route Orbit.mode_rotor Orbit.spin_token_energy
python3 tools/registration_map.py --route Orbit.series_dephase_iff Orbit.noWrite_iff
python3 tools/registration_map.py --route Orbit.series_dephase_iff Orbit.terminal_blank
python3 tools/registration_map.py --route Orbit.series_dephase_iff Orbit.fresh_support
python3 tools/registration_map.py --route Orbit.series_dephase_iff Orbit.quiet_norm
python3 tools/registration_map.py --route Orbit.chance_actual Orbit.mode_probability
python3 tools/registration_map.py --route Orbit.history_finite Orbit.shift_read
python3 tools/registration_map.py --route Orbit.history_bound Orbit.history_double
python3 tools/registration_map.py --route Orbit.history_finite Orbit.visible_iterate
python3 tools/registration_map.py --route Orbit.rotor_history Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.rotor_history Orbit.series_dephase_iff
python3 tools/registration_map.py --route Orbit.rotor_history Orbit.history_product
python3 tools/registration_map.py --route Orbit.rotor_returns Orbit.first_beat_iff
python3 tools/registration_map.py --route Orbit.rotor_returns Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.rotor_returns Orbit.return_readout
python3 tools/registration_map.py --route Orbit.rotor_returns Orbit.series_dephase_iff
python3 tools/registration_map.py --route Orbit.rotor_returns Orbit.orbit_envelope
python3 tools/registration_map.py --route Orbit.orbit_average Orbit.orbit_bill
python3 tools/registration_map.py --route Orbit.spin_mixture Orbit.channel_population
python3 tools/registration_map.py --route Orbit.spin_mixture Orbit.series_cross
python3 tools/registration_map.py --route Orbit.label_gibbs Orbit.reference_split
python3 tools/registration_map.py --route Orbit.label_gibbs Orbit.label_residual
python3 tools/registration_map.py --route Orbit.rotor_entropy Orbit.entropy_limit
python3 tools/registration_map.py --route Orbit.rotor_entropy Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.rotor_entropy Orbit.orbit_envelope
python3 tools/registration_map.py --route Orbit.carrier_total Orbit.mode_conserves
python3 tools/registration_map.py --route Orbit.carrier_balance Orbit.trace_pair
python3 tools/registration_map.py --route Orbit.first_sent Orbit.fresh_blank
python3 tools/registration_map.py --route Orbit.paid_mixture Orbit.spin_mixture
python3 tools/registration_map.py --route Orbit.paid_mixture Orbit.carrier_total
python3 tools/registration_map.py --route Orbit.rotor_pair_limit Orbit.label_limit
python3 tools/registration_map.py --route Orbit.rotor_pair_limit Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.emitted_entropy Orbit.pair_diagonal
python3 tools/registration_map.py --route Orbit.pair_diagonal Orbit.draw_writes
python3 tools/registration_map.py --route Orbit.pair_diagonal Orbit.chance_actual
python3 tools/registration_map.py --route Orbit.pair_entry Orbit.fresh_label
python3 tools/registration_map.py --route Orbit.pair_reset Orbit.emitted_entropy
python3 tools/registration_map.py --route Orbit.pair_flag_reset Orbit.written_flag
python3 tools/registration_map.py --route Orbit.slot_strength Orbit.chance_actual
python3 tools/registration_map.py --route Orbit.slot_strength Orbit.terminal_blank
python3 tools/registration_map.py --route Orbit.slot_entropy_rise Orbit.slot_cross
python3 tools/registration_map.py --route Orbit.slot_marginals Orbit.fresh_iso
python3 tools/registration_map.py --route Orbit.slot_witness Orbit.slot_marginals
python3 tools/registration_map.py --route Orbit.slot_witness Orbit.slot_entropy_rise
python3 tools/registration_map.py --route Orbit.flag_reuse Orbit.spin_mixture
python3 tools/registration_map.py --route Orbit.flag_half_turn Orbit.flag_clean
python3 tools/registration_map.py --route Orbit.slot_read_rotor Orbit.spin_detunes
python3 tools/registration_map.py --route Orbit.slot_read_rotor Orbit.slot_marginals
python3 tools/registration_map.py --route Orbit.slot_read_rotor Orbit.slot_strength
python3 tools/registration_map.py --route Orbit.slot_read_rotor Orbit.entropy_limit
python3 tools/registration_map.py --route Orbit.slot_read_rotor Orbit.orbit_envelope
python3 tools/registration_map.py --route Orbit.equal_blind Orbit.mode_conserves
python3 tools/registration_map.py --route Orbit.contrast_read Orbit.slot_unique
python3 tools/registration_map.py --route Orbit.contrast_cross Orbit.slot_strength
python3 tools/registration_map.py --route Orbit.contrast_limit Orbit.meter_entry
python3 tools/registration_map.py --route Orbit.contrast_limit Orbit.wave_balance
python3 tools/registration_map.py --route Orbit.charge_pointer Orbit.pointer_overlap
python3 tools/registration_map.py --route Orbit.flat_correlation Orbit.slot_entropy_rise
python3 tools/registration_map.py --route Orbit.flat_correlation Orbit.flat_information
python3 tools/registration_map.py --route Orbit.flat_slot Orbit.contrast_read
python3 tools/registration_map.py --route Orbit.readable_slot Orbit.pointer_given
python3 tools/registration_map.py --route Orbit.flat_recover Orbit.meter_unit
python3 tools/registration_map.py --route Orbit.flat_recover Orbit.flat_classical
python3 tools/registration_map.py --route Orbit.hidden_location Orbit.flat_blind
python3 tools/registration_map.py --route Orbit.hidden_location Orbit.branch_pinched_entropy
python3 tools/registration_map.py --route Orbit.hidden_location Orbit.flat_overlap
python3 tools/registration_map.py --route Orbit.hidden_location Orbit.branch_classical
python3 tools/registration_map.py --route Orbit.purified_channel Orbit.branch_block
python3 tools/registration_map.py --route Orbit.hidden_location Orbit.occupied_charge
python3 tools/registration_map.py --route Orbit.unknown_entropy Orbit.slot_full
python3 tools/registration_map.py --route Orbit.unknown_entropy Orbit.second_marginal
python3 tools/registration_map.py --route Orbit.unknown_entropy Orbit.flat_overlap
python3 tools/registration_map.py --route Orbit.unknown_balance Orbit.branch_bit
python3 tools/registration_map.py --route Orbit.unknown_reset Orbit.unknown_entropy
python3 tools/registration_map.py --route Orbit.fair_hidden Orbit.branch_classical
python3 tools/registration_map.py --route Orbit.fair_hidden Orbit.reference_orthogonal
python3 tools/registration_map.py --route Orbit.drive_gain Orbit.attempt_push
python3 tools/registration_map.py --route Orbit.drive_gain Orbit.paired_information
python3 tools/registration_map.py --route Orbit.drive_balance Orbit.unknown_balance
python3 tools/registration_map.py --route Orbit.drive_balance Orbit.drive_gain
python3 tools/registration_map.py --route Orbit.drive_access Orbit.partial_price
python3 tools/registration_map.py --route Orbit.drive_access Orbit.collective_clear
python3 tools/registration_map.py --route Orbit.drive_release Orbit.collective_decode
python3 tools/registration_map.py --route Orbit.missing_obstruction Orbit.missing_collision
python3 tools/registration_map.py --route Orbit.gather_output Orbit.collective_decode
python3 tools/registration_map.py --route Orbit.isolated_reuse Orbit.one_reuse
python3 tools/registration_map.py --route Orbit.joint_reuse Orbit.paired_injective
python3 tools/registration_map.py --route Orbit.reuse_residual_floor Orbit.residual_budget
python3 tools/registration_map.py --route Orbit.residual_tight Orbit.gather_output
python3 tools/registration_map.py --route Orbit.drive_reuse Orbit.joint_reuse
python3 tools/registration_map.py --route Orbit.drive_reuse Orbit.paired_information
python3 tools/registration_map.py --route Orbit.drive_swaps Orbit.cell_exchange
python3 tools/registration_map.py --route Orbit.drive_swaps Orbit.cell_gibbs
python3 tools/registration_map.py --route Orbit.drive_swaps Orbit.cell_tangent
python3 tools/registration_map.py --route Orbit.drive_swaps Orbit.drive_gain
python3 tools/registration_map.py --route Orbit.drive_swaps Orbit.cell_end
python3 tools/registration_map.py --route Orbit.drive_swaps Orbit.cell_limit
python3 tools/registration_map.py --route Orbit.swap_gap_limit Orbit.cell_error
python3 tools/registration_map.py --route Orbit.motor_draw Orbit.motor_conserves
python3 tools/registration_map.py --route Orbit.motor_draw Orbit.motor_trace
python3 tools/registration_map.py --route Orbit.motor_thermal Orbit.cell_gibbs
python3 tools/registration_map.py --route Orbit.motor_error Orbit.cell_end
python3 tools/registration_map.py --route Orbit.motor_limit Orbit.motor_product
python3 tools/registration_map.py --route Orbit.motor_limit Orbit.motor_mean
python3 tools/registration_map.py --route Orbit.motor_limit Orbit.drive_swaps
python3 tools/registration_map.py --route Orbit.motor_overdraw Orbit.motor_support
python3 tools/registration_map.py --route Orbit.motor_overdraw Orbit.motor_peak
python3 tools/registration_map.py --route Orbit.motor_overdraw Orbit.swap_gap_limit
python3 tools/registration_map.py --route Orbit.path_cap Orbit.reserve_order
python3 tools/registration_map.py --route Orbit.path_cap Orbit.spent_step
python3 tools/registration_map.py --route Orbit.short_bound Orbit.cell_bounds
python3 tools/registration_map.py --route Orbit.short_bound Orbit.motor_mean
python3 tools/registration_map.py --route Orbit.reserve_sufficient Orbit.path_cap
python3 tools/registration_map.py --route Orbit.funded_accuracy Orbit.funded_agrees
python3 tools/registration_map.py --route Orbit.funded_accuracy Orbit.motor_error
python3 tools/registration_map.py --route Orbit.funded_accuracy Orbit.reserve_eventual
python3 tools/registration_map.py --route Orbit.funded_accuracy Orbit.motor_product
python3 tools/registration_map.py --route Orbit.reserve_ceiling Orbit.reserve_order
python3 tools/registration_map.py --route Orbit.reserve_ceiling Orbit.spent_step
python3 tools/registration_map.py --route Orbit.reserve_exact Orbit.reserve_witness
python3 tools/registration_map.py --route Orbit.reserve_exact Orbit.reserve_ceiling
python3 tools/registration_map.py --route Orbit.reserve_risk_zero Orbit.motor_support
python3 tools/registration_map.py --route Orbit.fair_guarded Orbit.reserve_fair
python3 tools/registration_map.py --route Orbit.fair_guarded Orbit.funded_agrees
python3 tools/registration_map.py --route Orbit.guarded_mean_limit Orbit.motor_mean
python3 tools/registration_map.py --route Orbit.guarded_mean_limit Orbit.drive_swaps
python3 tools/registration_map.py --route Orbit.ramp_emission Orbit.pair_diagonal
python3 tools/registration_map.py --route Orbit.ramp_entropy Orbit.emission_flat
python3 tools/registration_map.py --route Orbit.ramp_entropy Orbit.ramp_injective
python3 tools/registration_map.py --route Orbit.ramp_operation Orbit.ramp_load
python3 tools/registration_map.py --route Orbit.ramp_operation Orbit.motor_mean
python3 tools/registration_map.py --route Orbit.ramp_operation Orbit.motor_error
python3 tools/registration_map.py --route Orbit.ramp_risk Orbit.ramp_spent
python3 tools/registration_map.py --route Orbit.ramp_tail Orbit.motor_thermal
python3 tools/registration_map.py --route Orbit.ramp_accuracy Orbit.ramp_risk
python3 tools/registration_map.py --route Orbit.ramp_accuracy Orbit.funded_error
python3 tools/registration_map.py --route Orbit.ramp_refused Orbit.reserve_order
python3 tools/registration_map.py --route Orbit.ramp_exact_error Orbit.ramp_short
python3 tools/registration_map.py --route Orbit.ramp_exact_error Orbit.funded_agrees
python3 tools/registration_map.py --route Orbit.ramp_exact_error Orbit.ramp_refused
python3 tools/registration_map.py --route Orbit.ramp_count_error Orbit.ramp_risk
python3 tools/registration_map.py --route Orbit.ramp_floor Orbit.motor_thermal
python3 tools/registration_map.py --route Orbit.ramp_limit Orbit.ramp_floor
python3 tools/registration_map.py --route Orbit.ramp_limit Orbit.ramp_tail
python3 tools/registration_map.py --route Orbit.ramp_target Orbit.ramp_limit
python3 tools/registration_map.py --route Orbit.ramp_prefix_state Orbit.ramp_refused
python3 tools/registration_map.py --route Orbit.ramp_prefix_state Orbit.funded_agrees
python3 tools/registration_map.py --route Orbit.prefix_step Orbit.ramp_load
python3 tools/registration_map.py --route Orbit.prefix_entropy Orbit.cell_tangent
python3 tools/registration_map.py --route Orbit.ramp_dissipation Orbit.paid_prefix_exists
python3 tools/registration_map.py --route Orbit.ramp_dissipation Orbit.ramp_prefix_mean
python3 tools/registration_map.py --route Orbit.ramp_energy_limit Orbit.ramp_limit
python3 tools/registration_map.py --route Orbit.ramp_energy_limit Orbit.prefix_entropy
python3 tools/registration_map.py --route Orbit.ramp_zero_gain Orbit.ramp_energy_limit
python3 tools/registration_map.py --route Orbit.ramp_probe_balance Orbit.unknown_balance
python3 tools/registration_map.py --route Orbit.ramp_probe_balance Orbit.ramp_energy_limit
python3 tools/registration_map.py --route Orbit.signal_blocks Orbit.pair_diagonal
python3 tools/registration_map.py --route Orbit.signal_kept Orbit.signal_blocks
python3 tools/registration_map.py --route Orbit.signal_load Orbit.ramp_emission
python3 tools/registration_map.py --route Orbit.signal_information Orbit.signal_unit
python3 tools/registration_map.py --route Orbit.signal_information Orbit.unknown_entropy
python3 tools/registration_map.py --route Orbit.signal_separated Orbit.branch_classical
python3 tools/registration_map.py --route Orbit.signal_cost Orbit.signal_law
python3 tools/registration_map.py --route Orbit.signal_cost Orbit.ramp_dissipation
python3 tools/registration_map.py --route Orbit.signal_cost Orbit.signal_information
python3 tools/registration_map.py --route Orbit.signal_balance Orbit.ramp_energy_limit
python3 tools/registration_map.py --route Orbit.signal_balance Orbit.signal_probe
python3 tools/registration_map.py --route Orbit.signal_split Orbit.signal_separated
python3 tools/registration_map.py --route Orbit.signal_split Orbit.unknown_balance
python3 tools/registration_map.py --route Orbit.read_once_iff Orbit.flat_overlap
python3 tools/registration_map.py --route Orbit.read_twice_iff Orbit.read_complement
python3 tools/registration_map.py --route Orbit.read_minimum Orbit.read_twice_iff
python3 tools/registration_map.py --route Orbit.rotor_fair_beat Orbit.beat_draw
python3 tools/registration_map.py --route Orbit.rotor_fair_beat Orbit.earliest_fair
python3 tools/registration_map.py --route Orbit.rotor_read_depth Orbit.signal_information
python3 tools/registration_map.py --route Orbit.rotor_read_depth Orbit.read_minimum
python3 tools/registration_map.py --route Orbit.rotor_guarded_balance Orbit.ramp_energy_limit
python3 tools/registration_map.py --route Orbit.rotor_guarded_balance Orbit.ramp_limit
python3 tools/registration_map.py --route Orbit.rotor_channel Orbit.signal_repeat
python3 tools/registration_map.py --route Orbit.rotor_channel Orbit.pair_diagonal
python3 tools/registration_map.py --route Orbit.rotor_channel Orbit.rotor_difference
python3 tools/registration_map.py --route Orbit.visit_return Orbit.signal_repeat
python3 tools/registration_map.py --route Orbit.visit_correlation Orbit.emission_channel
python3 tools/registration_map.py --route Orbit.visit_correlation Orbit.visit_slot
python3 tools/registration_map.py --route Orbit.rotor_hidden_memory Orbit.branch_bit
python3 tools/registration_map.py --route Orbit.rotor_hidden_memory Orbit.visit_correlation
python3 tools/registration_map.py --route Orbit.rotor_no_local_rule Orbit.marginal_ambiguity
python3 tools/registration_map.py --route Orbit.rotor_revisit Orbit.same_returns
python3 tools/registration_map.py --route Orbit.rotor_revisit Orbit.fresh_persists
python3 tools/registration_map.py --route Orbit.rotor_revisit Orbit.rotor_channel
python3 tools/registration_map.py --route Orbit.routed_line Orbit.route_line
python3 tools/registration_map.py --route Orbit.routed_line Orbit.visit_correlation
python3 tools/registration_map.py --route Orbit.routed_line Orbit.visit_return
python3 tools/registration_map.py --route Orbit.routed_ring Orbit.route_lap
python3 tools/registration_map.py --route Orbit.routed_first_echo Orbit.routed_ring
python3 tools/registration_map.py --route Orbit.rotor_finite_history Orbit.port_agreement
python3 tools/registration_map.py --route Orbit.rotor_finite_history Orbit.routed_first_echo
python3 tools/registration_map.py --route Orbit.rotor_finite_history Orbit.rotor_fair_beat
python3 tools/registration_map.py --route Orbit.rotor_finite_history Orbit.branch_bit
python3 tools/registration_map.py --route Orbit.phase_echo_iff Orbit.visit_return
python3 tools/registration_map.py --route Orbit.phase_echo_iff Orbit.phase_away
python3 tools/registration_map.py --route Orbit.phase_echo_iff Orbit.phase_first_return
python3 tools/registration_map.py --route Orbit.phase_finite_delay Orbit.narrow_phase
python3 tools/registration_map.py --route Orbit.rotor_phase_recovery Orbit.turn_recurrent
python3 tools/registration_map.py --route Orbit.rotor_phase_recovery Orbit.exact_turn_iff
python3 tools/registration_map.py --route Orbit.rotor_phase_recovery Orbit.return_readout
python3 tools/registration_map.py --route Orbit.rotor_phase_recovery Orbit.rotor_fair_beat
python3 tools/registration_map.py --route Orbit.rotor_phase_recovery Orbit.phase_finite_delay
python3 tools/registration_map.py --route Orbit.prefix_hit Orbit.half_mode_square
python3 tools/registration_map.py --route Orbit.all_miss Orbit.prefix_hit
python3 tools/registration_map.py --route Orbit.all_not_open Orbit.half_limit
python3 tools/registration_map.py --route Orbit.depth_echo Orbit.visit_return
python3 tools/registration_map.py --route Orbit.depth_lock Orbit.all_miss
python3 tools/registration_map.py --route Orbit.sensor_echo Orbit.half_limit
python3 tools/registration_map.py --route Orbit.sensor_echo Orbit.phase_echo_iff
python3 tools/registration_map.py --route Orbit.rotor_depth_test Orbit.rotor_fair_beat
python3 tools/registration_map.py --route Orbit.rotor_depth_test Orbit.divided_return
python3 tools/registration_map.py --route Orbit.rotor_depth_test Orbit.depth_echo
python3 tools/registration_map.py --route Orbit.rotor_depth_test Orbit.depth_lock
python3 tools/registration_map.py --route Orbit.rotor_depth_test Orbit.sensor_echo
python3 tools/registration_map.py --route Orbit.depth_inverse Orbit.edge_unique
python3 tools/registration_map.py --route Orbit.depth_advance Orbit.prefix_hit
python3 tools/registration_map.py --route Orbit.adaptive_path Orbit.depth_advance
python3 tools/registration_map.py --route Orbit.adaptive_power Orbit.adaptive_path
python3 tools/registration_map.py --route Orbit.depth_capacity Orbit.adaptive_power
python3 tools/registration_map.py --route Orbit.adaptive_rotor Orbit.rotor_channel
python3 tools/registration_map.py --route Orbit.adaptive_rotor Orbit.visit_return
python3 tools/registration_map.py --route Orbit.adaptive_rotor Orbit.visit_correlation
python3 tools/registration_map.py --route Orbit.adaptive_rotor Orbit.adaptive_path
python3 tools/registration_map.py --route Orbit.finite_depth_echo Orbit.finite_depth_hit
python3 tools/registration_map.py --route Orbit.depth_entropy_closed Orbit.adaptive_path
python3 tools/registration_map.py --route Orbit.depth_clear Orbit.depth_entropy_step
python3 tools/registration_map.py --route Orbit.depth_ceiling Orbit.depth_split
python3 tools/registration_map.py --route Orbit.doubling_clear Orbit.adaptive_power
python3 tools/registration_map.py --route Orbit.phase_sample_injective Orbit.opposite_read
python3 tools/registration_map.py --route Orbit.phase_sample_injective Orbit.prefix_hit
python3 tools/registration_map.py --route Orbit.phase_clear Orbit.phase_sample_injective
python3 tools/registration_map.py --route Orbit.depth_with_phases Orbit.phase_sample_injective
python3 tools/registration_map.py --route Orbit.decoded_fanout Orbit.prefix_hit
python3 tools/registration_map.py --route Orbit.split_evolution Orbit.divided_return
python3 tools/registration_map.py --route Orbit.split_range Orbit.split_top
python3 tools/registration_map.py --route Orbit.control_preparation Orbit.target_identity
python3 tools/registration_map.py --route Orbit.flip_ceiling Orbit.bit_projection
python3 tools/registration_map.py --route Orbit.flip_gain Orbit.bit_entropy
python3 tools/registration_map.py --route Orbit.ready_cost Orbit.control_balance
python3 tools/registration_map.py --route Orbit.relay_reassembled Orbit.relay_action
python3 tools/registration_map.py --route Orbit.random_decoupled Orbit.relay_entry
python3 tools/registration_map.py --route Orbit.blank_heat Orbit.relay_visibility
python3 tools/registration_map.py --route Orbit.relay_targets Orbit.relay_action
python3 tools/registration_map.py --route Orbit.funded_escape Orbit.ray_threshold
python3 tools/registration_map.py --route Orbit.funded_escape Orbit.rail_supply_iff
python3 tools/registration_map.py --route Orbit.escaped_clear Orbit.copies_price
python3 tools/registration_map.py --route Orbit.sign_recovery Orbit.accessible_iff
python3 tools/registration_map.py --route Orbit.common_unbounded Orbit.rail_bill
python3 tools/registration_map.py --route Orbit.transcript_chance Orbit.untouched_link
python3 tools/registration_map.py --route Orbit.path_pinched Orbit.tag_outward
python3 tools/registration_map.py --route Orbit.funded_blind Orbit.rail_supply_iff
python3 tools/registration_map.py --route Orbit.funded_blind Orbit.branch_blind
python3 tools/registration_map.py --route Orbit.pulse_future Orbit.accessible_iff
python3 tools/registration_map.py --route Orbit.pulse_intervention Orbit.untouched_link
python3 tools/registration_map.py --route Orbit.pulse_supply Orbit.rail_supply_iff
python3 tools/registration_map.py --route Orbit.matched_revival Orbit.pulse_forward
python3 tools/registration_map.py --route Orbit.pulse_clear Orbit.ray_forward
python3 tools/registration_map.py --route Orbit.gate_field Orbit.running_field
python3 tools/registration_map.py --route Orbit.gate_field Orbit.sign_diag
python3 tools/registration_map.py --route Orbit.gate_field Orbit.flip_decomposition
python3 tools/registration_map.py --route Orbit.gate_field pinch_gain_convex
python3 tools/registration_map.py --route Orbit.gate_field ContactField.residual_cont
python3 tools/registration_map.py --route Orbit.gate_field Orbit.moving_gain
python3 tools/registration_map.py --route Orbit.running_field Orbit.finite_field
python3 tools/registration_map.py --route Orbit.running_field Orbit.moving_gain
python3 tools/registration_map.py --route Orbit.running_field Orbit.moving_pop
python3 tools/registration_map.py --route Orbit.running_field PairBalance.transport
python3 tools/registration_map.py --route Orbit.running_field ContactField.frequency_limit
python3 tools/registration_map.py --route Orbit.running_field ContactField.bank_exact
python3 tools/registration_map.py --route Orbit.finite_field LedgerFromRecords.symm_eq_smul_minkowski_of_fan_vanish
python3 tools/registration_map.py --route Orbit.finite_field Orbit.fan_flux
python3 tools/registration_map.py --route Orbit.finite_field Orbit.fan_area
python3 tools/registration_map.py --route Orbit.finite_field Orbit.calibrated_iff
python3 tools/registration_map.py --route Orbit.finite_field ContactField.weak_gain
python3 tools/registration_map.py --route Orbit.excess_field Orbit.contact_load
python3 tools/registration_map.py --route Orbit.excess_field ContactField.weak_gain
python3 tools/registration_map.py --route Orbit.excess_field ContactField.energy_limit
python3 tools/registration_map.py --route Orbit.least_reset Orbit.clear_address
python3 tools/registration_map.py --route Orbit.raw_diverges ContactField.prepared
python3 tools/registration_map.py --route Orbit.assembleSchedule Orbit.register_decodes
python3 tools/registration_map.py --route Orbit.assembleSchedule Orbit.device_load
python3 tools/registration_map.py --route Orbit.assembleSchedule Orbit.read_funds
python3 tools/registration_map.py --route Orbit.scheduled_field Orbit.read_field
python3 tools/registration_map.py --route Orbit.realize_mergeFree Orbit.device_info
python3 tools/registration_map.py --route Orbit.calibrated_price Orbit.device_heat
python3 tools/registration_map.py --route Orbit.calibrated_price Orbit.calibrated_exact
python3 tools/registration_map.py --route Orbit.reading_iff Orbit.tuned_growth
python3 tools/registration_map.py --route Orbit.one_balances Orbit.common_schedule
python3 tools/registration_map.py --route Orbit.local_iff Orbit.necessary_form
python3 tools/registration_map.py --route Orbit.local_iff Orbit.saturation_balance
python3 tools/registration_map.py --route Orbit.unbounded_ring Orbit.read_entropy
python3 tools/registration_map.py --route Orbit.assembleRead Orbit.blank_slice
python3 tools/registration_map.py --route Orbit.assembleRead SpineCutBudget.completeOrbit
python3 tools/registration_map.py --route Orbit.charge_later RecordRecovery.clear_given_iff
python3 tools/registration_map.py --route Orbit.charge_later Orbit.register_decodes
python3 tools/registration_map.py --route Orbit.write_heat Orbit.register_law
python3 tools/registration_map.py --route Orbit.write_heat Orbit.decoded_step
python3 tools/registration_map.py --route Orbit.read_tight Orbit.read_law
python3 tools/registration_map.py --route Orbit.split_bounds Orbit.correlations_eq
python3 tools/registration_map.py --route Orbit.split_bounds Orbit.read_entropy
python3 tools/registration_map.py --route Orbit.read_field MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance
python3 tools/registration_map.py --route Orbit.correlation_field Orbit.blind_register
python3 tools/registration_map.py --route Orbit.correlation_field Orbit.moved_entropy
python3 tools/registration_map.py --route Orbit.correlation_field Orbit.safe_schedule
python3 tools/registration_map.py --route Orbit.correlation_field Orbit.lag_move
python3 tools/registration_map.py --route Orbit.correlation_field PhaseOrbit.average_eq
python3 tools/registration_map.py --route Orbit.correlation_field MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance
python3 tools/registration_map.py --route Orbit.minimum_ring Orbit.distinguish
python3 tools/registration_map.py --route Orbit.area_capacity Orbit.sector_step
python3 tools/registration_map.py --route Orbit.monotone_prefix Orbit.reuse
python3 tools/registration_map.py --route Orbit.pointer_field Orbit.code_tone
python3 tools/registration_map.py --route Orbit.pointer_field Orbit.reduce_eq
python3 tools/registration_map.py --route Orbit.pointer_field MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance
python3 tools/registration_map.py --route Orbit.mixed_state Orbit.pointer_law
python3 tools/registration_map.py --route Orbit.minimum Orbit.mixed_price
python3 tools/registration_map.py --route Orbit.minimum Orbit.identifies
python3 tools/registration_map.py --route Orbit.area_cost Orbit.deficit
python3 tools/registration_map.py --route Orbit.area_cost RecordRecovery.clear_given_iff
python3 tools/registration_map.py --route Orbit.assemble PhaseOrbit.squeeze
python3 tools/registration_map.py --route Orbit.assemble SpineCutBudget.completeOrbit
python3 tools/registration_map.py --route Orbit.field_gaps MeasuredSpacetime.einstein_iff_canonical_landauer_ledgers_balance
python3 tools/registration_map.py --route Orbit.field_gaps PhaseOrbit.average_eq
python3 tools/registration_map.py --route Orbit.noGap PhaseOrbit.tight_bits
python3 tools/registration_map.py --route Orbit.threshold_reset ContactRecovery.recorded_gain
python3 tools/registration_map.py --route Orbit.threshold_reset ContactRecovery.separation
python3 tools/registration_map.py --route Orbit.threshold_reset SpineCutBudget.fixed
python3 tools/registration_map.py --route repacked_spine Spine.emergent_spacetime
python3 tools/registration_map.py --route controller_decodes RecordRecovery.decodes_iff_unique
python3 tools/registration_map.py --route deadline_tolman RegistrationClock.uniform_iff_tolman
python3 tools/registration_map.py --route deadline_price RecordRecovery.clear_given_iff
python3 tools/registration_map.py --route ContactRecovery.kept_obstruction MeasurementAsErasure.partialTraceRight_measurementDilation
python3 tools/registration_map.py --common revisit_cost ContactRecovery.reset_budget
python3 tools/registration_map.py --common replay_zero ContactRecovery.reset_with_copy
python3 tools/registration_map.py --route PhaseOrbit.einstein_iff_orbit PhaseOrbit.squeeze
python3 tools/registration_map.py --route PhaseOrbit.squeeze PhaseOrbit.average_eq
python3 tools/registration_map.py --route ContactRecovery.kept_obstruction ContactRecovery.inverse_cut
python3 tools/registration_map.py --route ContactRecovery.recorded_gain ContactRecovery.moved_state
python3 tools/registration_map.py --route ContactRecovery.reuse_overrun ContactRecovery.recorded_gain
python3 tools/registration_map.py --route ContactRecovery.reuse_overrun ContactDimension.fixed_cost
python3 tools/registration_map.py --route ContactRecovery.batch_reversal ContactRecovery.coherent
python3 tools/registration_map.py --route ContactRecovery.local_obstruction ContactRecovery.passive
python3 tools/registration_map.py --route ContactRecovery.local_obstruction ContactDimension.Reuse.transfer_grows
python3 tools/registration_map.py --route ContactRecovery.separation ContactField.weak_gain
python3 tools/registration_map.py --route ContactDimension.Reuse.attainable RecordRecovery.clear_given_iff
python3 tools/registration_map.py --route ContactDimension.Reuse.retention ContactDimension.exchange_limit
python3 tools/registration_map.py --route ContactDimension.Reuse.retention RecordRecovery.entropy_iff
python3 tools/registration_map.py --route ContactDimension.chart_budget ContactDimension.exchange_limit
python3 tools/registration_map.py --route ContactDimension.clock_overrun ContactDimension.fractional_gain
python3 tools/registration_map.py --route ContactDimension.two_overrun ContactDimension.ledger_overrun
python3 tools/registration_map.py --route ContactDimension.batch_minimum ContactDimension.integers_grow
python3 tools/registration_map.py --route ContactDimension.supply_iff ContactField.convergent
python3 tools/registration_map.py --route ContactDimension.exchange_below ContactField.energy_limit
python3 tools/registration_map.py --route ContactDimension.optimum ContactField.convergent
python3 tools/registration_map.py --route ContactDimension.optimum ContactDimension.origin_rank
python3 tools/registration_map.py --route ContactDimension.fixed_population ContactDimension.cell_limit
python3 tools/registration_map.py --route ContactDimension.realization ContactField.convergent
python3 tools/registration_map.py --route ContactDimension.realization ContactDimension.curvature
python3 tools/registration_map.py --route ContactDimension.dimension_selected ContactDimension.row_bound
python3 tools/registration_map.py --route ContactGeometry.least_count ContactGeometry.rank_budget
python3 tools/registration_map.py --route ContactGeometry.three_probe_field ContactGeometry.slope_relation
python3 tools/registration_map.py --route ContactGeometry.three_probe_field Affine.selection
python3 tools/registration_map.py --route ContactGeometry.weight_iff ContactGeometry.weight_global
python3 tools/registration_map.py --route ContactGeometry.weight_iff ContactGeometry.weighted_derivative
python3 tools/registration_map.py --route ContactGeometry.four_double ContactGeometry.continuity_test
python3 tools/registration_map.py --route ContactGeometry.frame_solution ContactGeometry.flat_null
python3 tools/registration_map.py --route ContactGeometry.frame_solution ContactGeometry.path_frame
python3 tools/registration_map.py --route ContactGeometry.frame_solution ContactGeometry.metric_derivative
python3 tools/registration_map.py --route ContactGeometry.triad_variation ContactGeometry.metric_derivative
python3 tools/registration_map.py --route ContactGeometry.triad_variation ContactGeometry.all_probes
python3 tools/registration_map.py --route ContactGeometry.triad_variation ContactGeometry.spatial_rows
python3 tools/registration_map.py --route ContactGeometry.triad_solution ContactGeometry.continuity_test
python3 tools/registration_map.py --route ContactGeometry.triad_solution ContactGeometry.all_probes
python3 tools/registration_map.py --route ContactGeometry.four_fails ContactGeometry.trace_test
python3 tools/registration_map.py --route ContactGeometry.joint ContactGeometry.ambiguity
python3 tools/registration_map.py --route ContactGeometry.joint Affine.selection
python3 tools/registration_map.py --route ContactGeometry.joint ContactField.convergent
python3 tools/registration_map.py --route ContactGeometry.realization ContactField.convergent
python3 tools/registration_map.py --route ContactGeometry.select Affine.selection
python3 tools/registration_map.py --route ContactField.feedback_field ContactField.convergent
python3 tools/registration_map.py --route ContactField.feedback_field ArrayData.field_test
python3 tools/registration_map.py --route ContactField.fades ContactField.coherence
python3 tools/registration_map.py --route ContactField.sign_field ContactField.sign_iff
python3 tools/registration_map.py --route ContactField.sign_field ContactField.unique_bias
python3 tools/registration_map.py --route ContactField.sign_field ArrayData.field_test
python3 tools/registration_map.py --route ContactField.correlation_field ContactField.cancelled
python3 tools/registration_map.py --route ContactField.correlation_field ContactField.information
python3 tools/registration_map.py --route ContactField.correlation_field ArrayData.field_test
python3 tools/registration_map.py --route ContactField.supply_field ContactField.white
python3 tools/registration_map.py --route ContactField.supply_field ContactField.outgoing
python3 tools/registration_map.py --route ContactField.supply_field ArrayData.field_test
python3 tools/registration_map.py --route Predict.exact_cycle Predict.tilt
python3 tools/registration_map.py --route Predict.exact_cycle Predict.prediction
python3 tools/registration_map.py --route Predict.minimal_endpoints Counter.minimum
python3 tools/registration_map.py --route Update.update_floor Update.spread
python3 tools/registration_map.py --route Update.thermal_cycle Supply.invariant
python3 tools/registration_map.py --route Update.implements Counter.online
python3 tools/registration_map.py --route Counter.minimum Counter.reachable
python3 tools/registration_map.py --route Counter.packed_recovery Supply.recovery
python3 tools/registration_map.py --route Counter.lower Counter.clearing
python3 tools/registration_map.py --route Supply.local_and_recorded Supply.improves
python3 tools/registration_map.py --route Supply.finite_floor Supply.ambiguous
python3 tools/registration_map.py --route Supply.separation Supply.rewind
python3 tools/registration_map.py --route Supply.separation PairBalance.total_variation
python3 tools/registration_map.py --route PairBalance.thermal_readout PairBalance.transport
python3 tools/registration_map.py --route PairBalance.thermal_readout ThermalDigits.entropy_limit
python3 tools/registration_map.py --route PairBalance.observed_schedule PairBalance.shift
python3 tools/registration_map.py --route PairBalance.observed_schedule Shared.Ladder.selected
python3 tools/registration_map.py --route QuadratureStreams.observed_stress Driven.field
python3 tools/registration_map.py --route QuadratureStreams.area_law PhaseOrbit.witness
python3 tools/registration_map.py --route StreamReset.area_cost QuadratureStreams.heat_law
python3 tools/registration_map.py --route StreamReset.area_cost RecordRecovery.clear_given_iff
python3 tools/registration_map.py --route HorizonTest.incompatible PhaseGate.orientation
python3 tools/registration_map.py --route HorizonTest.incompatible PhaseOrbit.einstein_iff_orbit
```

Search returns up to 40 hits by declaration name or guide text. Routes use unique suffixes and run from a result to a dependency. The default SQLite file is `.lake/registration.sqlite`. To inspect both directions around one result, run the following query in SQLite.

```sql
SELECT * FROM dependencies
WHERE uses_from LIKE '%.PhaseOrbit.squeeze'
   OR depends_on LIKE '%.PhaseOrbit.squeeze';
```

- `snapshot` records the source commit and comparison commit. `item.file_status` compares the entire source file to that baseline. An identical file can still be outside the main library import tree.
- `reading` joins this guide to source locations. Building checks every table link against the exported name, module and source line. Rebuild the Lean modules before exporting after any source change.
- `edge` stores directed references, including those within a module. `dependencies` resolves both endpoints. A statement reference takes precedence over a body reference. Bodies include proofs, definitions and generated helpers attributed to their parent declarations. A path shows formal use, which can include a type or definition shared by several models.
- The [whole-library report](CONNECTIVITY.md) measures cross-module uses. This export covers selected registration modules, the six compact spine checks and seven interfaces in the main library covering the spine, emergent time, clocks, Landauer accounting, quantum measurement and horizon geometry. Paths can stop at the selection boundary. Counts from the two exports have different denominators.
