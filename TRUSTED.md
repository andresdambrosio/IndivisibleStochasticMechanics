# The trusted layer

Lean guarantees that every proof in this repository is correct. It **cannot** guarantee
that a definition, or the statement of a main theorem, means what the physics says it
means. This file lists exactly those declarations: the *trusted layer*. It is the only
part of the project that needs human review.

- Every `def` and `structure` in the library must appear here. CI enforces this with
  `scripts/check_trusted.py`.
- Main theorems are added here by humans when their *statement* carries physical meaning.
- Status: ✅ reviewed by a human (name and date) · ⏳ pending human review.

To review an entry: read the Lean statement, compare it with the cited source, write down
any interpretive choice in "Notes", and change the status to ✅ with your name and date.

## Definitions

| Declaration | What it is meant to capture | Source | Notes | Status |
|---|---|---|---|---|
| `ISM.AffineTiming.Model` | directed minima and affine clocks | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | fixed integer delays, positive rates and rational offsets | ⏳ |
| `ISM.AffineTiming.unitModel` | original unit wiring instance | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | strongly connected and unit rates | ⏳ |
| `ISM.AffineTiming.clock` | local time reading | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | offset in underlying units | ⏳ |
| `ISM.AffineTiming.shift` | directed minimum plus offset difference | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | underlying time units | ⏳ |
| `ISM.AffineTiming.response` | earliest local receiving time | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | emission given in local units | ⏳ |
| `ISM.AffineTiming.send` | response agrees with propagation | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | specified stationary model | ⏳ |
| `ISM.AffineTiming.unit_response` | recovers the unit-clock timestamp difference | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | PulseGeometry | ⏳ |
| `ISM.AffineTiming.slope` | two pulses give relative rate | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | distinct send readings and stable delay | ⏳ |
| `ISM.AffineTiming.interpolate` | affine response interpolation | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | exact readings | ⏳ |
| `ISM.AffineTiming.two_samples` | two readings per ordered pair characterize the response maps | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | at zero and one | ⏳ |
| `ISM.AffineTiming.local_order` | test possible influence from local readings | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | allow waiting | ⏳ |
| `ISM.AffineTiming.measured` | normalized observation | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | reference clock sets the unit | ⏳ |
| `ISM.AffineTiming.measured_eq` | minimum plus offset difference in reference units | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | positive rate | ⏳ |
| `ISM.AffineTiming.same_data` | exact observational equivalence | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | relative rates and normalized times | ⏳ |
| `ISM.AffineTiming.echo` | sum removes offsets | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | outward and return trips in reference units | ⏳ |
| `ISM.AffineTiming.symmetric_delay` | half the round trip recovers each delay | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | assume reciprocity | ⏳ |
| `ISM.AffineTiming.excess` | extra time through a third station | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | normalized readings | ⏳ |
| `ISM.AffineTiming.excess_eq` | factorization of extra travel time | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | reference units | ⏳ |
| `ISM.AffineTiming.essential` | indispensable directed adjacency | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | no intermediate observed site can tie | ⏳ |
| `ISM.AffineTiming.detect` | find indispensable links from measured excess | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | full access | ⏳ |
| `ISM.AffineTiming.recover` | response equivalence preserves indispensable links | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | weights may differ | ⏳ |
| `ISM.AffineTiming.Trip` | finite weighted routes | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | directed arcs on observed vertices | ⏳ |
| `ISM.AffineTiming.Realizes` | all trips bounded below and minimum attained | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | same stations | ⏳ |
| `ISM.AffineTiming.core` | indispensable arcs at minimum times | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | weights supplied by model | ⏳ |
| `ISM.AffineTiming.core_lower` | core paths respect given distances | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | triangle inequality | ⏳ |
| `ISM.AffineTiming.core_route` | core contains shortest paths | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | induction on integer delay | ⏳ |
| `ISM.AffineTiming.core_realizes` | core reproduces all distances | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | positive off-diagonal minima | ⏳ |
| `ISM.AffineTiming.forced` | every realization contains the core | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | same sites and minimum matrix | ⏳ |
| `ISM.AffineTiming.offset_from_delay` | known travel time fixes an offset difference | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | reference units | ⏳ |
| `ISM.AffineTiming.circulation` | difference of directed triangle totals | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | normalized observations | ⏳ |
| `ISM.AffineTiming.circulation_eq` | triangle comparison removes offsets | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | fixed delays | ⏳ |
| `ISM.AffineTiming.potential_iff` | directional imbalance is a potential difference iff rooted circulations vanish | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | algebraic criterion | ⏳ |
| `ISM.AffineTiming.pair` | two clocks and five delay splits | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | fixed six-tick round trip | ⏳ |
| `ISM.AffineTiming.pair_response` | same response for all five models | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | clock B runs twice as fast | ⏳ |
| `ISM.AffineTiming.ambiguous` | one-way delay ambiguity with full access | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | identical response functions | ⏳ |
| `ISM.AffineTiming.varying` | departure-dependent two-way delays | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | separate example with unit rates | ⏳ |
| `ISM.AffineTiming.varying_positive` | at least one unit of travel | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | distinct sites and departures from zero to four | ⏳ |
| `ISM.AffineTiming.mimic` | variable delays can mask rate ratio | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | physical interpretation restricted to stated window | ⏳ |
| `ISM.AffineTiming.relay_gap` | extra time for a forced relay measured at receiver | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | immediate forwarding | ⏳ |
| `ISM.AffineTiming.relay_test` | direct relay test of indispensable links | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | no synchronization needed | ⏳ |
| `ISM.AffineTiming.realization_iff` | all weighted realizations characterized by core and lower bounds | ch. 20, III.6.4.D, Freris et al. (2011), Goldman (1966) | no hidden sites | ⏳ |
| `ISM.PulseGeometry.Wiring` | two predecessor permutations | ch. 20, project model III.6.4.C | one link per port and site, with a common tick | ⏳ |
| `ISM.PulseGeometry.edge` | directed one-step adjacency | ch. 20, project model III.6.4.C | port names and multiplicity suppressed | ⏳ |
| `ISM.PulseGeometry.Route` | directed walk with prescribed length | ch. 20, project model III.6.4.C | no implicit waiting | ⏳ |
| `ISM.PulseGeometry.append` | concatenation of walks | ch. 20, project model III.6.4.C | lengths add | ⏳ |
| `ISM.PulseGeometry.splitStep` | recorded propagation of path counts | ch. 20, project model III.6.4.C | add positive contributions | ⏳ |
| `ISM.PulseGeometry.mixStep` | two-port coherent propagation | ch. 20, project model III.6.4.C | same signed mixer as IntegerWalk | ⏳ |
| `ISM.PulseGeometry.mass` | weight observed at one site | ch. 20, project model III.6.4.C | sum of squares | ⏳ |
| `ISM.PulseGeometry.mix_total` | coherent step doubles total mass | ch. 20, project model III.6.4.C | permutation routing | ⏳ |
| `ISM.PulseGeometry.ring_step` | ring wiring gives the original walk | ch. 20, project model III.6.4.C | translations modulo N | ⏳ |
| `ISM.PulseGeometry.recorded_step` | separating alternatives removes cross terms | ch. 20, project model III.6.4.C | fresh orthogonal record each step | ⏳ |
| `ISM.PulseGeometry.count` | recorded path counts | ch. 20, project model III.6.4.C | unit point source | ⏳ |
| `ISM.PulseGeometry.wave` | coherent amplitudes | ch. 20, project model III.6.4.C | one occupied port | ⏳ |
| `ISM.PulseGeometry.count_total` | exact number of paths | ch. 20, project model III.6.4.C | two alternatives per tick | ⏳ |
| `ISM.PulseGeometry.wave_total` | exact weight after t steps | ch. 20, project model III.6.4.C | point source | ⏳ |
| `ISM.PulseGeometry.detector` | recorded probability | ch. 20, project model III.6.4.C | fixed time on a fresh trial | ⏳ |
| `ISM.PulseGeometry.law` | normalized recorded distribution | ch. 20, project model III.6.4.C | finite sites | ⏳ |
| `ISM.PulseGeometry.intensity` | coherent probability | ch. 20, project model III.6.4.C | no intermediate records | ⏳ |
| `ISM.PulseGeometry.coherent_law` | normalized coherent distribution | ch. 20, project model III.6.4.C | finite sites | ⏳ |
| `ISM.PulseGeometry.support` | positive count exactly for directed walks | ch. 20, project model III.6.4.C | exact length | ⏳ |
| `ISM.PulseGeometry.cone` | coherent amplitudes vanish outside reachable set | ch. 20, project model III.6.4.C | no converse assumed | ⏳ |
| `ISM.PulseGeometry.Connected` | strong connectivity | ch. 20, project model III.6.4.C | a return path is required | ⏳ |
| `ISM.PulseGeometry.delay` | minimum hop count | ch. 20, project model III.6.4.C | directed, unit delays | ⏳ |
| `ISM.PulseGeometry.first` | first positive response equals distance | ch. 20, project model III.6.4.C | recorded probe with exact probabilities | ⏳ |
| `ISM.PulseGeometry.first_bound` | first response weight at least two to the negative distance | ch. 20, project model III.6.4.C | finite sampling caveat | ⏳ |
| `ISM.PulseGeometry.zero` | zero delay exactly at the same site | ch. 20, project model III.6.4.C | include tick zero | ⏳ |
| `ISM.PulseGeometry.triangle` | directed triangle inequality | ch. 20, project model III.6.4.C | concatenate shortest walks | ⏳ |
| `ISM.PulseGeometry.neighbor` | distance one identifies adjacency | ch. 20, project model III.6.4.C | distinct vertices | ⏳ |
| `ISM.PulseGeometry.causal` | event order derived from hop delay | ch. 20, project model III.6.4.C | storage and waiting allowed | ⏳ |
| `ISM.PulseGeometry.causal_refl` | reflexivity of possible influence | ch. 20, project model III.6.4.C | integer ticks | ⏳ |
| `ISM.PulseGeometry.causal_trans` | transitivity of possible influence | ch. 20, project model III.6.4.C | integer ticks | ⏳ |
| `ISM.PulseGeometry.causal_antisymm` | antisymmetry of possible influence | ch. 20, project model III.6.4.C | integer ticks | ⏳ |
| `ISM.PulseGeometry.stamp` | difference of local first-arrival and emission readings | ch. 20, project model III.6.4.C | equal rates and fixed integer offsets | ⏳ |
| `ISM.PulseGeometry.echo` | sum of opposite readings cancels offsets | ch. 20, project model III.6.4.C | directed times can differ | ⏳ |
| `ISM.PulseGeometry.Feasible` | candidate clock calibration | ch. 20, project model III.6.4.C | distinct sites require at least one tick | ⏳ |
| `ISM.PulseGeometry.calibrate` | offset difference attains the greatest feasible value | ch. 20, project model III.6.4.C | full directed table | ⏳ |
| `ISM.PulseGeometry.unique_offset` | candidate offsets agree up to a constant | ch. 20, project model III.6.4.C | strong connectivity and unit links | ⏳ |
| `ISM.PulseGeometry.recover` | equal timestamps imply equal distances | ch. 20, project model III.6.4.C | full access to labeled sites | ⏳ |
| `ISM.PulseGeometry.recover_edge` | recover all off-diagonal adjacency | ch. 20, project model III.6.4.C | no claim about self-loops or port order | ⏳ |
| `ISM.PulseGeometry.local_order` | compare local times directly to measured stamp | ch. 20, project model III.6.4.C | no prior synchronization | ⏳ |
| `ISM.PulseGeometry.pairs` | first wiring permutation | ch. 20, project model III.6.4.C | three exchanged pairs | ⏳ |
| `ISM.PulseGeometry.netA` | six-site wiring A | ch. 20, project model III.6.4.C | both neighbors of site one reciprocate | ⏳ |
| `ISM.PulseGeometry.netB` | six-site wiring B | ch. 20, project model III.6.4.C | two destinations exchanged | ⏳ |
| `ISM.PulseGeometry.different` | no adjacency-preserving relabeling | ch. 20, project model III.6.4.C | reciprocity witness | ⏳ |
| `ISM.PulseGeometry.connectedA` | strong connectivity of A | ch. 20, project model III.6.4.C | paths of length at most three | ⏳ |
| `ISM.PulseGeometry.connectedB` | strong connectivity of B | ch. 20, project model III.6.4.C | paths of length at most three | ⏳ |
| `ISM.PulseGeometry.invariant` | equal recorded counts in both networks | ch. 20, project model III.6.4.C | site zero source | ⏳ |
| `ISM.PulseGeometry.blind` | one source hides nonisomorphic networks at every time | ch. 20, project model III.6.4.C | recorded site probabilities | ⏳ |
| `ISM.PulseGeometry.move_source` | one-step separation from site four | ch. 20, project model III.6.4.C | recorded probability at site one | ⏳ |
| `ISM.PulseGeometry.coherent` | first coherent difference occurs at tick four | ch. 20, project model III.6.4.C | site zero source | ⏳ |
| `ISM.PulseGeometry.return_probabilities` | return probabilities 1/16 and 5/16 | ch. 20, project model III.6.4.C | no path records | ⏳ |
| `ISM.PulseGeometry.hidden` | same two terminal stamps with different directed distances | ch. 20, project model III.6.4.C | other stations inaccessible | ⏳ |
| `ISM.PulseGeometry.netC` | third six-site wiring | ch. 20, project model III.6.4.C | interfering shortest paths | ⏳ |
| `ISM.PulseGeometry.cancellation` | earliest positive response delayed by interference | ch. 20, project model III.6.4.C | three recorded steps versus four coherent | ⏳ |
| `ISM.BellNetwork.Bits` | two bits | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | parity and phase at the center, mode and mask in a simulation | ⏳ |
| `ISM.BellNetwork.Data` | three records | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | one outer bit on each side and two central bits | ⏳ |
| `ISM.BellNetwork.Table` | full network probabilities | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | two outer settings and 16 possible outputs | ⏳ |
| `ISM.BellNetwork.s` | binary sign | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | zero maps to one | ⏳ |
| `ISM.BellNetwork.seed` | five integer source blocks | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | two pulses plus three walk sites, weighted by squared entries | ⏳ |
| `ISM.BellNetwork.row` | outer mixing and row selection | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | fixed setting and proposed outcome | ⏳ |
| `ISM.BellNetwork.joint` | signed product of the two rows | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | composition assumption | ⏳ |
| `ISM.BellNetwork.center` | central Bell measurement | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | parity and unnormalized sum or difference | ⏳ |
| `ISM.BellNetwork.counts` | unnormalized network weight | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | sum squares over every source label pair | ⏳ |
| `ISM.BellNetwork.moments` | three integers per source query | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | total, imbalance and cross term | ⏳ |
| `ISM.BellNetwork.values` | walk moments | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | fixed source mixture | ⏳ |
| `ISM.BellNetwork.contract` | central square via three products | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | arbitrary integer rows | ⏳ |
| `ISM.BellNetwork.pairwise` | pair summaries predict joint weights | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | fixed outer settings and prospective outcomes | ⏳ |
| `ISM.BellNetwork.read` | network table | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | gain of two per mixer and two source masses of twenty | ⏳ |
| `ISM.BellNetwork.family` | balanced network tables | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | parameter is half the visibility, physical from zero to one half | ⏳ |
| `ISM.BellNetwork.table` | walk law has parameter 9/25 | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | all 64 entries | ⏳ |
| `ISM.BellNetwork.endpoints` | uniform outer pair | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | sum over the four central outcomes | ⏳ |
| `ISM.BellNetwork.left_center` | uniform left and center records | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | ignore the right | ⏳ |
| `ISM.BellNetwork.right_center` | uniform right and center records | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | ignore the left | ⏳ |
| `ISM.BellNetwork.law` | nonnegative normalized readout | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | all trials retained | ⏳ |
| `ISM.BellNetwork.bit` | central sign for either output bit | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | both read on every trial | ⏳ |
| `ISM.BellNetwork.phase` | setting sign for the two test terms | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | direct and alternating averages | ⏳ |
| `ISM.BellNetwork.test` | I and J in Eq. 21–23 | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | four-output case with independent settings | ⏳ |
| `ISM.BellNetwork.scores` | both tests equal the family parameter | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | balanced family | ⏳ |
| `ISM.BellNetwork.coeff` | mean or difference of outer signs | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | binary local responses | ⏳ |
| `ISM.BellNetwork.budget` | absolute coefficients sum to at most one | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | normalized outer response | ⏳ |
| `ISM.BellNetwork.network` | bilocal probability formula | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | source weights multiply and center sees neither setting | ⏳ |
| `ISM.BellNetwork.cost` | outer coefficient magnitude averaged over one source | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | bound on each contribution | ⏳ |
| `ISM.BellNetwork.test_le` | each term bounded by product of outer costs | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | independent sources | ⏳ |
| `ISM.BellNetwork.bilocal_bound` | sum of square roots bounded by one | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | finite sources and stochastic responses | ⏳ |
| `ISM.BellNetwork.violation` | network score 6/5 | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | walk mixture with all four central outputs | ⏳ |
| `ISM.BellNetwork.outer` | deterministic local response | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | mask XOR setting times mode | ⏳ |
| `ISM.BellNetwork.prior` | joint law of mode and mask pairs | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | q is mode agreement probability | ⏳ |
| `ISM.BellNetwork.relay` | conditional law for two central bits | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | bias only the selected bit when modes match | ⏳ |
| `ISM.BellNetwork.linked` | common-cause simulation | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | two labels with possibly correlated modes | ⏳ |
| `ISM.BellNetwork.linked_eq` | all entries have parameter qw/2 | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | physical parameters in unit interval | ⏳ |
| `ISM.BellNetwork.common` | shared mode simulation of the walk | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | q equals one, w equals 18/25 | ⏳ |
| `ISM.BellNetwork.independent` | mode agreement 1/2 yields product source labels | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | two uniform bit pairs | ⏳ |
| `ISM.BellNetwork.Bilocal` | existence of a finite bilocal model | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | setting independent and private local randomness | ⏳ |
| `ISM.BellNetwork.bilocal_iff` | sharp bound 1/4 on the nonnegative family parameter | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | constructive converse | ⏳ |
| `ISM.BellNetwork.not_bilocal` | walk law has no finite bilocal model | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | two independent classical instructions | ⏳ |
| `ISM.BellNetwork.randomize` | replace central record by independent fair bits | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | keep the actual outer records | ⏳ |
| `ISM.BellNetwork.noise_threshold` | bilocal exactly from replacement rate 11/36 | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | walk mixture, central replacement only | ⏳ |
| `ISM.BellNetwork.flip` | reverse the sign of one input row | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | phase operation before central mixing | ⏳ |
| `ISM.BellNetwork.same_weights` | phase change preserves input squares | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | each entry separately | ⏳ |
| `ISM.BellNetwork.swap` | phase change exchanges central sum and difference | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | parity intact | ⏳ |
| `ISM.BellNetwork.memory` | four-zero event changes at identical input weights | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | direct outer settings | ⏳ |
| `ISM.BellNetwork.central_mass` | Bell mixer doubles the weight | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | all central outcomes | ⏳ |
| `ISM.BellNetwork.weight` | source probability per label | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | source mass twenty | ⏳ |
| `ISM.BellNetwork.weight_law` | normalized source weights | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | walk mixture | ⏳ |
| `ISM.BellNetwork.independent_labels` | label weights factor at every setting | ch. 19, III.6.4.B, Branciard et al. (2012) and project walk | sum over outputs of signed product preparation | ⏳ |
| `ISM.BellFlight.Packet` | signed joint state per source label | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | two positions, one bit and two ports per side | ⏳ |
| `ISM.BellFlight.launch` | emit a source block at the origin | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | record starts at zero | ⏳ |
| `ISM.BellFlight.tick` | opposite shifts by one site | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | the two ports on each track move together | ⏳ |
| `ISM.BellFlight.location` | position after k steps | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | periodic tracks, common origin | ⏳ |
| `ISM.BellFlight.mark` | controlled flip on Bob's bit | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | uses the incoming port, reversible | ⏳ |
| `ISM.BellFlight.ports` | joint output counts | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | sum squares across all positions and bit values | ⏳ |
| `ISM.BellFlight.order_independent` | commuting readout operations | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | no spacetime covariance claim | ⏳ |
| `ISM.BellFlight.ports_flight` | counts invariant under transport | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | all positions included | ⏳ |
| `ISM.BellFlight.separation` | shorter arc between detector coordinates | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | aligned tracks with common circumference | ⏳ |
| `ISM.BellFlight.distance` | separation equals twice the flight time | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | up to antipodal separation | ⏳ |
| `ISM.BellFlight.route` | optional record before transport | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | independent of settings | ⏳ |
| `ISM.BellFlight.reverse_record` | second controlled flip restores unmarked state | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | no other copies | ⏳ |
| `ISM.BellFlight.observe` | probability of a port pair | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | sum over all source labels with the walk normalization | ⏳ |
| `ISM.BellFlight.preserve` | unmarked flight preserves the full table | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | any walk and travel time | ⏳ |
| `ISM.BellFlight.recover` | reversing a record recovers the table | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | before readout | ⏳ |
| `ISM.BellFlight.recorded_table` | direct table unchanged, mixed Bob yields uniform pairs | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | distinguishable record ignored | ⏳ |
| `ISM.BellFlight.uniform` | both marginals are fair | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | either record choice | ⏳ |
| `ISM.BellFlight.law` | normalized nonnegative readout | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | each setting pair | ⏳ |
| `ISM.BellFlight.memory` | joint test distinguishes histories at identical direct statistics | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | three-site three-step source | ⏳ |
| `ISM.BellFlight.same_score` | unmarked CHSH is 5/2 | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | three-site three-step source | ⏳ |
| `ISM.BellFlight.lower_score` | marked CHSH is 5/4 | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | three-site three-step source | ⏳ |
| `ISM.BellFlight.far_apart` | arbitrary separation with CHSH 5/2 | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | choose the ring size for the requested distance | ⏳ |
| `ISM.BellFlight.no_local` | unmarked correlators exclude finite local responses | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | settings independent of hidden data | ⏳ |
| `ISM.BellFlight.local_record` | one shared bit reproduces the marked table | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | any walk preparation | ⏳ |
| `ISM.BellFlight.record_bound` | full recording implies the Bell bound | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | arbitrary walk | ⏳ |
| `ISM.BellFlight.randomRecord` | mixture of marked and unmarked trials | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | independent classical switch for the three-site example | ⏳ |
| `ISM.BellFlight.random_law` | mixture gives a probability distribution | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | record rate in the unit interval | ⏳ |
| `ISM.BellFlight.random_uniform` | mixture preserves both marginals | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | physical for rates in the unit interval | ⏳ |
| `ISM.BellFlight.random_score` | CHSH equals 5/2 minus 5r/4 | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | fixed measurements | ⏳ |
| `ISM.BellFlight.threshold` | absolute CHSH exceeds two exactly below 2/5 | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | record rate in the unit interval | ⏳ |
| `ISM.BellFlight.shared` | distribution of four hidden values | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | parity and independent fair bit | ⏳ |
| `ISM.BellFlight.answerA` | Alice's deterministic response | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | depends on her setting and hidden pair | ⏳ |
| `ISM.BellFlight.bias` | mean agreement sign with the fair bit | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | physical from 2/5 to one | ⏳ |
| `ISM.BellFlight.answerB` | Bob's randomized response | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | depends on his setting and hidden pair | ⏳ |
| `ISM.BellFlight.local_formula` | four-value reconstruction of all sixteen probabilities | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | response positivity requires r at least 2/5 | ⏳ |
| `ISM.BellFlight.local_iff` | finite Bell factorization exactly from 2/5 upward | ch. 19, project protocol (III.6.4.A), Zurek (2003), CHSH | independent settings, fixed source and readouts | ⏳ |
| `ISM.TimedProbe.mass` | geometric waiting mass | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | index n counts failures | ⏳ |
| `ISM.TimedProbe.walk_mass` | first tick from successive silence probabilities | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | either reset policy, efficiency 2p | ⏳ |
| `ISM.TimedProbe.response` | complex phase response | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | positive sign | ⏳ |
| `ISM.TimedProbe.phase_sum` | geometric phase average | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | unit phase, 0 < p ≤ 1 | ⏳ |
| `ISM.TimedProbe.affine` | average an affine readout | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | real and imaginary parts | ⏳ |
| `ISM.TimedProbe.law` | four return probabilities | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | independent interval phases | ⏳ |
| `ISM.TimedProbe.kicks` | unequal rotations | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | conditional source branches | ⏳ |
| `ISM.TimedProbe.disturbed` | action after discarded Z | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | reset overwrites the measurement | ⏳ |
| `ISM.TimedProbe.from_kicks` | derive law by mixing branches | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | independent disturbance before control | ⏳ |
| `ISM.TimedProbe.fixed` | recover FourControls | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | equal angles and no disturbance | ⏳ |
| `ISM.TimedProbe.scheduled` | sum both waits | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | iterated independent geometric sums | ⏳ |
| `ISM.TimedProbe.echo_loss` | split return deficit | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | persistent source | ⏳ |
| `ISM.TimedProbe.memory` | echo minus free | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | equal responses | ⏳ |
| `ISM.TimedProbe.replay` | echo for repeated duration | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | persistent sign, pathwise | ⏳ |
| `ISM.TimedProbe.contrast` | squared response modulus | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | unit phase | ⏳ |
| `ISM.TimedProbe.strict_loss` | imperfect echo without disturbance | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | nonresonant phase, 0 < p < 1 | ⏳ |
| `ISM.TimedProbe.identify` | when free readouts coincide | project, ch. 13, III.6.4.G after Hahn and Bourgain et al. | known disturbance and response | ⏳ |
| `ISM.ClockSequence.point` | response pair of a ray | project, ch. 20, III.6.4.K, finite event TV | channel zero and right neighbor | ⏳ |
| `ISM.ClockSequence.turn` | update after a public site outcome | project, ch. 20, III.6.4.K, finite event TV | stay or switch | ⏳ |
| `ISM.ClockSequence.turn_update` | recover the walk update | project, ch. 20, III.6.4.K, finite event TV | four reachable rays | ⏳ |
| `ISM.ClockSequence.valid` | physical pairs lie in the square | project, ch. 20, III.6.4.K, finite event TV | basis and diagonal preparations | ⏳ |
| `ISM.ClockSequence.turn_valid` | square invariant | project, ch. 20, III.6.4.K, finite event TV | includes decoder points | ⏳ |
| `ISM.ClockSequence.Tree` | binary protocol with selected leaves | project, ch. 20, III.6.4.K, finite event TV | adaptive finite choices | ⏳ |
| `ISM.ClockSequence.accept` | event probability | project, ch. 20, III.6.4.K, finite event TV | public record, terminal neighbor tests | ⏳ |
| `ISM.ClockSequence.range` | event probabilities in the unit interval | project, ch. 20, III.6.4.K, finite event TV | valid initial point | ⏳ |
| `ISM.ClockSequence.Close` | coordinatewise tolerance | project, ch. 20, III.6.4.K, finite event TV | absolute probability error | ⏳ |
| `ISM.ClockSequence.isometry` | site-only update preserves error | project, ch. 20, III.6.4.K, finite event TV | same observation in both models | ⏳ |
| `ISM.ClockSequence.contraction` | bound for every record event | project, ch. 20, III.6.4.K, finite event TV | single initial compression | ⏳ |
| `ISM.ClockSequence.event_iff` | sharp event bound | project, ch. 20, III.6.4.K, finite event TV | immediate queries included | ⏳ |
| `ISM.ClockSequence.mean` | encoder average | project, ch. 20, III.6.4.K, finite event TV | shared label across queries | ⏳ |
| `ISM.ClockSequence.mixed` | averaging commutes with finite trees | project, ch. 20, III.6.4.K, finite event TV | randomized initial label | ⏳ |
| `ISM.ClockSequence.Sequential` | one encoder for all trees | project, ch. 20, III.6.4.K, finite event TV | history available for free | ⏳ |
| `ISM.ClockSequence.sequential_iff` | equivalent to immediate accuracy | project, ch. 20, III.6.4.K, finite event TV | private randomness and public outcomes | ⏳ |
| `ISM.ClockSequence.post` | state after one observed block | project, ch. 20, III.6.4.K, finite event TV | channel resolution prepares basis ray | ⏳ |
| `ISM.ClockSequence.follow` | iterate a public history | project, ch. 20, III.6.4.K, finite event TV | condition only on supported words | ⏳ |
| `ISM.ClockSequence.pin` | prefix event and continuation | project, ch. 20, III.6.4.K, finite event TV | relative site coordinates | ⏳ |
| `ISM.ClockSequence.joint` | factor prefix and future probabilities | project, ch. 20, III.6.4.K, finite event TV | zero branches included | ⏳ |
| `ISM.ClockSequence.absolute` | convert relative to absolute sites | project, ch. 20, III.6.4.K, finite event TV | known start | ⏳ |
| `ISM.ClockSequence.bridge` | recover the discrete simulator | project, ch. 20, III.6.4.K, finite event TV | relative paths and arbitrary tests | ⏳ |
| `ISM.ClockSequence.from_packet` | projected walk connection | project, ch. 20, III.6.4.K, finite event TV | terminal channel query | ⏳ |
| `ISM.ClockSequence.conditional` | normalize a continuation | project, ch. 20, III.6.4.K, finite event TV | positive prefix probability | ⏳ |
| `ISM.ClockSequence.remaining` | error preserved or erased | project, ch. 20, III.6.4.K, finite event TV | conditional interpretation needs common support | ⏳ |
| `ISM.ClockSequence.cycle_error` | channel after two blocks | project, ch. 20, III.6.4.K, finite event TV | depends only on initial channel and two site bits | ⏳ |
| `ISM.ClockSequence.flags` | fresh independent discrepancy flags | project, ch. 20, III.6.4.K, finite event TV | arbitrary record payoff | ⏳ |
| `ISM.ClockSequence.flag_range` | bounded expected payoff | project, ch. 20, III.6.4.K, finite event TV | probability parameter in unit interval | ⏳ |
| `ISM.ClockSequence.repeated_bound` | error of every flag event | project, ch. 20, III.6.4.K, finite event TV | independent reinjection per cycle | ⏳ |
| `ISM.ClockSequence.repeated_sharp` | at least one discrepancy attains bound | project, ch. 20, III.6.4.K, finite event TV | ideal flags all false | ⏳ |
| `ISM.ClockError.Point` | pair of response probabilities | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | channel and right neighbor | ⏳ |
| `ISM.ClockError.square` | allowed decoder responses | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | binary queries | ⏳ |
| `ISM.ClockError.d` | three-label threshold | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | smaller quadratic root | ⏳ |
| `ISM.ClockError.score` | centered projection | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | auxiliary | ⏳ |
| `ISM.ClockError.target` | support of four targets minus tolerance | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | coordinatewise loss | ⏳ |
| `ISM.ClockError.beats` | strict support witness | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | three-label threshold | ⏳ |
| `ISM.ClockError.covers` | witness in every direction | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | nonzero normals | ⏳ |
| `ISM.ClockError.flip` | vertical reflection | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | unit square | ⏳ |
| `ISM.ClockError.swap` | exchange coordinates | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | unit square | ⏳ |
| `ISM.ClockError.boundary` | edge of unit square | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | includes corners | ⏳ |
| `ISM.ClockError.Achieves` | finite private-coin predictor | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | known site, immediate tests | ⏳ |
| `ISM.ClockError.three_lower` | error at least d | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | arbitrary randomized triangle | ⏳ |
| `ISM.ClockError.two_lower` | quarter lower bound | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | segment normal | ⏳ |
| `ISM.ClockError.one_lower` | half lower bound | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | single response | ⏳ |
| `ISM.ClockError.diagonal` | two-label weights | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | opposite corners | ⏳ |
| `ISM.ClockError.trianglePoints` | optimal triangle | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | three response pairs | ⏳ |
| `ISM.ClockError.triangleMix` | optimal encoding | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | row depends on ray alone | ⏳ |
| `ISM.ClockError.one` | one-label optimum | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | worst error 1/2 | ⏳ |
| `ISM.ClockError.two` | two-label optimum | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | worst error 1/4 | ⏳ |
| `ISM.ClockError.three` | three-label optimum | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | worst error (5 − √17)/8 | ⏳ |
| `ISM.ClockError.four` | four-label optimum | project, ch. 20, III.6.4.J, compare Fawzi and Parrilo | zero error | ⏳ |
| `ISM.ClockAlphabet.Ray` | four internal directions | project, ch. 20, III.6.4.I, compare Fiorini et al. | integer representatives up to nonzero scale | ⏳ |
| `ISM.ClockAlphabet.Label` | even site and ray | project, ch. 20, III.6.4.I, compare Fiorini et al. | site charged to memory | ⏳ |
| `ISM.ClockAlphabet.channel` | channel-zero probability | project, ch. 20, III.6.4.I, compare Fiorini et al. | at the boundary | ⏳ |
| `ISM.ClockAlphabet.right` | right-neighbor probability | project, ch. 20, III.6.4.I, compare Fiorini et al. | one more step | ⏳ |
| `ISM.ClockAlphabet.Model` | randomized encoding and responses | project, ch. 20, III.6.4.I, compare Fiorini et al. | common alphabet, no free shared randomness | ⏳ |
| `ISM.ClockAlphabet.Side` | half-open square edge | project, ch. 20, III.6.4.I, compare Fiorini et al. | choice excludes one corner | ⏳ |
| `ISM.ClockAlphabet.unique_side` | edge witnesses are disjoint | project, ch. 20, III.6.4.I, compare Fiorini et al. | per site | ⏳ |
| `ISM.ClockAlphabet.witness` | at least one label on each edge | project, ch. 20, III.6.4.I, compare Fiorini et al. | finite randomized model | ⏳ |
| `ISM.ClockAlphabet.lower` | at least eight labels | project, ch. 20, III.6.4.I, compare Fiorini et al. | terminal queries alone | ⏳ |
| `ISM.ClockAlphabet.direct` | explicit eight-label readouts | project, ch. 20, III.6.4.I, compare Fiorini et al. | deterministic encoding | ⏳ |
| `ISM.ClockAlphabet.minimum` | least alphabet size | project, ch. 20, III.6.4.I, compare Fiorini et al. | terminal menu, exact probabilities | ⏳ |
| `ISM.ClockAlphabet.pair` | representative with integer scale | project, ch. 20, III.6.4.I, compare Fiorini et al. | nonzero on positive paths | ⏳ |
| `ISM.ClockAlphabet.pos` | two even sites | project, ch. 20, III.6.4.I, compare Fiorini et al. | false is 0, true is 2 | ⏳ |
| `ISM.ClockAlphabet.state` | localized packet | project, ch. 20, III.6.4.I, compare Fiorini et al. | one occupied site | ⏳ |
| `ISM.ClockAlphabet.ready` | packet invariant | project, ch. 20, III.6.4.I, compare Fiorini et al. | nonzero scale | ⏳ |
| `ISM.ClockAlphabet.ratio` | relative channel-zero weight | project, ch. 20, III.6.4.I, compare Fiorini et al. | one pair | ⏳ |
| `ISM.ClockAlphabet.first_test` | terminal channel test | project, ch. 20, III.6.4.I, compare Fiorini et al. | independent of scale | ⏳ |
| `ISM.ClockAlphabet.site_test` | terminal site-two test | project, ch. 20, III.6.4.I, compare Fiorini et al. | even boundary | ⏳ |
| `ISM.ClockAlphabet.next_test` | terminal odd-site tests | project, ch. 20, III.6.4.I, compare Fiorini et al. | one more step | ⏳ |
| `ISM.ClockAlphabet.update` | cyclic ray change | project, ch. 20, III.6.4.I, compare Fiorini et al. | advance on same site, retreat on switch | ⏳ |
| `ISM.ClockAlphabet.transition` | projected packet update | project, ch. 20, III.6.4.I, compare Fiorini et al. | nonzero scale preserved | ⏳ |
| `ISM.ClockAlphabet.fair_site` | site branch probability | project, ch. 20, III.6.4.I, compare Fiorini et al. | each even site has weight one half | ⏳ |
| `ISM.ClockAlphabet.Event` | site with optional channel | project, ch. 20, III.6.4.I, compare Fiorini et al. | measurement setting fixed per branch | ⏳ |
| `ISM.ClockAlphabet.keep` | conditional channel probability | project, ch. 20, III.6.4.I, compare Fiorini et al. | one for no channel test | ⏳ |
| `ISM.ClockAlphabet.collapse` | ray after optional resolution | project, ch. 20, III.6.4.I, compare Fiorini et al. | resolved channel sets basis ray | ⏳ |
| `ISM.ClockAlphabet.filterPair` | retain the measured components | project, ch. 20, III.6.4.I, compare Fiorini et al. | integer projections | ⏳ |
| `ISM.ClockAlphabet.refine_channel` | positive channel projection stays on a ray | project, ch. 20, III.6.4.I, compare Fiorini et al. | sign and scale can change | ⏳ |
| `ISM.ClockAlphabet.physical` | two-step packet branch | project, ch. 20, III.6.4.I, compare Fiorini et al. | projection then optional channel | ⏳ |
| `ISM.ClockAlphabet.simulate` | two-step classical branch | project, ch. 20, III.6.4.I, compare Fiorini et al. | only the label is retained | ⏳ |
| `ISM.ClockAlphabet.normalized` | normalization by setting | project, ch. 20, III.6.4.I, compare Fiorini et al. | half per destination | ⏳ |
| `ISM.ClockAlphabet.reachable` | all labels accessible | project, ch. 20, III.6.4.I, compare Fiorini et al. | condition on one-block outcomes | ⏳ |
| `ISM.ClockAlphabet.run` | path and terminal test weight | project, ch. 20, III.6.4.I, compare Fiorini et al. | finite history | ⏳ |
| `ISM.ClockAlphabet.exact_paths` | lift terminal agreement to paths | project, ch. 20, III.6.4.I, compare Fiorini et al. | including zero weights | ⏳ |
| `ISM.ClockAlphabet.Query` | terminal menu | project, ch. 20, III.6.4.I, compare Fiorini et al. | position, channel, or one further step | ⏳ |
| `ISM.ClockAlphabet.readPacket` | physical terminal tests | project, ch. 20, III.6.4.I, compare Fiorini et al. | localized even packets | ⏳ |
| `ISM.ClockAlphabet.readLabel` | terminal responses | project, ch. 20, III.6.4.I, compare Fiorini et al. | stored site and ray | ⏳ |
| `ISM.ClockAlphabet.path_law` | full simulation for every finite path | project, ch. 20, III.6.4.I, compare Fiorini et al. | same outcomes and terminal probability | ⏳ |
| `ISM.ClockAlphabet.public_site` | four internal labels necessary with site supplied | project, ch. 20, III.6.4.I, compare Fiorini et al. | one free binary site coordinate | ⏳ |
| `ISM.ClockMemory.words` | finite word weights | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | sum over hidden branches | ⏳ |
| `ISM.ClockMemory.product_iff` | product law iff constant symbol weights | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | all starts in a closed family | ⏳ |
| `ISM.ClockMemory.recordLaw` | ordered two-step register bits | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | independent erasure after projection | ⏳ |
| `ISM.ClockMemory.independent` | joint Bernoulli law | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | any ready packet and either reset policy | ⏳ |
| `ISM.ClockMemory.start` | two antipodal preparations | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | same initial channel | ⏳ |
| `ISM.ClockMemory.freeLaw` | free position probabilities | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | four rows and two columns | ⏳ |
| `ISM.ClockMemory.cut` | identical step-two columns | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | position ignores channel | ⏳ |
| `ISM.ClockMemory.Factors` | stochastic factor through step two | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | discrete rectangular Barandes test | ⏳ |
| `ISM.ClockMemory.equal` | factorization forces equal columns | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | these two starts | ⏳ |
| `ISM.ClockMemory.constant` | construct a stochastic postprocessing | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | repeat the common distribution | ⏳ |
| `ISM.ClockMemory.midpoint` | optimal common binary prediction | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | absolute loss | ⏳ |
| `ISM.ClockMemory.free_failure` | free step four cannot factor | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | antipodal transfer | ⏳ |
| `ISM.ClockMemory.coarse` | post-measurement position law | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | position only, no reset, n further steps | ⏳ |
| `ISM.ClockMemory.reveal` | step three distinguishes both starts | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | test site one | ⏳ |
| `ISM.ClockMemory.channel_weights` | four equal channel weights | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | before the refined projection | ⏳ |
| `ISM.ClockMemory.resolved` | channel-resolved mixture | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | outcomes discarded, canonical basis packets | ⏳ |
| `ISM.ClockMemory.resolved_law` | normalization of the mixture | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | all later free times | ⏳ |
| `ISM.ClockMemory.observed` | random detector refinement | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | r is probability to retain channels coherently | ⏳ |
| `ISM.ClockMemory.gap` | step-three probability gap | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | site one, difference equals r | ⏳ |
| `ISM.ClockMemory.minimax` | best common binary prediction error | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | absolute loss, r/2 | ⏳ |
| `ISM.ClockMemory.division` | division iff full refinement | project, ch. 20, III.6.4.H after Barandes, Yalçınkaya–Gedik and Taranto et al. | two starts, position, all subsequent free times | ⏳ |
| `ISM.ClockPair.block` | single-block generating function | project clock comparison, ch. 20, III.6.4.F | b is half the recording efficiency | ⏳ |
| `ISM.ClockPair.waitPGF` | geometric wait in blocks | project clock comparison, ch. 20, III.6.4.F | includes the successful block | ⏳ |
| `ISM.ClockPair.reading` | B increment at A tick k | project clock comparison, ch. 20, III.6.4.F | independent stationary renewal intervals | ⏳ |
| `ISM.ClockPair.stopped` | sum B laws over the first A arrival | project clock comparison, ch. 20, III.6.4.F | independence supplies the product of masses | ⏳ |
| `ISM.ClockPair.normalized` | transform at one | project clock comparison, ch. 20, III.6.4.F | positive A rate | ⏳ |
| `ISM.ClockPair.slope` | first derivative formula | project clock comparison, ch. 20, III.6.4.F | single A interval | ⏳ |
| `ISM.ClockPair.derivative` | differentiate the one-interval law | project clock comparison, ch. 20, III.6.4.F | away from its pole | ⏳ |
| `ISM.ClockPair.mean` | derivative at one for k ticks | project clock comparison, ch. 20, III.6.4.F | expected increment k b/p | ⏳ |
| `ISM.ClockPair.second` | derivative of the slope at one | project clock comparison, ch. 20, III.6.4.F | second factorial moment | ⏳ |
| `ISM.ClockPair.noise` | per-tick variance | project clock comparison, ch. 20, III.6.4.F | includes random duration | ⏳ |
| `ISM.ClockPair.variance` | factorial to ordinary moment identity | project clock comparison, ch. 20, III.6.4.F | one interval | ⏳ |
| `ISM.ClockPair.forecast` | predict fresh B increment from earlier paired records | project clock comparison, ch. 20, III.6.4.F | positive calibration length | ⏳ |
| `ISM.ClockPair.risk` | squared prediction error | project clock comparison, ch. 20, III.6.4.F | given centered moments and zero covariance | ⏳ |
| `ISM.ClockPair.tail` | second moment tail inequality | project clock comparison, ch. 20, III.6.4.F | nonnegative weights, positive threshold | ⏳ |
| `ISM.ClockPair.extra` | additional delay increment transform | project clock comparison, ch. 20, III.6.4.F | independent mixture, 0 < r ≤ p | ⏳ |
| `ISM.ClockPair.mimic` | same arrival transform as a slower emitter | project clock comparison, ch. 20, III.6.4.F | cumulative delay without a fixed bound | ⏳ |
| `ISM.WalkClock.packet` | one localized integer packet | ch. 20, project protocol after Bourgain et al. (2013) | two direction channels | ⏳ |
| `ISM.WalkClock.free` | absent at step four and full return at eight | ch. 20, project protocol after Bourgain et al. (2013) | unit pulse, no intermediate tests | ⏳ |
| `ISM.WalkClock.transfer` | four free steps translate by two and multiply amplitudes by four | ch. 20, project protocol after Bourgain et al. (2013) | any localized input | ⏳ |
| `ISM.WalkClock.project` | retain both channels of one site | ch. 20, project protocol after Bourgain et al. (2013) | after two steps, unnormalized | ⏳ |
| `ISM.WalkClock.Ready` | nonzero packet at zero or two | ch. 20, project protocol after Bourgain et al. (2013) | block boundary invariant | ⏳ |
| `ISM.WalkClock.initial` | the pulse is ready | ch. 20, project protocol after Bourgain et al. (2013) | first channel at zero | ⏳ |
| `ISM.WalkClock.mass` | total packet weight | ch. 20, project protocol after Bourgain et al. (2013) | before normalization | ⏳ |
| `ISM.WalkClock.split` | no odd hit and equal two-step weights | ch. 20, project protocol after Bourgain et al. (2013) | localized even input | ⏳ |
| `ISM.WalkClock.positive` | normalization is legal | ch. 20, project protocol after Bourgain et al. (2013) | ready state | ⏳ |
| `ISM.WalkClock.again` | each measured branch remains ready | ch. 20, project protocol after Bourgain et al. (2013) | either possible even site | ⏳ |
| `ISM.WalkClock.half` | conditional physical click probabilities | ch. 20, project protocol after Bourgain et al. (2013) | zero then one half | ⏳ |
| `ISM.WalkClock.strobe` | scheduled inspections at four and eight | ch. 20, project protocol after Bourgain et al. (2013) | free probabilities zero then one | ⏳ |
| `ISM.WalkClock.negative` | complement of the origin projector | ch. 20, project protocol after Bourgain et al. (2013) | the remaining packet is at two | ⏳ |
| `ISM.WalkClock.afterHit` | active re-preparation or projected packet | ch. 20, project protocol after Bourgain et al. (2013) | instantaneous even for a lost record | ⏳ |
| `ISM.WalkClock.first` | first physical click at step 2(k+1) | ch. 20, project protocol after Bourgain et al. (2013) | continue on negative projections | ⏳ |
| `ISM.WalkClock.waiting` | geometric first detection | ch. 20, project protocol after Bourgain et al. (2013) | every step inspected | ⏳ |
| `ISM.WalkClock.disturbance` | early inspection changes step four | ch. 20, project protocol after Bourgain et al. (2013) | free, first and conditional readings | ⏳ |
| `ISM.WalkClock.counter` | probability generating function of the register | ch. 20, project protocol after Bourgain et al. (2013) | independent retention η between zero and one | ⏳ |
| `ISM.WalkClock.count_law` | binomial increments for either reset choice | ch. 20, project protocol after Bourgain et al. (2013) | one block is two external steps | ⏳ |
| `ISM.WalkClock.silent` | probability of no recorded click | ch. 20, project protocol after Bourgain et al. (2013) | empty initial register | ⏳ |
| `ISM.WalkSource.pulse` | single occupied channel at the origin | ch. 19, project walk protocol (III.6.3) | one unit in the first port | ⏳ |
| `ISM.WalkSource.walk` | integer source state | ch. 19, project walk protocol (III.6.3) | t steps on a periodic ring | ⏳ |
| `ISM.WalkSource.budget` | walk weight after t steps is 2^t | ch. 19, project walk protocol (III.6.3) | nonempty ring | ⏳ |
| `ISM.WalkSource.channel_bound` | site weight never exceeds total weight | ch. 19, project walk protocol (III.6.3) | bound on integer storage | ⏳ |
| `ISM.WalkSource.block` | couple a split input to the two channels at a site | ch. 19, project walk protocol (III.6.3) | same signed exchange at every site | ⏳ |
| `ISM.WalkSource.block_eq` | local preparation agrees with IntegerBell.source | ch. 19, project walk protocol (III.6.3) | no fitted input ratio | ⏳ |
| `ISM.WalkSource.count` | raw squared weight of two port records | ch. 19, project walk protocol (III.6.3) | site retained through the readout | ⏳ |
| `ISM.WalkSource.joint` | joint law of site and port pair | ch. 19, project walk protocol (III.6.3) | common normalization across all sites | ⏳ |
| `ISM.WalkSource.read` | observed law after forgetting the site | ch. 19, project walk protocol (III.6.3) | sum of squares over all sites | ⏳ |
| `ISM.WalkSource.split_site` | factorization into site weight and conditional port table | ch. 19, project walk protocol (III.6.3) | empty sites contribute zero | ⏳ |
| `ISM.WalkSource.site_law` | probability of a site equals its walk detector probability | ch. 19, project walk protocol (III.6.3) | independent of both settings | ⏳ |
| `ISM.WalkSource.law` | normalized port distribution | ch. 19, project walk protocol (III.6.3) | all ring sizes and times | ⏳ |
| `ISM.WalkSource.three_steps` | three local input pairs at t = 3 | ch. 19, project walk protocol (III.6.3) | three sites from the specified pulse | ⏳ |
| `ISM.WalkSource.uniform` | fair marginals on both wings | ch. 19, project walk protocol (III.6.3) | all settings, times and nonempty rings | ⏳ |
| `ISM.WalkSource.excess` | signed contribution q times (p−q) | ch. 19, project walk protocol (III.6.3) | orientation of the fixed CHSH expression | ⏳ |
| `ISM.WalkSource.site_score` | CHSH contribution including the site probability | ch. 19, project walk protocol (III.6.3) | common denominator | ⏳ |
| `ISM.WalkSource.score` | closed CHSH formula from the transported pairs | ch. 19, project walk protocol (III.6.3) | same source across settings | ⏳ |
| `ISM.WalkSource.violation_iff` | positive CHSH violation iff the total excess is positive | ch. 19, project walk protocol (III.6.3) | tests S > 2 | ⏳ |
| `ISM.WalkSource.evolution` | scores 2, 0, 1 and 5/2 at successive preparation times | ch. 19, project walk protocol (III.6.3) | fresh trials on three sites | ⏳ |
| `ISM.WalkSource.counts` | sixteen raw joint weights | ch. 19, project walk protocol (III.6.3) | three sites and three steps | ⏳ |
| `ISM.WalkSource.tables` | all sixteen unconditional probabilities | ch. 19, project walk protocol (III.6.3) | three sites and three steps | ⏳ |
| `ISM.WalkSource.no_local` | no finite setting-independent local response model | ch. 19, project walk protocol (III.6.3) | all sites included | ⏳ |
| `ISM.WalkSource.average` | CHSH is a convex combination of block scores | ch. 19, project walk protocol (III.6.3) | setting-independent weights | ⏳ |
| `ISM.WalkSource.tsirelson` | absolute score bounded by twice the square root of two | ch. 19, project walk protocol (III.6.3) | all ring sizes and times | ⏳ |
| `ISM.WalkSource.simple` | one zero port or equal magnitudes | ch. 19, project walk protocol (III.6.3) | sufficient for the restricted CHSH bound | ⏳ |
| `ISM.WalkSource.small_ring` | simple inputs remain at every site for any time | ch. 19, project walk protocol (III.6.3) | one or two sites | ⏳ |
| `ISM.WalkSource.early` | only simple inputs before the third step | ch. 19, project walk protocol (III.6.3) | all nonempty rings | ⏳ |
| `ISM.WalkSource.minimal` | violation requires at least three sites and three ticks | ch. 19, project walk protocol (III.6.3) | specified source, coupling and CHSH expression | ⏳ |
| `ISM.WalkSource.first_violation` | joint attainment of both minima | ch. 19, project walk protocol (III.6.3) | absolute CHSH score | ⏳ |
| `ISM.IntegerBell.Port` | two settings or two outcome labels | ch. 19, signed array model | bit 0 carries sign +1 | ⏳ |
| `ISM.IntegerBell.Pair` | four signed integers | ch. 19, signed array model | pair of ports, before transport | ⏳ |
| `ISM.IntegerBell.mix` | identity or sum and difference | ch. 19, signed array model | one control per side | ⏳ |
| `ISM.IntegerBell.left` | mix the first index | ch. 19, signed array model | one column at a time | ⏳ |
| `ISM.IntegerBell.right` | mix the second index | ch. 19, signed array model | one row at a time | ⏳ |
| `ISM.IntegerBell.gain` | scale of squared weight | ch. 19, signed array model | 1 or 2 | ⏳ |
| `ISM.IntegerBell.mass` | sum of two squared entries | ch. 19, signed array model | unscaled | ⏳ |
| `ISM.IntegerBell.total` | weight of the four entries | ch. 19, signed array model | positive for a physical preparation | ⏳ |
| `ISM.IntegerBell.prob` | joint readout | ch. 19, signed array model | common source and quadratic weights | ⏳ |
| `ISM.IntegerBell.corr` | agreement minus disagreement | Bell (1964), CHSH (1969), ch. 19 | binary outputs | ⏳ |
| `ISM.IntegerBell.source` | two-parameter signed source | ch. 19, signed array model | rows (p,q) and (q,−p) | ⏳ |
| `ISM.IntegerBell.couple` | signed exchange on the second row | ch. 19, signed array model | assumed preparation interaction | ⏳ |
| `ISM.IntegerBell.seeds` | integer recurrence approaching the bound | ch. 19, signed array model | chooses preparations, no claim about physical dynamics | ⏳ |
| `ISM.IntegerBell.pr` | Popescu–Rohrlich box | Popescu and Rohrlich (1994), ch. 19 | binary addition modulo two | ⏳ |
| `ISM.IntegerBell.commute` | operations commute | ch. 19, signed array model | algebraic order independence | ⏳ |
| `ISM.IntegerBell.law` | normalized joint probabilities | ch. 19, signed array model | positive preparation weight | ⏳ |
| `ISM.IntegerBell.alice` | first marginal independent of the second setting | ch. 19, signed array model | all integer arrays | ⏳ |
| `ISM.IntegerBell.bob` | second marginal independent of the first setting | ch. 19, signed array model | all integer arrays | ⏳ |
| `ISM.IntegerBell.product` | product readout for product input | ch. 19, signed array model | no coupling | ⏳ |
| `ISM.IntegerBell.prepare` | source from coupling a product | ch. 19, signed array model | initial vectors (1,1) and (p,q) | ⏳ |
| `ISM.IntegerBell.couple_total` | source interaction preserves squared weight | ch. 19, signed array model | signed permutation | ⏳ |
| `ISM.IntegerBell.uniform` | both observers see fair outputs for this family | ch. 19, signed array model | positive total, either setting | ⏳ |
| `ISM.IntegerBell.sign_memory` | same direct joint law, opposite correlations with one mixer | ch. 19, signed array model | sources (1,1) and (1,−1) | ⏳ |
| `ISM.IntegerBell.score` | CHSH reduction to two real combinations | ch. 19, signed array model | same four integers for all settings | ⏳ |
| `ISM.IntegerBell.strict` | every finite valid integer source lies strictly below the absolute Tsirelson bound | Cirel’son (1980), integer proof in ch. 19 | given composition and two settings | ⏳ |
| `ISM.IntegerBell.sharp` | supremum of absolute CHSH is twice the square root of two | Cirel’son (1980), integer proof in ch. 19 | unbounded integer precision | ⏳ |
| `ISM.IntegerBell.source_score` | closed form for CHSH | ch. 19, signed array model | two-parameter preparation | ⏳ |
| `ISM.IntegerBell.tables` | all sixteen rational probabilities | ch. 19, signed array model | source (5,2) | ⏳ |
| `ISM.IntegerBell.witness` | CHSH equals 82/29 | ch. 19, signed array model | source (5,2) | ⏳ |
| `ISM.IntegerBell.no_local` | no finite local model reproduces this correlation table | Bell (1964), CHSH (1969), ch. 19 | setting-independent hidden law | ⏳ |
| `ISM.IntegerBell.seeds_spec` | unbounded first component and squared Pell residual one | ch. 19, signed array model | starts at (1,0) | ⏳ |
| `ISM.IntegerBell.gap` | exact squared-score gap | ch. 19, signed array model | unit squared residual, positive first component | ⏳ |
| `ISM.IntegerBell.restricted` | one occupied port or equal magnitudes on second input obey CHSH bound 2 | ch. 19, signed array model | fixed source interaction | ⏳ |
| `ISM.IntegerBell.from_basis` | repeated walk mixer on (1,0) cannot supply a violation | ch. 19, signed array model | only the specified source and readout protocol | ⏳ |
| `ISM.IntegerBell.classical_bound` | factorized conditional responses imply CHSH at most two in absolute value | Bell (1964), CHSH (1969), ch. 19 | one finite hidden law independent of both settings | ⏳ |
| `ISM.IntegerBell.pr_law` | normalized Popescu–Rohrlich probabilities | Popescu and Rohrlich (1994), ch. 19 | each setting pair | ⏳ |
| `ISM.IntegerBell.pr_uniform` | uniform Popescu–Rohrlich marginals | Popescu and Rohrlich (1994), ch. 19 | no signalling | ⏳ |
| `ISM.IntegerBell.pr_score` | Popescu–Rohrlich CHSH equals four | Popescu and Rohrlich (1994), ch. 19 | algebraic maximum | ⏳ |
| `ISM.IntegerBell.pr_excluded` | Tsirelson bound excludes Popescu–Rohrlich correlations | Popescu and Rohrlich (1994), ch. 19 | any correlation table satisfying the bound | ⏳ |
| `ISM.IntegerWalk.rigidity` | negative fourth sign, gain two and quadratic weight | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | unit coefficient ansatz, nonnegative weights normalized at 0 and 1, common gain | ⏳ |
| `ISM.IntegerWalk.RingState` | pair of signed integers at each site | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | periodic spatial lattice | ⏳ |
| `ISM.IntegerWalk.step` | sum goes right, difference goes left | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | synchronous, no bound on stored integers | ⏳ |
| `ISM.IntegerWalk.weight` | unnormalized site weight | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | sum of squares across directions | ⏳ |
| `ISM.IntegerWalk.double` | one tick doubles the total weight | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | permutation after mixing | ⏳ |
| `ISM.IntegerWalk.total` | weight scales by two to the number of ticks | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | nonempty ring | ⏳ |
| `ISM.IntegerWalk.detector` | position readout by relative weight | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | physical use requires positive total | ⏳ |
| `ISM.IntegerWalk.law` | normalized detector law at every tick | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | positive initial weight | ⏳ |
| `ISM.IntegerWalk.cone` | equal neighborhood inputs imply equal local integers at time t | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | one lattice site per tick, normalized comparison also needs equal total weight | ⏳ |
| `ISM.IntegerWalk.interference` | identical channel weights lead to opposite certain outputs | project test of the Hadamard walk (Nayak and Vishwanath, quant-ph/0010117), ch. 19 | three sites, one tick, single preparation per readout | ⏳ |
| `ISM.Predictive.orbit` | state after k identical rational rotations | this project, ch. 13 | starts at zero | ⏳ |
| `ISM.Predictive.signal` | probability of zero after k rotations | this project, ch. 13 | fresh preparation, one terminal measurement | ⏳ |
| `ISM.Predictive.phase` | complex spectral parameter (3+4i)/5 | this project, ch. 13 | used in proofs only | ⏳ |
| `ISM.Predictive.numerators` | integer coordinates scaled by 5^k | this project, ch. 13 | fixed exact input and control | ⏳ |
| `ISM.Experiment` | controlled preparations with a normalized terminal law | Littman, Sutton and Singh (2001), adapted here | all finite words, one final record | ⏳ |
| `ISM.Experiment.run` | execute a word from left to right | Littman, Sutton and Singh (2001), adapted here | empty word leaves the preparation intact | ⏳ |
| `ISM.Experiment.Same` | equality of all future record laws | Littman, Sutton and Singh (2001), adapted here | alternative experiments on fresh copies | ⏳ |
| `ISM.Experiment.indistinguishable` | operational equivalence relation | Littman, Sutton and Singh (2001), adapted here | all controls are total | ⏳ |
| `ISM.Experiment.state` | class of indistinguishable preparations | Littman, Sutton and Singh (2001), adapted here | may have infinitely many classes | ⏳ |
| `ISM.Experiment.reduced` | induced experiment on the classes | Littman, Sutton and Singh (2001), adapted here | a mathematical quotient, with no efficiency claim | ⏳ |
| `ISM.FourControls.joint` | paired sign probabilities | this project, ch. 13 | fair initial sign, persistence in [0,1] | ⏳ |
| `ISM.FourControls.marginals` | both signs are fair | this project, ch. 13 | individual intervals only | ⏳ |
| `ISM.FourControls.rotateX` | X after a signed phase | this project, ch. 13 | positive sign for true | ⏳ |
| `ISM.FourControls.readout` | return probability | this project, ch. 13 | sum weighted branches | ⏳ |
| `ISM.FourControls.compress` | two moments suffice | this project, ch. 13 | unit mass, fixed terminal test | ⏳ |
| `ISM.FourControls.Action` | four interventions | this project, ch. 13 | Hahn echo, discarded Z record, reset or idle | ⏳ |
| `ISM.FourControls.prepare` | first kick and control | this project, ch. 13 | initial +X, reset to +X | ⏳ |
| `ISM.FourControls.branch` | transfer by source law | this project, ch. 13 | unnormalized mass and X,Y moments | ⏳ |
| `ISM.FourControls.predict` | two-kick test | this project, ch. 13 | source unaffected by actions | ⏳ |
| `ISM.FourControls.laws` | four analytic probabilities | this project, ch. 13 | same phase magnitude | ⏳ |
| `ISM.FourControls.hidden` | probe averages lose the correlation | this project, ch. 13 | free evolution | ⏳ |
| `ISM.FourControls.distinguish` | identify persistence from free return | this project, ch. 13 | known angle, nonzero sine | ⏳ |
| `ISM.FourControls.stability` | absolute calibration bound | this project, ch. 13 | radians, physical reference persistence | ⏳ |
| `ISM.Predictive.Disk` | centered predictions z and y | this project, ch. 13 | unit disk in the two measured coordinates | ⏳ |
| `ISM.Predictive.Control` | rotation, forgetting a basis result or resetting | this project, ch. 13 | selection is separate and partial | ⏳ |
| `ISM.Predictive.basis` | prepare zero or one | this project, ch. 13 | the reference prediction is one half | ⏳ |
| `ISM.Predictive.step` | update centered probabilities | this project, ch. 13 | rotation coefficients can be negative | ⏳ |
| `ISM.Predictive.read` | configuration law | this project, ch. 13 | zero has probability (1+z)/2 | ⏳ |
| `ISM.Predictive.model` | qubit prediction experiment | this project, ch. 13 | one rotation axis, two outcomes | ⏳ |
| `ISM.Predictive.quarter` | reference test rotation | this project, ch. 13 | cosine zero and sine one | ⏳ |
| `ISM.Predictive.tests` | probabilities of zero now and after a quarter turn | this project, ch. 13 | alternative settings | ⏳ |
| `ISM.Predictive.prepare` | initialize the disk from calibration | this project, ch. 13 | admissibility assumed | ⏳ |
| `ISM.Predictive.select` | conditional preparation from a selected basis result | this project, ch. 13 | none for zero probability | ⏳ |
| `ISM.Predictive.bloch` | matrix for the two predictions plus a hidden x coordinate | Bloch coordinates, Nielsen and Chuang ch. 2 | physical for Bloch vectors of length at most one | ⏳ |
| `ISM.Predictive.time` | half of the signed rotation angle | Bloch coordinates, Nielsen and Chuang ch. 2 | used only for comparison | ⏳ |
| `ISM.Predictive.reference` | matrix updates for rotations, dephasing and reset | Bloch coordinates, Nielsen and Chuang ch. 2 | one-axis quantum reference | ⏳ |
| `ISM.Predictive.column` | project a unitary column onto the disk | Bloch coordinates, Nielsen and Chuang ch. 2 | pure input in the comparison theorem | ⏳ |
| `ISM.IsProbDist` | a probability distribution on a finite configuration space | standard | | ⏳ |
| `ISM.GenStochasticProcess` | cumulative transition matrices `Γ(t ← 0)`, stochastic for `t ≥ 0`, with `Γ(0) = 1` | arXiv:2302.10778 | `Γ` is defined for every real `t`, but only `t ≥ 0` is constrained | ⏳ |
| `ISM.GenStochasticProcess.IsDivisionEvent` | `t'` is a time through which the dynamics factor stochastically | arXiv:2302.10778 | **Interpretive choice:** one family `Δ(t)` must work for *all* `t ≥ t'` | ⏳ |
| `ISM.GenStochasticProcess.IsDivisible` | every `t' ≥ 0` is a division event (Markovian case) | arXiv:2302.10778 | | ⏳ |
| `ISM.GenStochasticProcess.IsIndivisible` | not divisible | arXiv:2302.10778 | "indivisible" means *some* time fails, not *every* time | ⏳ |
| `ISM.GenStochasticProcess.IsDivisionEventUntil` | `t'` divides the dynamics up to the horizon `T`: a stochastic factor for every `t ∈ [t', T]` | — (this project), restricting arXiv:2302.10778; compare arXiv:2505.08785 | **Interpretive choice:** if `T < t'` the condition on `Δ` is vacuous | ⏳ |
| `ISM.GenStochasticProcess.IsDivisibleUntil` | every time in `[0, T]` divides up to `T` | — (this project) | vacuous for `T < 0`; concerns transitions from `t = 0`, not interventions | ⏳ |
| `ISM.probRate` | the time derivative of `Γᵢⱼ(t) = \|exp(-itH)ᵢⱼ\|²` | standard calculus | `2 Re(conj Uᵢⱼ · (-iHU)ᵢⱼ)`; certified by `hasDerivAt_ofHamiltonian_Γ` | ⏳ |
| `ISM.twoStepBalance` | `\|∑ₖ Hᵢₖ Hₖⱼ\|² - 2 ∑ₖ \|Hᵢₖ\|² \|Hₖⱼ\|²`, two-step interference against twice its incoherent counterpart | — (this project) | used for `i ≠ j` with `Hᵢⱼ = 0`; depends on the configuration basis | ⏳ |
| `ISM.ThreePath.H` | three sites in a row, links of strength `1/√2` | — | the scale only fixes the unit of time (levels `-1, 0, 1`) | ⏳ |
| `ISM.ThreePath.V` | the eigenvectors of `ThreePath.H`, in columns | — | used only in proofs | ⏳ |
| `ISM.ThreePath.process` | the process of the three-site path | — | | ⏳ |
| `ISM.almostComplete` | the complete graph on `N` sites without the link between `0` and `1`, all other links `1` | — | zero diagonal | ⏳ |
| `ISM.GenStochasticProcess.evolve` | `p(t) = Γ(t) p(0)` | arXiv:2302.10778 | | ⏳ |
| `ISM.colTV` | worst-case total-variation distance between corresponding columns, `max_j ½ ∑ᵢ \|Aᵢⱼ − Bᵢⱼ\|` | — (this project) | **Interpretive choice:** total variation, worst case over the initial configuration; other norms are possible | ⏳ |
| `ISM.GenStochasticProcess.factorDefect` | `inf` over stochastic `Δ` of `colTV(Γ(t), Δ Γ(t'))` | Le Cam deficiency (arXiv:1605.03301, Def. 2.5) | the initial state indexes the experiment | ⏳ |
| `ISM.GenStochasticProcess.divisionDefect` | the division defect of `t'`: `sup_{t ≥ t'}` of the factorization defect | application of Le Cam deficiency to arXiv:2512.18105 §3.1 | Zero iff `t'` is a division event; meaningful for `t' ≥ 0` | ⏳ |
| `ISM.IsBornRep` | `Γᵢⱼ = ‖Θᵢⱼ‖²` | arXiv:2309.03085 | | ⏳ |
| `ISM.IsUnistochastic` | `Γ` has a unitary Born representation | standard | | ⏳ |
| `ISM.GenStochasticProcess.ofUnitary` | the process `Γᵢⱼ(t) = ‖Uᵢⱼ(t)‖²` induced by a unitary evolution | arXiv:2302.10778 | rows and columns of `U` are indexed by the configurations, i.e. the basis is fixed | ⏳ |
| `ISM.hamiltonianEvolution` | `U(t) = exp(-itH)`, with `ℏ = 1` | standard | Mathlib's `NormedSpace.exp` on matrices; Hermiticity of `H` is a hypothesis of the theorems, not of the definition | ⏳ |
| `ISM.GenStochasticProcess.ofHamiltonian` | the process `Γᵢⱼ(t) = ‖exp(-itH)ᵢⱼ‖²` of a Hermitian Hamiltonian | arXiv:2302.10778 | | ⏳ |
| `ISM.Qubit.σx` | the Pauli matrix `σₓ` | standard | | ⏳ |
| `ISM.Qubit.U` | `exp(-i t σₓ)` | standard | written out explicitly; `U_eq_hamiltonianEvolution` proves it equals the matrix exponential | ⏳ |
| `ISM.Qubit.process` | the process of the qubit under `H = σₓ` | — | | ⏳ |
| `ISM.IsUnitaryDilation` | `Γ` is the system marginal of a unitary `U` on system ⊗ environment, environment prepared in `e₀` | arXiv:2309.03085 | measurement of the environment is not modelled; we only marginalize over it | ⏳ |
| `ISM.IsDensityMatrix` | a density matrix: positive semidefinite, trace one | standard | | ⏳ |
| `ISM.bornDensity` | Barandes' density matrix `Θ · diag(p) · Θᴴ` | arXiv:2302.10778 | built from a *diagonal* initial state (a mixture of configurations), as in the paper | ⏳ |
| `ISM.IsKrausFamily` | Kraus operators: `∑ Kᴴ K = 1` | standard | finite Kraus index | ⏳ |
| `ISM.krausChannel` | the channel `ρ ↦ ∑ K ρ Kᴴ` | standard | | ⏳ |
| `ISM.krausTransition` | the channel's transition probabilities in the configuration basis, `∑ₖ ‖Kₖᵢⱼ‖²` | standard | | ⏳ |
| `ISM.classicalKraus` | auxiliary: Kraus operators `√Γ_ab ∣a⟩⟨b∣` realizing a stochastic matrix | standard | auxiliary construction | ⏳ |
| `ISM.IsIdealMeasurement` | an ideal (von Neumann) measurement of the observable with eigenbasis the columns of `V`, recorded by a pointer | von Neumann (1932); arXiv:2302.10778 | **Interpretive choice:** an outcome *is* a pointer configuration. Non-degenerate observables only. The pointer has one configuration per outcome plus `ready` | ⏳ |
| `ISM.measurementVec` | auxiliary: columns of the measurement unitary with the pointer ready | — | auxiliary construction | ⏳ |
| `ISM.readyState` | composite state "system in `ψ`, pointer ready" | — | | ⏳ |
| `ISM.measuredEvolution` | evolve the system by `U`, measure with `M`, then evolve the system by `W`; the pointer does not move outside the measurement | arXiv:2302.10778 | **Interpretive choice:** the measurement is instantaneous and the pointer is frozen after it | ⏳ |
| `ISM.normSqMatrix` | the matrix of squared moduli `‖Aᵢⱼ‖²` | standard | | ⏳ |
| `ISM.pointerMarginal` | the system's transition matrix `∑ₚ ‖Θ (i, p) (j, ready)‖²`, summing over the pointer | arXiv:2302.10778 | the pointer always starts ready, so other initial pointer configurations are ignored | ⏳ |
| `ISM.measuredComposite` | composite evolution: `U t ⊗ 1` before `t₁`, then measurement at `t₁`, then `U t U(t₁)† ⊗ 1` | arXiv:2302.10778 | after the measurement the system keeps the *same* Hamiltonian dynamics, now applied from `t₁` | ⏳ |
| `ISM.GenStochasticProcess.measuredAt` | the system's process when its dynamics `U t` is interrupted by a measurement at `t₁ > 0` | arXiv:2302.10778 | | ⏳ |
| `ISM.Qubit.configMeasurement` | an ideal measurement of the qubit's configuration | — | chosen noncomputably; no result depends on the choice | ⏳ |
| `ISM.Qubit.measuredProcess` | the qubit process with a configuration measurement at `π/4` | — | | ⏳ |
| `ISM.IsRecording` | `E` records the system's configuration `k` in the environment state `φ k`, leaving the configuration unchanged | Zurek (2003); arXiv:2302.10778 | **Interpretive choice:** the record is instantaneous and does not disturb the configuration (a "pure decoherence" interaction). Records need not be orthogonal | ⏳ |
| `ISM.overlap` | overlap `⟨φ_l, φ_k⟩ = ∑ₑ φ k e · conj (φ l e)` of two records | standard | | ⏳ |
| `ISM.recordingVec` | auxiliary: columns `\|j⟩ ⊗ \|φ j⟩` of a recording unitary | — | auxiliary construction | ⏳ |
| `ISM.recordedEvolution` | evolve by `U`, record with `E`, evolve by `W`; the environment is frozen otherwise | arXiv:2302.10778 | | ⏳ |
| `ISM.envMarginal` | the system's transition matrix, summing over the environment, environment initially in `e₀` | arXiv:2302.10778 | generalizes `pointerMarginal` to any environment | ⏳ |
| `ISM.recordedComposite` | composite evolution with a recording at `t₁` and the same dynamics before and after | arXiv:2302.10778 | | ⏳ |
| `ISM.GenStochasticProcess.recordedAt` | the system's process when an environment records it at `t₁ > 0` | arXiv:2302.10778 | | ⏳ |
| `ISM.Qubit.recordState` | records `(1, 0)` and `(cos θ, sin θ)` of the qubit's two configurations, overlap `cos θ` | — | | ⏳ |
| `ISM.Qubit.recorder` | a unitary that records the qubit with `recordState θ` | — | chosen noncomputably; no result depends on the choice | ⏳ |
| `ISM.Qubit.decoheredProcess` | the qubit process with a partial record at `π/4` | — | | ⏳ |
| `ISM.GenStochasticProcess.prod` | the process of two independent systems, `Γ(t) = Γ₁(t) ⊗ Γ₂(t)` | standard | "independent" means no interaction at any time | ⏳ |
| `ISM.Circuit.prefixMatrix` | product of the first k gates in execution order | Nielsen–Chuang, ch. 4 | the earliest gate acts on the right, excess steps do nothing | ⏳ |
| `ISM.Circuit.evolution` | cumulative circuit unitary at floor(t) | ch. 18, this project | one integer step per gate, no interpolation | ⏳ |
| `ISM.Circuit.process` | transition probabilities of the accumulated unitary | arXiv:2302.10778 applied to circuits | no intermediate measurement | ⏳ |
| `ISM.Circuit.onHead` | tensor a one-qubit gate with an operation on the remaining wires | Nielsen–Chuang, ch. 4 | wire zero is first | ⏳ |
| `ISM.DoubleHadamard.gate` | the unitary Hadamard of ch. 11 | Nielsen–Chuang, ch. 1 | same matrix as BellPair.hadamard | ⏳ |
| `ISM.DoubleHadamard.layer` | parallel Hadamards on n bits | tensor power | identity on the empty register | ⏳ |
| `ISM.Plan` | finite instrument tree indexed by its transcript type | Nielsen–Chuang ch. 2, 8 | one recorded Kraus index per step | ⏳ |
| `ISM.Plan.branch` | operator for one complete record | ch. 18 | rightmost acts first | ⏳ |
| `ISM.Plan.evolve` | recursive update of the unnormalized state | ch. 18 | retains branch probability | ⏳ |
| `ISM.DeutschJozsa.oracle` | Boolean phase query | Cleve et al. 1998 | one invocation | ⏳ |
| `ISM.Grover.roundStep` | sign change then reflection about the mean | Grover 1996 | two classes weighted by marked fraction | ⏳ |
| `ISM.Grover.ray` | angular coordinates for two classes | ch. 18 | amplitudes relative to uniform input | ⏳ |
| `ISM.Grover.queries` | iteration count near first maximum | ch. 18 | floor of π/(4θ) | ⏳ |
| `ISM.Grover.searchStep` | one full vector iteration | Grover 1996 | real amplitudes | ⏳ |
| `ISM.Grover.expand` | assign class amplitudes to individual strings | ch. 18 | first component marked | ⏳ |
| `ISM.Shor.Bits` | n binary wires | Shor (1997), ch. 18 | Fin 2 digits | ⏳ |
| `ISM.Shor.value` | word interpreted as a natural | Shor (1997), ch. 18 | wire zero least significant | ⏳ |
| `ISM.Shor.flipBits` | wire reversal | Shor (1997), ch. 18 | self-inverse permutation | ⏳ |
| `ISM.Shor.encoding` | bijection of words and bins | Shor (1997), ch. 18 | 2ⁿ bins | ⏳ |
| `ISM.Shor.root` | positive Fourier root of unity | Shor (1997), ch. 18 | primitive for positive register size | ⏳ |
| `ISM.Shor.Gate` | unitary group on finite labels | Shor (1997), ch. 18 | bundled matrix | ⏳ |
| `ISM.Shor.run` | product of a gate list | Shor (1997), ch. 18 | execution order | ⏳ |
| `ISM.Shor.digit` | contribution to a controlled phase | Shor (1997), ch. 18 | head and one higher bit | ⏳ |
| `ISM.Shor.rotation` | two-wire diagonal phase | Shor (1997), ch. 18 | exact angle | ⏳ |
| `ISM.Shor.core` | recursive transform before reversal | Shor (1997), ch. 18 | higher bits processed first | ⏳ |
| `ISM.Shor.qft` | Fourier circuit | Shor (1997), ch. 18 | final wire permutation | ⏳ |
| `ISM.Shor.count` | number of operations before reversal | Shor (1997), ch. 18 | n(n+1)/2 | ⏳ |
| `ISM.Shor.qft_eq` | positive-sign normalized Fourier matrix | Shor (1997), ch. 18 | all words, after reversal | ⏳ |
| `ISM.Shor.Work` | two residue registers | Shor (1997), ch. 18 | second for scratch | ⏳ |
| `ISM.Shor.act` | classical permutation program | Shor (1997), ch. 18 | execution order | ⏳ |
| `ISM.Shor.bits` | d-bit encoding of a residue | Shor (1997), ch. 18 | reduced modulo 2ᵈ | ⏳ |
| `ISM.Shor.addBit` | translation by a scaled constant | Shor (1997), ch. 18 | controlled by one source digit | ⏳ |
| `ISM.Shor.multiply` | multiply by a unit | Shor (1997), ch. 18 | two addition passes and a swap | ⏳ |
| `ISM.Shor.clean` | reversible multiplication returns scratch to zero | Shor (1997), ch. 18 | D ≤ 2ᵈ | ⏳ |
| `ISM.Shor.control` | control a permutation | Shor (1997), ch. 18 | one exponent bit | ⏳ |
| `ISM.Shor.modular` | controlled products of binary powers | Shor (1997), ch. 18 | constants precomputed | ⏳ |
| `ISM.Shor.mod_count` | n(2d+1) reversible operations | Shor (1997), ch. 18 | controlled modular translations and swaps | ⏳ |
| `ISM.Shor.modular_eq` | controlled modular powering | Shor (1997), ch. 18 | initial and final scratch zero | ⏳ |
| `ISM.Shor.program` | initialize residue then exponentiate | Shor (1997), ch. 18 | initial target zero | ⏳ |
| `ISM.Shor.label` | power of the unit and cleared scratch | Shor (1997), ch. 18 | work basis label | ⏳ |
| `ISM.Shor.circuit` | preparation, reversible arithmetic and QFT | Shor (1997), ch. 18 | QFT bundled at readout | ⏳ |
| `ISM.Shor.amp` | joint amplitude by work label | Shor (1997), ch. 18 | two factors of 1/√N | ⏳ |
| `ISM.Shor.amplitude` | actual joint circuit entry | Shor (1997), ch. 18 | initial zero registers | ⏳ |
| `ISM.Shor.prob` | first-register probability via Circuit.readout | Shor (1997), ch. 18 | hidden residues summed | ⏳ |
| `ISM.Shor.prob_eq` | sum of squared joint amplitudes | Shor (1997), ch. 18 | arbitrary order | ⏳ |
| `ISM.Shor.twist` | conjugate phase of an orbit character | Shor (1997), ch. 18 | indexed by numerator | ⏳ |
| `ISM.Shor.correlation` | weighted sum over orbit labels | Shor (1997), ch. 18 | no auxiliary measurement required | ⏳ |
| `ISM.Shor.nearest` | round the scaled numerator | Shor (1997), ch. 18 | ties upward | ⏳ |
| `ISM.Shor.peak` | at least 4/(π²r) in each nearest bin | Shor (1997), ch. 18 | finite register | ⏳ |
| `ISM.Shor.fraction` | finite Euclidean continued fraction | Shor (1997), ch. 18 | rational arithmetic | ⏳ |
| `ISM.Shor.stable` | convergents stabilize by index 2n+1 | Shor (1997), ch. 18 | denominator at most 2ⁿ | ⏳ |
| `ISM.Shor.denominators` | first 2n+2 candidate denominators | Shor (1997), ch. 18 | duplicates removed | ⏳ |
| `ISM.Shor.recovered` | true order among candidates | Shor (1997), ch. 18 | coprime numerator and N greater than r² | ⏳ |
| `ISM.Shor.guess` | least verified positive candidate at most D | Shor (1997), ch. 18 | zero if none | ⏳ |
| `ISM.Shor.find_order` | one-shot order recovery bound | Shor (1997), ch. 18 | D ≤ 2ᵈ and D² < 2ⁿ | ⏳ |
| `ISM.Shor.divisor` | gcd of D and the half-order power minus one | Shor (1997), ch. 18 | candidate only | ⏳ |
| `ISM.Shor.proper` | proper divisor greater than one | Shor (1997), ch. 18 | checked before return | ⏳ |
| `ISM.Shor.properDecidable` | decision procedure for the divisor check | Shor (1997), ch. 18 | natural arithmetic | ⏳ |
| `ISM.Shor.partners` | pair bases to guarantee at least half are useful | Shor (1997), ch. 18 | CRT for odd inputs with distinct primes | ⏳ |
| `ISM.Shor.success` | probability of a proper divisor given a unit | Shor (1997), ch. 18 | single readout | ⏳ |
| `ISM.Shor.attempt` | unconditional mass per trial | Shor (1997), ch. 18 | nonunits and excess words rejected | ⏳ |
| `ISM.Shor.attempt_ge` | success at least 1/(π²(d+1)²) | Shor (1997), ch. 18 | uniform bit draw and independent fresh registers | ⏳ |
| `ISM.Shor.probe` | two exponent inputs | project comparison on the Shor circuit, ch. 13 and 18 | only the highest wire can differ | ⏳ |
| `ISM.Shor.probe_value` | input has value bN/2 | project comparison on the Shor circuit, ch. 13 and 18 | N is a power of two at least two | ⏳ |
| `ISM.Shor.probe_sign` | relative sign between halves | project comparison on the Shor circuit, ch. 13 and 18 | before modular powering | ⏳ |
| `ISM.Shor.beforeQFT` | joint law immediately before Fourier | project comparison on the Shor circuit, ch. 13 and 18 | work starts clean | ⏳ |
| `ISM.Shor.cut_column` | exact column of the process at the cut | project comparison on the Shor circuit, ch. 13 and 18 | QFT bundled as the last gate | ⏳ |
| `ISM.Shor.same_cut` | same joint law for all basis inputs on the exponent register | project comparison on the Shor circuit, ch. 13 and 18 | includes scratch | ⏳ |
| `ISM.Shor.probe_amp` | amplitude of either probe | project comparison on the Shor circuit, ch. 13 and 18 | actual modular gate list | ⏳ |
| `ISM.Shor.paired` | sum over paired exponents and complete periods | project comparison on the Shor circuit, ch. 13 and 18 | order divides half the register | ⏳ |
| `ISM.Shor.probeLaw` | terminal exponent law | project comparison on the Shor circuit, ch. 13 and 18 | auxiliary registers summed out | ⏳ |
| `ISM.Shor.output_law` | normalized terminal probabilities | project comparison on the Shor circuit, ch. 13 and 18 | clean preparation | ⏳ |
| `ISM.Shor.support_zero` | standard peaks are exactly the multiples of N/r | project comparison on the Shor circuit, ch. 13 and 18 | r divides N/2 | ⏳ |
| `ISM.Shor.support_high` | exactly odd bins survive the high-bit flip | project comparison on the Shor circuit, ch. 13 and 18 | r divides N/2 | ⏳ |
| `ISM.Shor.fifteen` | multiples of 64 versus odd bins | project comparison on the Shor circuit, ch. 13 and 18 | modulus 15, base 2, N = 256 | ⏳ |
| `ISM.Shor.tv` | half the sum of absolute differences | project comparison on the Shor circuit, ch. 13 and 18 | finite output laws, Le Cam (1964) | ⏳ |
| `ISM.Shor.separated` | output TV equals one | project comparison on the Shor circuit, ch. 13 and 18 | two inputs, r divides N/2 | ⏳ |
| `ISM.Shor.half_error` | worst-case TV at least one half | project comparison on the Shor circuit, ch. 13 and 18 | any common function of the cut law | ⏳ |
| `ISM.Shor.attain_half` | a stochastic kernel exactly reaches one half | project comparison on the Shor circuit, ch. 13 and 18 | mixture of the two known output laws | ⏳ |
| `ISM.Shor.bit_iff` | exact deterministic label must separate the two inputs and conversely | project comparison on the Shor circuit, ch. 13 and 18 | fixed continuation, arbitrary decoder | ⏳ |
| `ISM.Shor.one_bit` | two labels suffice | project comparison on the Shor circuit, ch. 13 and 18 | decoder may store the output laws | ⏳ |
| `ISM.Shor.recorded` | uniform visible law after a full basis record | Shor (1997), ch. 18 | immediately before QFT | ⏳ |
| `ISM.Shor.peak_above_uniform` | coherent zero bin exceeds uniform | Shor (1997), ch. 18 | N ≥ 4D | ⏳ |
| `ISM.Shor.width` | input bit length | Shor (1997), ch. 18 | positive inputs | ⏳ |
| `ISM.Shor.early` | classical divisor checks | Shor (1997), ch. 18 | two and integer roots | ⏳ |
| `ISM.Shor.rounds` | trial budget | Shor (1997), ch. 18 | 16(d+1)²t | ⏳ |
| `ISM.Shor.failure` | all trials fail after preliminary checks | Shor (1997), ch. 18 | independent trials | ⏳ |
| `ISM.Shor.shor` | failure at most exp(−t) for one proper divisor | Shor (1997), ch. 18 | composite D greater than two | ⏳ |
| `ISM.Shor.output` | checked result after readout | Shor (1997), ch. 18 | none triggers retry | ⏳ |
| `ISM.Shor.checked` | every returned result is a proper divisor | Shor (1997), ch. 18 | even for incorrect order estimates | ⏳ |
| `ISM.Shor.quantumCost` | expanded quantum operation count | Shor (1997), ch. 18 | residue gates and exact phase primitives | ⏳ |
| `ISM.Shor.quantum_count` | 6d²+5d+2 quantum operations | Shor (1997), ch. 18 | one wire reversal | ⏳ |
| `ISM.Shor.draw` | probability given a random word | Shor (1997), ch. 18 | reject out-of-range and nonunit words | ⏳ |
| `ISM.Shor.uniform_draw` | average over 2ᵈ words equals attempt | Shor (1997), ch. 18 | all bit strings | ⏳ |
| `ISM.Shor.scanCost` | continued fraction and power test budget | Shor (1997), ch. 18 | arithmetic operations | ⏳ |
| `ISM.Shor.trialCost` | one full trial budget | Shor (1997), ch. 18 | including classical preparation and checks | ⏳ |
| `ISM.Shor.total_cost` | polynomial budget through all trials | Shor (1997), ch. 18 | single split, exact arithmetic model | ⏳ |
| `ISM.Period.modPow` | binary modular power | Shor 1997 | classical arithmetic, high bit first | ⏳ |
| `ISM.Period.weight` | Born probability of Fourier bin k | Shor 1997 | uniform progression of m distinct indices in range | ⏳ |
| `ISM.Period.transform` | recursive unnormalised DFT | ch. 18 | even and odd subproblems | ⏳ |
| `ISM.Simulation.step` | first order product formula | Lloyd 1996 | list in matrix order | ⏳ |
| `ISM.Circuit.place` | gate on selected wires given a register split | Nielsen–Chuang ch. 4 | spectators evolve by identity | ⏳ |
| `ISM.Circuit.onWire` | act on one labelled bit | ch. 18 | other wires keep their labels | ⏳ |
| `ISM.Circuit.pairSplit` | select two ordered wires and the remaining bits | ch. 18 | distinct wire indices required | ⏳ |
| `ISM.Circuit.permutation` | unitary of a reversible update f | Nielsen–Chuang ch. 4 | column j goes to f(j) | ⏳ |
| `ISM.Circuit.readout` | marginal output distribution after preparing an auxiliary register in zero | ch. 8, 18 | sum after the full circuit | ⏳ |
| `ISM.CircuitGates.X` | Pauli X | Nielsen–Chuang ch. 4 | Qubit.σx | ⏳ |
| `ISM.CircuitGates.Y` | Pauli Y | Nielsen–Chuang ch. 4 | Qubit.σy | ⏳ |
| `ISM.CircuitGates.Z` | Pauli Z | Nielsen–Chuang ch. 4 | Qubit.σz | ⏳ |
| `ISM.CircuitGates.phase` | phase gate diag(1, exp(iθ)) | Nielsen–Chuang ch. 4 | θ in radians | ⏳ |
| `ISM.BellCircuit.toggle` | controlled NOT as a bit permutation | Nielsen–Chuang §1.3.6 | first bit controls second | ⏳ |
| `ISM.BellCircuit.prepare` | Hadamard on first wire followed by CNOT | ch. 11, 18 | apply to 00 for the Bell state | ⏳ |
| `ISM.BellCircuit.basis` | readout basis change | ch. 11, 18 | false for identity, true for Hadamard on both wires | ⏳ |
| `ISM.BellPair.hadamard` | the Hadamard gate `(1/√2)[[1, 1], [1, -1]]` | standard | | ⏳ |
| `ISM.BellPair.cnot` | the CNOT gate `\|a, b⟩ ↦ \|a, b + a⟩` | standard | | ⏳ |
| `ISM.BellPair.prep` | Bell-pair preparation `CNOT · (H ⊗ 1)` | Nielsen–Chuang §1.3.6 | | ⏳ |
| `ISM.chsh` | the CHSH combination `E₀₀ + E₀₁ + E₁₀ - E₁₁` | CHSH (1969) | | ⏳ |
| `ISM.LHVModel` | a local hidden-variable model: a finite hidden variable with distribution `μ`, outcomes `α x l`, `β y l` in `[-1, 1]` | Bell (1964); CHSH (1969) | finite `Λ`; locality = Alice's outcome independent of Bob's setting and vice versa; `[-1, 1]` covers local randomness | ⏳ |
| `ISM.LHVModel.corr` | the correlation `∑ μ(l) α(x, l) β(y, l)` | standard | | ⏳ |
| `ISM.expect` | expectation value `Re ⟨ψ, X ψ⟩` (unnormalized `ψ`) | standard | | ⏳ |
| `ISM.BellPair.rotR` | the real rotation by `θ` | standard | | ⏳ |
| `ISM.BellPair.rot` | the rotation by `θ` as a complex matrix: a local change of basis on one qubit | standard | | ⏳ |
| `ISM.BellPair.sgn` | outcome `+1` for configuration `0`, `-1` for `1` | standard | | ⏳ |
| `ISM.BellPair.corr` | correlation when Alice rotates by `a`, Bob by `b`, then both configurations are read | ours (stochastic reading); standard quantum content | "measuring" = local unitary then reading the configuration, as in ch. 9 | ⏳ |
| `ISM.BellPair.alice` | Alice's CHSH settings `0, π/4` | standard | | ⏳ |
| `ISM.BellPair.bob` | Bob's CHSH settings `π/8, -π/8` | standard | | ⏳ |
| `ISM.BellPair.bellCorr` | the four Bell-pair correlations at those settings | standard | | ⏳ |
| `ISM.stochCorr` | correlations from the transition probabilities of a composite process: prepare with `Θ` from `j`, apply local unitaries `U x`, `V y`, read both configurations with outcomes `a x`, `b y` | ours (stochastic statement) | | ⏳ |
| `ISM.rotObs` | the observable `Uᴴ diag(a) U` measured by "rotate by `U`, then read with outcomes `a`" | standard | | ⏳ |
| `ISM.localPair` | Alice's and Bob's apparatuses acting together, each on its own system and pointer | ours | the order of factors `(A × B) × (Option A × Option B)` is a convention | ⏳ |
| `ISM.pointerJoint` | the joint distribution of the two pointers after preparation and both measurements | ours | summed over the systems' final configurations | ⏳ |
| `ISM.pointerCorr` | correlations of the two pointers' readings | ours | | ⏳ |
| `ISM.bobLocal` | Bob's local operation: a unitary on his system and his own ancilla, identity on Alice's system | standard (Stinespring form of a local operation) | ancilla `E` is Bob's alone | ⏳ |
| `ISM.aliceMarginal` | Alice's transition probabilities, summing over Bob's system and ancilla | standard | | ⏳ |
| `ISM.dilationVec` | auxiliary: columns `∑ i, √Γᵢⱼ ∣i⟩⊗∣some j⟩` of the dilation | — | auxiliary construction, no physical claim | ⏳ |
| `ISM.realBlock` | the real `2 × 2` block `[[re z, −im z], [im z, re z]]` of a complex number | standard | `false` = real part, `true` = imaginary part | ⏳ |
| `ISM.realifyFun` | the underlying function of `realify` | standard | auxiliary | ⏳ |
| `ISM.realify` | the realification `A + iB ↦ [[A, −B], [B, A]]` on `n × Bool`, a ring homomorphism | Stueckelberg (1960); arXiv:2507.21192 §4.2 | the extra `Bool` is the hidden bit | ⏳ |
| `ISM.complexStructure` | the complex structure `J = realify(i · 1)`, with `J² = −1` | standard; arXiv:2602.01043 §2 | | ⏳ |
| `ISM.realGenerator` | the real generator `A = realify(−iH)`, so that `realify(exp(−itH)) = exp(tA)` | Stueckelberg (1960) | | ⏳ |
| `ISM.IsOrthostochastic` | `Γ` is the matrix of squared entries of a real orthogonal matrix | standard (arXiv:math/0402325) | | ⏳ |
| `ISM.Triangle.H` | the triangle Hamiltonian: adjacency matrix of `K₃`, `Hᵢⱼ = 1` for `i ≠ j` | standard | real and symmetric | ⏳ |
| `ISM.Triangle.process` | the process of the triangle Hamiltonian | — | | ⏳ |
| `ISM.Qubit.rotGen` | `S = [[0, −1], [1, 0]]`, the generator of plane rotations | standard | | ⏳ |
| `ISM.nonUnistochastic` | the `3 × 3` stochastic matrix `[[½, 0, ½], [½, ½, 0], [0, ½, ½]]` | standard (arXiv:math/0402325) | a witness, no physical claim | ⏳ |
| `ISM.recordVec` | auxiliary: columns `∑ i, √Γᵢⱼ ∣i⟩⊗∣j⟩` of a dilation with environment `n` | — | auxiliary construction | ⏳ |
| `ISM.interference` | the interference term `∑_{k ≠ l} Re(conj(Wᵢₖ Θₖⱼ) Wᵢₗ Θₗⱼ)`: the cross terms of `\|W Θ\|²` | standard (cross terms of the Born rule); arXiv:2302.10778 | relative to a chosen intermediate time `t'`, through `W = U(t) U(t')†` | ⏳ |
| `ISM.observable` | the observable `V diag(c) V†` with eigenbasis the columns of `V` and eigenvalues `c` | standard; "emergeable", arXiv:2302.10778 §4.1 | | ⏳ |
| `ISM.Qubit.σz` | the Pauli matrix `σ_z` | standard | | ⏳ |
| `ISM.Qubit.σy` | the Pauli matrix `σ_y` | standard | | ⏳ |
| `ISM.Qubit.reversedU` | the qubit evolution with field `-σₓ` until `π/4` and `σₓ` afterwards: `U(-t)`, then `U(t - π/2)` | — (this project) | the field is switched abruptly at `π/4`; `U` is continuous there but not differentiable | ⏳ |
| `ISM.Qubit.reversedProcess` | the process of `reversedU` | — (this project) | | ⏳ |
| `ISM.blockEmbed` | auxiliary: a `2 × 2` matrix acting on two configurations (through an equivalence `n ≃ Fin 2 ⊕ Fin r`), identity on the rest | — | auxiliary construction | ⏳ |
| `ISM.futureObservables` | the observables a fixed set `S` of later evolutions can reveal: the span of the Heisenberg-evolved configuration projectors `U† Pᵢ U`, `U ∈ S` | — (this project); standard Heisenberg picture | complex span of all matrices, not restricted to Hermitian ones; for unitary `S` the Hermitian part carries the physics | ⏳ |
| `ISM.Triangle.shift` | the cyclic shift on the triangle's three configurations, `Cᵢⱼ = 1` iff `j = i + 1` mod 3 | — | `H = C + Cᵀ` (`ISM.Triangle.H_eq`) | ⏳ |
| `ISM.FreeGaussian.gauss` | the Gaussian `e^{-π b x²}` on `ℝ`, `b` complex | standard | `b` real gives a Gaussian of width `1/√(4π b)` in `\|·\|²` | ⏳ |
| `ISM.FreeGaussian.gaussLp` | `e^{-π b x²}` as a vector of `L²(ℝ)` (`Re b > 0`) | standard | | ⏳ |
| `ISM.FreeGaussian.gaussState` | the normalized Gaussian state `φ_β ∝ e^{-πβx²}` centred at `0` (`0` if `β ≤ 0`) | standard | the localized states of the no-go | ⏳ |
| `ISM.RulerQutrit.V` | eigenvectors of the three-level example: the columns of the reflection `1 − (2/3) J` | — (this project) | real, no zero entry | ⏳ |
| `ISM.RulerQutrit.levels` | levels `0, 1, 4` of the three-level example (a Golomb ruler) | — (this project) | differences distinct; three add up to zero only around a triangle | ⏳ |
| `ISM.RulerQutrit.H` | the three-level example `H = V diag(0, 1, 4) V†` | — (this project) | | ⏳ |
| `ISM.bohrComponent` | the Bohr component of `X` at frequency `ω`: its matrix elements between eigenvectors of `H` whose eigenvalues differ by `ω` | standard (Heisenberg picture in the energy basis) | built from Mathlib's `eigenvectorUnitary`; for `ω = 0` it is the conserved part of `X` | ⏳ |
| `ISM.bohrChar` | auxiliary: the character `t ↦ e^{-iωt}` of `(ℝ, +)` | — | auxiliary, for Dedekind's lemma | ⏳ |
| `ISM.offSqrt` | auxiliary: `√Γᵢⱼ` off the diagonal, `0` on it | — | auxiliary | ⏳ |
| `ISM.rotDilationFun` | auxiliary: the entries of `rotDilation` | — | auxiliary | ⏳ |
| `ISM.rotDilation` | an explicit real orthogonal dilation of `Γ` on `n × Option n`: rotations in mutually orthogonal planes | — (this project) | **Original construction**, a formula: continuous in `Γ`, equal to `1` at `Γ = 1` | ⏳ |
| `ISM.GenStochasticProcess.dilation` | the explicit dilation family `rotDilation (Γ (max t 0))` of a process | — (this project) | `Γ` is only constrained for `t ≥ 0`, hence `max t 0` | ⏳ |
| `ISM.GenStochasticProcess.IsUnistochasticProcess` | every `Γ(t)`, `t ≥ 0`, is unistochastic | arXiv:2309.03085 §3.5 | **Interpretive choice:** conditioned on `t = 0` only, as are all our processes | ⏳ |
| `ISM.GenStochasticProcess.IsSubsystem` | `P` is the marginal of `Q` on `n × m`, the other subsystem starting in `e₀` | arXiv:2309.03085 §3.4 | **Interpretive choice:** a fixed initial `e₀`; Barandes calls its value irrelevant | ⏳ |
| `ISM.IsDivisionTime` | `t'` divides a family of (possibly rectangular) transition matrices: `Γ t = Δ t Γ t'` with `Δ t` stochastic for `t ≥ t'` | arXiv:2302.10778 | same condition as `IsDivisionEvent`; used for system ⊗ apparatus with the apparatus initially ready | ⏳ |
| `ISM.measKraus` | the Kraus operators `K b i j = M (i, b) (j, e₀)` of a measurement interaction `M` with pointer ready in `e₀` | standard (Kraus 1971) | **Interpretive choice:** an outcome is a pointer configuration `b` | ⏳ |
| `ISM.IsPOVM` | a POVM: positive semidefinite effects summing to `1` | standard | finitely many outcomes | ⏳ |
| `ISM.prepState` | composite state "system in `ψ`, pointer in `e₀`" | — | | ⏳ |
| `ISM.krausVec` | auxiliary: columns `∑ (i, b), K b i j ∣i, b⟩` of a measurement unitary | — | auxiliary construction | ⏳ |
| `ISM.projector` | the spectral projector `V diag(1_{f a = b}) V†` of a (possibly degenerate) observable | standard | `f` assigns each eigenvector `v a` its outcome; degeneracy = `f` not injective | ⏳ |
| `ISM.liftFst` | the first apparatus acting on system ⊗ first pointer, identity on the second pointer | — | | ⏳ |
| `ISM.swapEquiv` | auxiliary reordering `n × κ₁ × κ₂ ≃ (n × κ₂) × κ₁` | — | auxiliary | ⏳ |
| `ISM.liftSnd` | the second apparatus acting on system ⊗ second pointer, identity on the first | — | | ⏳ |
| `ISM.twoMeasurements` | evolve by `U`, measure with `M₁`, evolve by `W`, measure with `M₂`; each pointer is frozen outside its measurement | Wigner (1963) | **Interpretive choice:** instantaneous measurements | ⏳ |
| `ISM.readyProb` | transition probabilities of system ⊗ pointer from `(j, e₀)` | — | only the ready-pointer columns, as in an experiment | ⏳ |
| `ISM.prodRecord` | the joint record `∏ᵣ φ r k (e r)` stored by `M` independent environment fragments | Joos–Zeh (1985) | fragments record independently | ⏳ |
| `ISM.KernelProcess` | a generalized stochastic process on a measurable configuration space: Markov kernels `Γ t` for `t ≥ 0`, `Γ 0 = id` | arXiv:2302.10778 | continuous analogue of `GenStochasticProcess`; `Γ t x` is the law at time `t` given `x` at `0` | ⏳ |
| `ISM.KernelProcess.IsDivisionEvent` | `Γ t = Δ t ∘ₖ Γ t'` with Markov `Δ t`, for all `t ≥ t'` | arXiv:2302.10778 | same interpretive choice as the finite version | ⏳ |
| `ISM.KernelProcess.IsDivisible` | every `t' ≥ 0` is a division event | arXiv:2302.10778 | | ⏳ |
| `ISM.KernelProcess.IsIndivisible` | not divisible | arXiv:2302.10778 | | ⏳ |
| `ISM.matrixKernel` | the kernel of a matrix on a finite space: from `j`, weight `A i j` on `i` | — | bridge; meaningful for nonnegative `A` | ⏳ |
| `ISM.kernelMatrix` | the matrix `κ j {i}` of a kernel on a finite space | — | bridge | ⏳ |
| `ISM.GenStochasticProcess.toKernel` | a finite process as a kernel process | — | | ⏳ |
| `ISM.KernelProcess.translation` | uniform motion `x ↦ x + v t` on `ℝ` | standard | deterministic example | ⏳ |
| `ISM.FermiConfig` | configurations of two identical fermions: unordered pairs of distinct sites | Leinaas–Myrheim (1977) | **Interpretive choice:** labels are not part of the configuration | ⏳ |
| `ISM.fermiWeight` | `\|Uᵢₖ Uⱼₗ − Uᵢₗ Uⱼₖ\|²` | standard (Slater determinant) | | ⏳ |
| `ISM.fermiMatrix` | two-fermion transition probabilities `{k, l} → {i, j}` | standard | | ⏳ |
| `ISM.sym2DiagEquiv` | auxiliary: sites ≃ doubly occupied pairs | — | auxiliary | ⏳ |
| `ISM.boseWeight` | `\|Uᵢₖ Uⱼₗ + Uᵢₗ Uⱼₖ\|² / ((1 + δᵢⱼ)(1 + δₖₗ))` | standard (permanent) | normalization of doubly occupied sites | ⏳ |
| `ISM.boseMatrix` | two-boson transition probabilities on `Sym2 n` | standard | | ⏳ |
| `ISM.fermiProcess` | the two-fermion process of a one-particle unitary family | — (this project) | | ⏳ |
| `ISM.boseProcess` | the two-boson process of a one-particle unitary family | — (this project) | | ⏳ |
| `StronglyContSemigroup` | a C₀ semigroup: bounded `T t` (`t ≥ 0`), `T 0 = 1`, `T (s + t) = T s * T t`, `T t x → x` as `t → 0` | Engel–Nagel (2000), ch. I | ForMathlib; time indexed by `ℝ≥0` | ⏳ |
| `StronglyContSemigroup.ofBounded` | `exp(t A)` for a bounded operator `A` | standard | needs a `ℚ`-algebra instance on the operators, taken as an argument | ⏳ |
| `StronglyContSemigroup.quot` | the difference quotient `(T h x − x) / h` | standard | auxiliary | ⏳ |
| `StronglyContSemigroup.generatorDomain` | the `x` whose difference quotients converge as `h → 0⁺` | Engel–Nagel (2000), ch. II | | ⏳ |
| `StronglyContSemigroup.generator` | the generator `A x = lim (T h x − x) / h`, as a `LinearPMap` | Engel–Nagel (2000), ch. II | value via `limUnder`; meaningful on the domain | ⏳ |
| `ISM.FermiConfigN` | configurations of `N` identical fermions: sets of `N` occupied sites | Leinaas–Myrheim (1977) | | ⏳ |
| `ISM.FermiConfigN.sites` | the occupied sites in increasing order | — | auxiliary; the order fixes the sign convention, which drops out of `\|det\|²` | ⏳ |
| `ISM.slaterMatrix` | `N`-fermion transition probabilities `\|det U[S, T]\|²` | standard (Slater determinant) | | ⏳ |
| `ISM.slaterProcess` | the `N`-fermion process of a one-particle unitary family | — (this project) | | ⏳ |
| `ISM.stabCard` | the number of permutations fixing a tuple of sites | — | equals `∏ᵢ mᵢ!` for occupation numbers `mᵢ` (not formalized) | ⏳ |
| `ISM.tupleSetoid` | tuples of sites up to permutation | — | | ⏳ |
| `ISM.BoseConfigN` | configurations of `N` identical bosons: tuples up to permutation (multisets of sites) | Leinaas–Myrheim (1977) | a quotient, not Mathlib's `Sym`; any representative may be used | ⏳ |
| `ISM.fiberCard` | auxiliary: number of `(q, π)` with `q.out ∘ π = r` | — | auxiliary | ⏳ |
| `ISM.boseMatrixN` | `N`-boson transition probabilities `\|perm U[q, p]\|² / (#Stab q · #Stab p)` | standard (permanents) | normalization by occupation factorials | ⏳ |
| `ISM.boseProcessN` | the `N`-boson process of a one-particle unitary family | — (this project) | | ⏳ |
| `StronglyContSemigroup.orbit` | the orbit `s ↦ T s x`, extended by `x` to `s < 0` | — | auxiliary, so that interval integrals over `ℝ` apply | ⏳ |
| `StronglyContSemigroup.integralOrbit` | `∫₀ᵗ T s x ds` | standard | Bochner integral; needs `NormedSpace ℝ E` compatible with `𝕜` | ⏳ |
| `StronglyContSemigroup.laplaceIntegrand` | `s ↦ e^{-l s} T s y` | standard | | ⏳ |
| `StronglyContSemigroup.resolvent` | the resolvent `R(l) y = ∫₀^∞ e^{-l s} T s y ds` (Laplace transform of the orbit) | Engel–Nagel (2000), ch. II | Bochner integral over `(0, ∞)`; meaningful above the growth bound | ⏳ |
| `StronglyContSemigroup.HilleYosidaData` | hypotheses of Hille–Yosida: `A` densely defined, `R l` a two-sided inverse of `l − A` on the domain with `‖R(l)ⁿ‖ ≤ M / lⁿ` for all `l > 0` and `n` (contractions: `M = 1`) | Hille (1948), Yosida (1948); Engel–Nagel (2000), ch. II | closedness of `A` is not assumed: it follows | ⏳ |
| `StronglyContSemigroup.HilleYosidaData.yosida` | the Yosida approximation `A_l = l² R(l) − l` | Yosida (1948) | bounded | ⏳ |
| `StronglyContSemigroup.HilleYosidaData.approx` | `T_l(t) = exp (t A_l)` | Yosida (1948) | needs a `ℚ`-algebra instance on the operators | ⏳ |
| `StronglyContSemigroup.HilleYosidaData.limFun` | `lim_{l → ∞} T_l(t) y` | Yosida (1948) | via `limUnder`; the limit exists (`exists_tendsto_approx`) | ⏳ |
| `StronglyContSemigroup.HilleYosidaData.limOp` | the limit operator `T(t)` | Yosida (1948) | | ⏳ |
| `StronglyContSemigroup.HilleYosidaData.semigroup` | the C₀ semigroup generated by `A` | Yosida (1948) | | ⏳ |
| `IsSelfAdjoint.subSmul` | the operator `l − c H` on the domain of `H` | standard | auxiliary | ⏳ |
| `IsSelfAdjoint.resolventAux` | the inverse of `l − c H` (self-adjoint `H`, purely imaginary `c ≠ 0`, `l > 0`), into `E` | standard | auxiliary | ⏳ |
| `IsSelfAdjoint.resolventSA` | the resolvent `(l − c H)⁻¹` as a bounded operator | standard | `0` for `l ≤ 0` (junk value) | ⏳ |
| `IsSelfAdjoint.hilleYosidaData` | for self-adjoint `H` and purely imaginary `c ≠ 0`, `c H` satisfies the Hille–Yosida hypotheses | Engel–Nagel (2000), ch. II | uses Mathlib's unbounded adjoint `LinearPMap.adjoint` and `IsSelfAdjoint` | ⏳ |
| `StronglyContSemigroup.starSemigroup` | the adjoints `(U t)*` of a unitary C₀ semigroup, as a C₀ semigroup | standard | | ⏳ |
| `HilbertBasis.map` | the image of a Hilbert basis under a linear isometric equivalence | standard | | ⏳ |
| `ContinuousLinearMap.traceIn` | `∑ ⟪b i, ρ (b i)⟫` in a Hilbert basis `b`, in `[0, ∞]` | von Neumann (1932) | meaningful for positive `ρ`; uses the real part | ⏳ |
| `ContinuousLinearMap.someHilbertBasis` | a chosen Hilbert basis of `E` | — | auxiliary (choice) | ⏳ |
| `ContinuousLinearMap.traceENN` | the trace of a positive operator, in `[0, ∞]` | standard | computed in `someHilbertBasis`; basis-independent for `ρ ≥ 0` (`traceIn_eq`) | ⏳ |
| `ContinuousLinearMap.IsDensityOperator` | a density operator: `0 ≤ ρ` and trace one | von Neumann (1932) | Hilbert space of any dimension | ⏳ |
| `ContinuousLinearMap.traceClass` | trace-class operators: the complex span of positive operators with finite trace | von Neumann (1932) | **definition chosen here**; equivalent to `tr √(T*T) < ∞` (`mem_traceClass_iff`) | ⏳ |
| `ContinuousLinearMap.trace` | `∑ ⟪b i, T (b i)⟫` in a chosen Hilbert basis | standard | meaningful for trace-class `T` | ⏳ |
| `ContinuousLinearMap.traceLM` | the trace as a linear functional on trace-class operators | standard | | ⏳ |
| `ISM.bornWeight` | `|⟪e i, V (e j)⟫|²` for a Hilbert basis `e` indexed by configurations | Barandes, arXiv:2302.10778 | Born weights; configurations may be countably infinite | ⏳ |
| `ISM.bornKernel` | the Markov kernel `j ↦ ∑ᵢ |⟪e i, V (e j)⟫|² δᵢ` | Barandes, arXiv:2302.10778 | countable discrete configuration space | ⏳ |
| `ISM.bornProcess` | the kernel process `Γ t = bornKernel e (U t)` of a unitary evolution with `U 0 = 1` | Barandes, arXiv:2302.10778 | negative times use `U 0`; continuum not covered | ⏳ |
| `StronglyContSemigroup.expShift` | the rescaled semigroup `e^{ω t} S t` | standard | | ⏳ |
| `ContinuousLinearMap.absOp` | the absolute value `|T| = √(T* T)` | standard | via Mathlib's `CFC.sqrt` | ⏳ |
| `ContinuousLinearMap.absRange` | the closure of the range of `|T|` | standard | auxiliary | ⏳ |
| `ContinuousLinearMap.toAbsRange` | `x ↦ |T| x` as a map into `absRange T` | — | auxiliary | ⏳ |
| `ContinuousLinearMap.polarW` | the isometry `|T| x ↦ T x` on `absRange T` | standard | extended by continuity | ⏳ |
| `ContinuousLinearMap.polarV` | the partial isometry of the polar decomposition `T = V |T|` | standard (e.g. Reed–Simon I, §VI.4) | zero on the orthogonal complement of `absRange T` | ⏳ |
| `ContinuousLinearMap.traceNorm` | the trace norm `‖T‖₁ = tr |T|` | standard (Reed–Simon I, §VI.6) | real-valued; meaningful for trace-class `T` | ⏳ |
| `IsSelfAdjoint.cayleyR` | `(1 - i H)⁻¹` for self-adjoint `H` | standard | via `resolventSA` | ⏳ |
| `IsSelfAdjoint.cayley` | the Cayley transform `U = (H - i)(H + i)⁻¹ = 1 - 2 (1 - i H)⁻¹` | von Neumann (1930) | | ⏳ |
| `Complex.invCayley` | the inverse Cayley map on the circle, `z ↦ -Im z / (1 - Re z)` (equals `i (1 + z)/(1 - z)` on the circle) | standard | real form, used on the unit circle only | ⏳ |
| `Complex.circleFun` | `f ∘ invCayley` on the circle, `0` at `1`, for `f ∈ C₀(ℝ, ℂ)` | von Neumann (1930) | | ⏳ |
| `Complex.resolventFun` | `x ↦ 1/(x + i)` as an element of `C₀(ℝ, ℂ)` | — | | ⏳ |
| `IsSelfAdjoint.fc` | the functional calculus `f(H) = g(U)` for `f ∈ C₀(ℝ, ℂ)` | von Neumann (1930) | via Mathlib's `cfc` for the Cayley transform | ⏳ |
| `CompactlySupportedContinuousMap.ofRealC₀` | a real compactly supported function as an element of `C₀(ℝ, ℂ)` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.spectralFunctional` | the positive functional `f ↦ Re ⟪x, f(H) x⟫` on `C_c(ℝ, ℝ)` | standard | | ⏳ |
| `IsSelfAdjoint.spectralMeasure` | the spectral measure `μₓ` of `H` at `x`, by Riesz–Markov–Kakutani | von Neumann (1930); Riesz–Markov–Kakutani | | ⏳ |
| `ZeroAtInftyContinuousMap.bcfMul` | the product of a bounded continuous function and a `C₀` function, in `C₀(ℝ, ℂ)` | — | auxiliary | ⏳ |
| `BoundedContinuousFunction.expI` | the bounded continuous function `x ↦ e^{itx}` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.rH` | the resolvent `r(H) = (H + i)⁻¹`, as `fc` of `x ↦ (x + i)⁻¹` | standard | | ⏳ |
| `IsSelfAdjoint.fb` | the bounded functional calculus `f(H)` for bounded continuous `f`, extended by continuity from `f(H) r(H) = (f r)(H)` | Reed–Simon (1980) §VIII | | ⏳ |
| `IsSelfAdjoint.expGroup` | the unitary group `t ↦ e^{itH}`, `t ≥ 0`, built by the bounded calculus | Stone (1932); Reed–Simon (1980) §VIII.4 | | ⏳ |
| `IsSelfAdjoint.qf` | the quadratic form `v ↦ ∫ φ dμ_v` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.bf` | the polarized form `(x, y) ↦ ∫ φ dμ_{x,y} = ¼ Σ c̄ ∫ φ dμ_{x + c y}` | standard | | ⏳ |
| `IsSelfAdjoint.IsBddMeas` | bounded measurable real functions on `ℝ` | — | | ⏳ |
| `IsSelfAdjoint.bfCLM` | `bf` as a bounded sesquilinear map | — | auxiliary | ⏳ |
| `IsSelfAdjoint.borel` | the Borel functional calculus `φ(H)` for bounded measurable real `φ`, by the Riesz representation of `bf` (`0` otherwise) | von Neumann (1930); Reed–Simon (1980) §VIII.3 | | ⏳ |
| `IsSelfAdjoint.spectralProj` | the spectral projection `E(A) = 1_A(H)` | von Neumann (1930) | the projection-valued measure of `H` | ⏳ |
| `IsSelfAdjoint.cutoff` | cutoffs `gₙ ∈ C_c(ℝ, ℝ)`, `0 ≤ gₙ ≤ 1`, `gₙ = 1` on `[-(n+1), n+1]` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.mulCutoff` | `f · gₙ` as an element of `C_c(ℝ, ℝ)` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.rDensity` | the density `|(t + i)⁻¹|²` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.sBCF` | the bounded continuous function `t ↦ t / (t + i)` | — | auxiliary | ⏳ |
| `IsSelfAdjoint.pCut` | `t ↦ (t + i) gₙ(t)` in `C₀(ℝ, ℂ)` | — | auxiliary | ⏳ |
| `ContinuousLinearMap.rankOne` | the rank-one operator `|y⟩⟨x| : z ↦ ⟪x, z⟫ y` | standard | | ⏳ |
| `ContinuousLinearMap.rankOneTC` | `|y⟩⟨x|` as an element of the trace class | — | auxiliary | ⏳ |
| `lp.mulFun` | pointwise multiplication of an `ℓ²` sequence by a unimodular sequence | — | auxiliary | ⏳ |
| `lp.mulUnimodular` | multiplication by a unimodular sequence as an isometric isomorphism of `ℓ²` | standard | | ⏳ |
| `HilbertBasis.diagIso` | the diagonal unitary `bᵢ ↦ cᵢ bᵢ` (`|cᵢ| = 1`) in a Hilbert basis | standard | | ⏳ |
| `HilbertBasis.phase` | the phases `e^{-i t λᵢ}` | — | auxiliary | ⏳ |
| `HilbertBasis.diagOp` | `e^{-i t Λ}` with `Λ bᵢ = λᵢ bᵢ`, for real time `t` | standard | | ⏳ |
| `HilbertBasis.diagGroup` | `t ↦ e^{-i t Λ}` as a strongly continuous unitary semigroup | standard | | ⏳ |
| `ISM.oscEnergy` | the oscillator energies `ω (n + ½)` | textbook | number representation | ⏳ |
| `ISM.bornMeasure` | the Born distribution `|ψ(x)|² dμ(x)` of `ψ ∈ L²(X, μ)` | Born rule | | ⏳ |
| `ISM.localBornKernel` | localized Born kernel: from `y`, distribution `|(V φ_y)(x)|² dμ(x)`, for a unitary `V` and continuous localized states `y ↦ φ_y` | this project | continuum version of Barandes' `Γ = |Θ|²`; `Γ(0)` is the spread of `φ_y` | ⏳ |
| `ISM.pointState` | the normalized point states `δₓ` in `L²` of counting measure | standard | | ⏳ |
| `gaussMoment` | the functions `xⁿ e^{-x²/2}` on `ℝ` | standard | | ⏳ |
| `gaussMomentLp` | `xⁿ e^{-x²/2}` as vectors of `L²(ℝ)` | standard | | ⏳ |
| `gaussianMoment` | the Gaussian moments `∫ xᵏ e^{-x²} dx` | standard | | ⏳ |
| `polyLp` | `p(x) e^{-x²/2}` as a vector of `L²(ℝ)`, linear in the polynomial `p` | standard | | ⏳ |
| `hermiteOp` | the Hermite operator `p ↦ ½ (-p'' + 2 X p' + p)` on polynomials | textbook | the oscillator conjugated by `e^{-x²/2}` (`oscDiff_gPoly`) | ⏳ |
| `gPoly` | the function `p(x) e^{-x²/2}` | standard | | ⏳ |
| `oscDiff` | the oscillator differential expression `-½ g'' + ½ x² g` | textbook | units: oscillator length `1`, energies in `ħω` | ⏳ |
| `hermiteBasis` | the Hermite functions: Gram–Schmidt of `xⁿ e^{-x²/2}`, a Hilbert basis of `L²(ℝ)` | textbook (e.g. Reed–Simon I) | equal to the usual Hermite functions up to the normalization convention; oscillator length `1` | ⏳ |

## Main theorems

| Declaration | Statement in words | Source | Notes | Status |
|---|---|---|---|---|
| `ISM.stochastic_period` | every unit-modulus characteristic root has order at most the number of states | spectral method of Wolf and Pérez-García (arXiv:0901.2542), applied here | reducible chains allowed | ⏳ |
| `ISM.root_of_samples` | two adjacent scalar samples force a characteristic root when they encode a geometric sequence | this project, ch. 13 | requires m+2 samples for dimension m | ⏳ |
| `ISM.Predictive.recurrence` | second-order scalar recurrence | this project, ch. 13 | centered readout | ⏳ |
| `ISM.Predictive.aperiodic` | the rational unit phase has no positive period | this project, ch. 13 | algebraic integer obstruction | ⏳ |
| `ISM.Predictive.recover_phase` | two centered samples give the complex power | this project, ch. 13 | a proof device | ⏳ |
| `ISM.Predictive.markov_bound` | K exact terminal probabilities require at least K−1 hidden Markov states | spectral method of Wolf and Pérez-García (arXiv:0901.2542), applied here | one homogeneous chain, fixed preparation and fixed real readout | ⏳ |
| `ISM.Predictive.no_finite_markov` | every m-state chain fails at some time from 0 through m+1 | this project, ch. 13 | no intermediate records | ⏳ |
| `ISM.Predictive.clock` | a cyclic counter with K states suffices for K samples when K is positive | this project, ch. 13 | K table entries, times zero through K−1 | ⏳ |
| `ISM.Predictive.positive_gap` | some positive maximum error is unavoidable on the first m+2 samples | this project, ch. 13 | fixed state space and bounded readout, no explicit rate | ⏳ |
| `ISM.Predictive.numerators_spec` | integer recursion gives both centered predictions | this project, ch. 13 | no fitted parameter | ⏳ |
| `ISM.Predictive.exact_signal` | recover the probability from the first numerator | this project, ch. 13 | before cancelling factors | ⏳ |
| `ISM.Predictive.storage` | bounds on the magnitudes in the integer update | this project, ch. 13 | ordinary binary representation | ⏳ |
| `ISM.Predictive.denominator` | every exact fraction for the probability needs a denominator divisible by 5^k | this project, ch. 13 | positive integer denominator | ⏳ |
| `ISM.Predictive.fraction` | a denominator of 5^k is attained | this project, ch. 13 | integer numerator | ⏳ |
| `ISM.Predictive.read_error` | linear propagation of calibration and step error | this project, ch. 13 | Euclidean norm | ⏳ |
| `ISM.Predictive.precision_budget` | absolute readout error through K is at most 2η + K u | this project, ch. 13 | coordinate error u per update and probability calibration error η | ⏳ |
| `ISM.Experiment.same_run` | equivalence survives every common control word | Littman, Sutton and Singh (2001), adapted here | closed under prepending | ⏳ |
| `ISM.Experiment.sufficient` | a stable summary preserving current readout predicts every word | Littman, Sutton and Singh (2001), adapted here | deterministic update | ⏳ |
| `ISM.Experiment.reduced_run` | running a word commutes with passage to classes | Littman, Sutton and Singh (2001), adapted here | no choice of representative needed | ⏳ |
| `ISM.Experiment.state_eq_iff` | class equality is agreement on all tests | Littman, Sutton and Singh (2001), adapted here | includes the empty word | ⏳ |
| `ISM.Experiment.necessary` | an exact predictor separates distinguishable classes | Littman, Sutton and Singh (2001), adapted here | no storage bound | ⏳ |
| `ISM.Predictive.prepare_tests` | the calibrated tests recover both probabilities | this project, ch. 13 | exact inputs | ⏳ |
| `ISM.Predictive.same_iff` | two tests determine all allowed record laws | this project, ch. 13 | fixed-axis qubit | ⏳ |
| `ISM.Predictive.forget_law` | discarding a basis result mixes the two future laws | this project, ch. 13 | all later control words | ⏳ |
| `ISM.Predictive.conditional` | conditioning gives the selected branch law | this project, ch. 13 | positive probability required | ⏳ |
| `ISM.Predictive.rational_turn` | the 3/5, 4/5 rotation has an exact inverse | this project, ch. 13 | real model | ⏳ |
| `ISM.Predictive.reversal` | equal present laws and opposite predictions | this project, ch. 13 | erasure removes the difference | ⏳ |
| `ISM.Predictive.no_present_rule` | the present law cannot predict the reference test | this project, ch. 13 | two witness preparations | ⏳ |
| `ISM.Predictive.one_test` | each single allowed word misses some distinguishable pair | this project, ch. 13 | whole disk and binary readout | ⏳ |
| `ISM.Predictive.reference_run` | the disk predictor matches the diagonal of the reference evolution | this project, ch. 13 | all finite control words | ⏳ |
| `ISM.Predictive.column_run` | agreement starting from a pure unitary column | this project, ch. 13 | fixed-axis rotations, resets and dephasing | ⏳ |
| `ISM.Predictive.same_field_iff` | adding resets and erasures preserves the fixed-field equivalence | this project, ch. 13 | compares every initial column | ⏳ |
| `ISM.Predictive.enlarged` | arbitrary unitary continuations can separate a previously equivalent pair | this project, ch. 13 | uses Quantum/Memory | ⏳ |
| `ISM.IsUnistochastic.mem_colStochastic` | every unistochastic matrix is stochastic | standard | | ⏳ |
| `ISM.hamiltonianEvolution_mem_unitaryGroup` | for Hermitian `H`, `exp(-itH)` is unitary | standard | | ⏳ |
| `ISM.hamiltonianEvolution_add` | the group law `U(s + t) = U(s) U(t)` | standard | | ⏳ |
| `ISM.Qubit.U_eq_hamiltonianEvolution` | the explicit qubit matrix `U t` equals `exp(-itσₓ)` | standard | | ⏳ |
| `ISM.GenStochasticProcess.isDivisionEvent_iff_divisionDefect_eq_zero` | for `t' ≥ 0`: division event iff division defect `0` | — (this project) | uses compactness of the stochastic matrices | ⏳ |
| `ISM.GenStochasticProcess.recordedAt_divisionDefect_le` | a record with overlaps at most `ε` gives a division defect at most `(N − 1) ε / 2` | — (this project) | **Original result**; tight for the qubit | ⏳ |
| `ISM.Qubit.decoheredProcess_divisionDefect` | the partially decohered qubit has division defect exactly `\|cos θ\| / 2` at `π/4` | — (this project) | | ⏳ |
| `ISM.Qubit.process_Γ` | for the qubit, `Γ(t) = [[cos²t, sin²t], [sin²t, cos²t]]` | — | | ⏳ |
| `ISM.Qubit.process_isIndivisible` | the qubit's process is indivisible | — | | ⏳ |
| `ISM.Qubit.isDivisionEvent_iff_exists_nat` | the qubit's division events are exactly the multiples of `π/2` | — | in particular no `t' ∈ (0, π/2)` is one, and `π/2` is one | ⏳ |
| `ISM.forall_mem_colStochastic_iff_exists_isUnitaryDilation` | **stochastic-quantum correspondence (finite dimensions)**: transition matrices are stochastic at all times iff at all times they are unitary marginals | arXiv:2309.03085 | **Weaker than it may sound:** the unitary `U(t)` is chosen independently at each `t`. It need not be continuous, satisfy `U(0) = 1`, or come from a Hamiltonian | ⏳ |
| `ISM.bornDensity_apply_self` | the diagonal of Barandes' density matrix is the stochastic distribution `Γ p` | arXiv:2302.10778 | | ⏳ |
| `ISM.bornDensity_isDensityMatrix` | Barandes' density matrix is a genuine density matrix | arXiv:2302.10778 | | ⏳ |
| `ISM.IsKrausFamily.krausTransition_mem_colStochastic` | every quantum channel induces a stochastic matrix | standard | | ⏳ |
| `ISM.krausTransition_classicalKraus` | every stochastic matrix is induced by a quantum channel | standard | | ⏳ |
| `ISM.exists_isIdealMeasurement` | every (non-degenerate) observable admits an ideal measurement interaction | von Neumann (1932) | | ⏳ |
| `ISM.IsIdealMeasurement.pointer_prob` | **Born rule from configurations:** pointer shows `a` with probability `‖⟨v a, ψ⟩‖²` | arXiv:2302.10778 | | ⏳ |
| `ISM.IsIdealMeasurement.prob_after_evolution` | the same, for a system that starts in configuration `j` and evolves by `U` | arXiv:2302.10778 | | ⏳ |
| `ISM.IsIdealMeasurement.collapse_apply` | **collapse, derived:** after evolve–measure–evolve, the amplitude for (system `i`, pointer `a`) is `(W v_a)ᵢ · ⟨v_a\|U\|j⟩` | arXiv:2302.10778 | | ⏳ |
| `ISM.IsIdealMeasurement.pointerMarginal_measuredEvolution` | measurement removes interference: `Γ_sys = \|W V\|² · \|Vᴴ U\|²` | arXiv:2302.10778 | | ⏳ |
| `ISM.GenStochasticProcess.measuredAt_isDivisionEvent` | **collapse as a division event:** measuring the configuration at `t₁` makes `t₁` a division event, for any unitary dynamics | arXiv:2302.10778 | only for measurements of the configuration (`V = 1`) | ⏳ |
| `ISM.IsRecording.envMarginal_recordedEvolution` | **decoherence formula:** `Γ i j = ∑ₖₗ W i k U k j · conj(W i l U l j) · ⟨φ_l, φ_k⟩` | Zurek (2003) | | ⏳ |
| `ISM.IsRecording.envMarginal_of_orthonormal` | perfect record ⇒ `Γ = \|W\|² · \|U\|²` (no interference) | Zurek (2003) | | ⏳ |
| `ISM.IsRecording.envMarginal_of_const` | no record ⇒ `Γ = \|W U\|²` (coherent evolution) | standard | | ⏳ |
| `ISM.GenStochasticProcess.recordedAt_isDivisionEvent` | **decoherence creates division events:** a perfect record at `t₁` makes `t₁` a division event, with no one reading it | arXiv:2302.10778 | | ⏳ |
| `ISM.Qubit.decoheredProcess_swap` | after a partial record with overlap `cos θ` at `π/4`, the probability of a swap at `π/2` is `(1 + cos θ)/2` | — | | ⏳ |
| `ISM.Qubit.decoheredProcess_isDivisionEvent_iff` | `π/4` is a division event iff the record is perfect (`cos θ = 0`) | — | | ⏳ |
| `ISM.GenStochasticProcess.ofUnitary_kronecker` | independent unitaries `U(t) ⊗ V(t)` give the product process | standard | | ⏳ |
| `ISM.GenStochasticProcess.prod_isDivisionEvent` | a time that divides two independent processes divides their product | — | | ⏳ |
| `ISM.envMarginal_one_kronecker_mul` | **no signalling:** a unitary on the second system does not change the first system's transition probabilities | Ghirardi–Rimini–Weber (1980); arXiv:2402.16935 | local *unitaries* only; local measurements are not yet covered | ⏳ |
| `ISM.aliceMarginal_bobLocal` | **no signalling for any local operation of Bob** (any unitary on his system and ancilla) | Ghirardi–Rimini–Weber (1980) | covers Bob's measurements with his own apparatus, ideal or not | ⏳ |
| `ISM.aliceMarginal_of_isIdealMeasurement` | no signalling for Bob's ideal measurements | Ghirardi–Rimini–Weber (1980) | | ⏳ |
| `ISM.BellPair.not_product` | after the Bell preparation the two qubits' joint distribution is not a product | standard | | ⏳ |
| `ISM.Circuit.process_nat` | at step k the transition matrix is the Born matrix of the first k gates | ch. 18 | all basis inputs | ⏳ |
| `ISM.Circuit.division_iff` | integer cut divides iff each later prefix factors through it | ch. 18 | discrete gate clock held between boundaries | ⏳ |
| `ISM.Circuit.flat_return_defect` | defect at step 1 equals 1 − 1/N after uniform mixing and inversion | ch. 18, finite Le Cam deficiency | nonempty finite alphabet, hold after step 2 | ⏳ |
| `ISM.DoubleHadamard.coherent` | two Hadamards restore every input | Nielsen–Chuang, ch. 1 | no record | ⏳ |
| `ISM.DoubleHadamard.not_division` | the first gate boundary is not a division event | ch. 18 | identical columns cannot yield identity | ⏳ |
| `ISM.DoubleHadamard.measured` | ideal recording makes the middle cut divide and leaves uniform outputs | ch. 10 and 18 | computational basis, pointer marginalized | ⏳ |
| `ISM.DoubleHadamard.layers_defect` | two parallel Hadamard layers have defect 1 − 2⁻ⁿ at the middle cut | ch. 18 | even though the layers cancel | ⏳ |
| `ISM.Plan.joint` | record and output probability equals squared branch amplitude | ch. 18 | basis input | ⏳ |
| `ISM.Plan.discard` | summing over records gives a stochastic matrix | ch. 18 | all leaves included | ⏳ |
| `ISM.DeutschJozsa.constant` | constant oracle returns zero string with certainty | Cleve et al. 1998 | phase query | ⏳ |
| `ISM.DeutschJozsa.balanced` | balanced oracle never returns zero string | Cleve et al. 1998 | zero sign sum | ⏳ |
| `ISM.Grover.marked` | total marked probability after k queries | Grover 1996 | normalized via division by register size | ⏳ |
| `ISM.Grover.cost` | single-target query upper bound | ch. 18 | first peak | ⏳ |
| `ISM.Grover.near_peak` | success at least one minus marked fraction | ch. 18 | angle in (0, π/2] | ⏳ |
| `ISM.Grover.recorded` | uniform mixture stays uniform | ch. 18 | unitary continuation without feedback | ⏳ |
| `ISM.Period.modPow_eq` | modular power computes the specified residue | ch. 18 | one square and at most one extra multiplication per bit | ⏳ |
| `ISM.Period.near_bin` | Fourier-bin probability lower bound | ch. 18 | accumulated drift at most π | ⏳ |
| `ISM.Period.recover` | continued fraction contains target denominator | Legendre via Mathlib | nearest bin and reduced denominator squared below register size | ⏳ |
| `ISM.Period.retries` | exponential failure bound | ch. 18 | assumes independent repetitions with a success guarantee | ⏳ |
| `ISM.Period.peaks` | exactly spaced Fourier peaks | Shor 1997 | period divides register size | ⏳ |
| `ISM.Period.aligned` | lower bound for one aligned frequency | ch. 18 | conditional on phase alignment | ⏳ |
| `ISM.Period.factor` | proper divisor from a square root of unity | Shor 1997 | excludes ±1 | ⏳ |
| `ISM.Simulation.readout` | column TV at most operator error | ch. 18 | unitary matrices | ⏳ |
| `ISM.Simulation.precision` | finite sum product formula readout guarantee | ch. 18 | counts exact term exponentials | ⏳ |
| `ISM.Hydrogen.exists_hydrogen_residual_bound` | lower bound on the residual for unit vectors | ch. 16 | excludes approximate energies below the ground state | ⏳ |
| `ISM.Circuit.place_apply` | matrix entries vanish between distinct spectator labels | ch. 18 | any basis split | ⏳ |
| `ISM.Circuit.permutation_mul` | unitaries of permutations compose in execution order | ch. 18 | first gate acts on the right | ⏳ |
| `ISM.Circuit.readout_stochastic` | the partial output law is column stochastic | ch. 8, 18 | fixed initial auxiliary state | ⏳ |
| `ISM.Circuit.readout_append` | interference correction to composition summed over hidden outputs | ch. 6, 18 | two blocks of unitary gates | ⏳ |
| `ISM.Circuit.readout_exact_iff` | composition at one visible entry iff summed interference vanishes | ch. 18 | compose full tables before hiding outputs | ⏳ |
| `ISM.CircuitGates.HZH` | Hadamard conjugates Z to X | Nielsen–Chuang ch. 4 | amplitude identity | ⏳ |
| `ISM.CircuitGates.phase_prefix` | uniform probabilities immediately after the phase | ch. 18 | both inputs | ⏳ |
| `ISM.CircuitGates.phase_readout` | return probability (1 + cos θ)/2 | ch. 18 | input zero | ⏳ |
| `ISM.CircuitGates.phase_recorded` | uniform outputs after an intervening ideal record | ch. 10, 18 | pointer discarded | ⏳ |
| `ISM.BellCircuit.prepare_eq` | the gate list realizes BellPair.prep | ch. 11, 18 | all columns | ⏳ |
| `ISM.BellCircuit.output` | the two bits agree in both bases | ch. 11, 18 | input 00 | ⏳ |
| `ISM.BellCircuit.recorded` | after recording, only the rotated joint readout becomes uniform | ch. 10, 11, 18 | ideal computational-basis record | ⏳ |
| `ISM.BellCircuit.first_bit` | the control alone is fair | ch. 18 | target ignored | ⏳ |
| `ISM.BellCircuit.first_bit_recorded` | the control alone stays fair with a record | ch. 18 | target and pointer ignored | ⏳ |
| `ISM.BellPair.coherent` | without a division event, the qubits still agree after local Hadamards on both | Nielsen–Chuang | | ⏳ |
| `ISM.BellPair.decohered_of_isRecording` | a perfect record right after the preparation makes the same local Hadamards give the uniform distribution | arXiv:2302.10778 §3.9 | | ⏳ |
| `ISM.LHVModel.abs_chsh_corr_le_two` | **CHSH inequality:** every local hidden-variable model has `\|S\| ≤ 2` | CHSH (1969) | | ⏳ |
| `ISM.expect_chsh_le` | **Tsirelson's bound:** `⟨C⟩ ≤ 2√2 ‖ψ‖²` for `±1` observables with Alice's commuting with Bob's | Cirel'son (1980) | quantum side; not yet stated for stochastic correlations directly | ⏳ |
| `ISM.abs_chsh_stochCorr_le` | **Tsirelson for transition probabilities:** any unitary preparation, local unitaries and `±1` outcomes give `\|S\| ≤ 2√2` | Cirel'son (1980), restated by us | | ⏳ |
| `ISM.pointerJoint_eq` | with local ideal apparatuses, the pointers' joint distribution is `\|((Vᴴ ⊗ Wᴴ) Θ)_{(a,b), j}\|²` | ours | | ⏳ |
| `ISM.abs_chsh_pointerCorr_le` | **Tsirelson for local apparatuses:** the pointers' CHSH value is at most `2√2` | Cirel'son (1980), restated by us | | ⏳ |
| `ISM.BellPair.chsh_pointerCorr` | the Bell pair measured with local ideal apparatuses reaches `2√2` | standard content; apparatus version ours | | ⏳ |
| `ISM.BellPair.corr_eq` | the Bell-pair correlation is `cos 2(a - b)` | standard | | ⏳ |
| `ISM.BellPair.chsh_bellCorr` | the Bell pair reaches `S = 2√2` | standard | | ⏳ |
| `ISM.BellPair.lhv_corr_ne_bellCorr` | no local hidden-variable model reproduces the Bell-pair correlations | Bell (1964); CHSH (1969) | | ⏳ |
| `ISM.Qubit.measuredProcess_isDivisionEvent` | measuring the qubit at `π/4` makes `π/4` a division event (compare `not_isDivisionEvent_pi_div_four`) | — | | ⏳ |
| `ISM.realify_mem_orthogonalGroup` | the realification of a unitary is real orthogonal | standard | | ⏳ |
| `ISM.commute_complexStructure_iff` | a real matrix on `n × Bool` commutes with `J` iff it is a realified complex matrix | standard | | ⏳ |
| `ISM.ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator` | **trading ℂ for a hidden bit:** `Γᵢⱼ(t) = ∑ₐ exp(tA)₍ᵢ,ₐ₎₍ⱼ,ᵦ₎²`, the marginal over the bit of a real orthogonal one-parameter group, for either initial bit `b` | Stueckelberg (1960); arXiv:2507.21192 §4.2 | `A` is antisymmetric and commutes with `J` | ⏳ |
| `ISM.isUnitaryDilation_exp_realGenerator` | the same as a unitary dilation with environment `Bool` and a *real* dilating matrix | arXiv:2507.21192 §4.2 | compare `forall_mem_colStochastic_iff_exists_isUnitaryDilation`, where `U(t)` is not a group | ⏳ |
| `ISM.ofHamiltonian_Γ_eq_sq_exp_of_gauge` | if `Hᵢⱼ = d̄ᵢ (i Sᵢⱼ) dⱼ` with `S` real and `\|dᵢ\| = 1`, then `Γᵢⱼ(t) = (exp(tS))ᵢⱼ²`, with no hidden bit | — (this project) | **Elementary**; the gauge freedom of edge phases is standard in chiral quantum walks (arXiv:1208.4049). A sufficient condition only; necessity is open | ⏳ |
| `ISM.Qubit.process_Γ_eq_sq_exp` | the qubit under `σₓ` is realized by the real rotation `exp(tS)` on its two configurations | — (this project) | uses the gauge `d = (1, i)`, which takes `σₓ` to `σ_y` | ⏳ |
| `ISM.isOrthostochastic_of_gauge` | a gauge-imaginary Hamiltonian has orthostochastic `Γ(t)` at every time | — (this project) | elementary | ⏳ |
| `ISM.not_isOrthostochastic_uniform_three` | the uniform `3 × 3` matrix is not orthostochastic (no real Hadamard matrix of order 3) | standard (arXiv:math/0402325) | | ⏳ |
| `ISM.Triangle.process_Γ` | for the triangle, `Γᵢᵢ(t) = (5 + 4 cos 3t)/9` and `Γᵢⱼ(t) = (2 − 2 cos 3t)/9` | standard | | ⏳ |
| `ISM.Triangle.process_Γ_two_pi_div_nine` | the triangle mixes uniformly at `t = 2π/9` | Ahmadi et al., arXiv:quant-ph/0209106 | | ⏳ |
| `ISM.Triangle.not_exists_orthogonal_realization` | **the triangle needs the hidden bit:** no real orthogonal family on its three configurations has `Γ(t)` as squared entries | — (this project) | ingredients known; the reading is ours. Says nothing about real realizations of dimension between `3` and `6` | ⏳ |
| `ISM.Triangle.not_exists_gauge_imaginary` | the real triangle Hamiltonian is not gauge-equivalent to a purely imaginary matrix | — | proved from the stochastic side | ⏳ |
| `ISM.isBornRep_sqrt` | every stochastic matrix has the Born representation `Θ = √Γ` | arXiv:2309.03085 | a Born representation need not be unitary | ⏳ |
| `ISM.not_isUnistochastic_nonUnistochastic` | not every stochastic matrix is unistochastic | standard (arXiv:math/0402325) | | ⏳ |
| `ISM.exists_isUnitaryDilation_self` | an environment of size `n` (total dimension `N²`) always suffices for a unitary dilation | arXiv:2608.04354, eqs. 42–43, 50, crediting Gopalkrishnan | optimal in the worst case for a fixed initial environment | ⏳ |
| `ISM.IsUnitaryDilation.row_sum_le_card` | each row sum of Γ is at most the environment size | unitary row normalization | fixed initial environment | ⏳ |
| `ISM.IsUnitaryDilation.card_le_of_reset` | a deterministic reset requires at least as many environment configurations as inputs | row sum bound | unrestricted column-stochastic matrices, not just bistochastic ones | ⏳ |
| `ISM.isUnistochastic_iff_exists_isUnitaryDilation_unit` | no environment is needed iff `Γ` is unistochastic | standard | | ⏳ |
| `ISM.GenStochasticProcess.ofUnitary_Γ_eq_add_interference` | for a unitary process, `Γ(t) = \|U(t) U(t')†\|² Γ(t') + interference` | standard algebra; arXiv:2302.10778 | | ⏳ |
| `ISM.GenStochasticProcess.ofUnitary_isDivisionEvent_of_interference_eq_zero` | no interference after `t'` makes `t'` a division event | — | | ⏳ |
| `ISM.Qubit.interference_pi_div_four` | the qubit's interference term from `π/4` to `π/2` is `-1/2` | — | | ⏳ |
| `ISM.zero_or_one_of_mul_eq_one` | a stochastic matrix with a non-negative inverse has only `0`/`1` entries | arXiv:2507.21192 §2.2, footnote 7 | | ⏳ |
| `ISM.exists_tendsto_hamiltonianEvolution_one` | **recurrence:** `exp(-iTH)` comes arbitrarily close to `1` at arbitrarily late times | standard | | ⏳ |
| `ISM.GenStochasticProcess.ofHamiltonian_isDivisionEvent_iff` | **division events of a Hamiltonian process are permutations:** `t' ≥ 0` divides iff `Γ(t')` has only `0`/`1` entries | — (this project) | makes precise arXiv:2507.21192 §2.2; compare arXiv:2405.05794. Depends on our `IsDivisionEvent` (one `Δ` for all `t ≥ t'`) | ⏳ |
| `ISM.GenStochasticProcess.ofHamiltonian_isDivisible_iff` | a Hamiltonian process is divisible iff `Γ(t) = 1` for all `t ≥ 0` | — (this project) | | ⏳ |
| `ISM.GenStochasticProcess.ofHamiltonian_isIndivisible_iff` | **every nontrivial Hamiltonian process is indivisible** | — (this project) | | ⏳ |
| `ISM.GenStochasticProcess.isDivisionEvent_iff_forall_until` | for `t' ≥ 0`: division event iff it divides up to every horizon | — (this project) | | ⏳ |
| `ISM.GenStochasticProcess.isDivisible_iff_forall_until` | divisible iff divisible on every finite window | — (this project) | | ⏳ |
| `ISM.exists_isDivisibleUntil_ofHamiltonian` | **divisible at first:** if every off-diagonal `Hᵢⱼ ≠ 0`, the process is divisible on some `[0, T]`, `T > 0` | — (this project) | no lower bound on `T` is given | ⏳ |
| `ISM.divisible_at_first_and_indivisible` | with at least two configurations the same process is indivisible over all times | — (this project) | | ⏳ |
| `ISM.exists_isDivisibleUntil_of_balance` | positive two-step balance at every missing transition gives a divisible window | — (this project) | not found in arXiv:2405.05794 or arXiv:2505.08785 in a short search; no priority claim | ⏳ |
| `ISM.not_isDivisibleUntil_of_balance` | negative balance at one missing transition excludes every window `[0, T]`, `T > 0` | — (this project) | same search; balance zero is undecided | ⏳ |
| `ISM.twoStepBalance_neg_of_unique` | with a single intermediate site the balance is negative | — (this project) | | ⏳ |
| `ISM.Qubit.isDivisionEventUntil_iff_le` | for `0 < t' < π/2`, the qubit's `t'` divides up to `T` iff `T ≤ max t' (π/2 - t')` | arXiv:2505.08785 §V.3, eqs. 59–60, in substance | the formal statement and proof are ours | ⏳ |
| `ISM.Qubit.isDivisibleUntil_iff` | the qubit is divisible on `[0, T]` iff `T ≤ π/4` | arXiv:2505.08785 §V.3, in substance | | ⏳ |
| `ISM.ThreePath.not_isDivisibleUntil` | the three-site path is not divisible on any window | — (this project) | direct proof from the explicit `Γ` | ⏳ |
| `ISM.almostComplete_five` | five sites with one missing link are divisible at first | — (this project) | balance `9 - 6 = 3` | ⏳ |
| `ISM.Triangle.isDivisionEvent_iff` | the triangle's division events are the `t' ≥ 0` with `cos 3t' = 1` | — | | ⏳ |
| `ISM.rotDilation_mem_orthogonalGroup` | `rotDilation Γ` is orthogonal for stochastic `Γ` | — (this project) | | ⏳ |
| `ISM.rotDilation_marginal` | its system marginal, environment ready, is `Γ` | — (this project) | | ⏳ |
| `ISM.GenStochasticProcess.exists_continuous_isUnitaryDilation` | **strengthened correspondence:** a process continuous in `t` is the marginal of a *continuous* unitary family with `U(0) = 1` | arXiv:2309.03085 (footnote 13 for `U(0) = 1`); continuity ours | continuity of `Γ` is a hypothesis; holds for every Hamiltonian process (`continuous_dilation_ofHamiltonian`). The family is not a group | ⏳ |
| `ISM.GenStochasticProcess.exists_isUnistochasticProcess_isSubsystem` | **stochastic-quantum theorem, Barandes' wording:** every process is a subsystem of a unistochastic process | arXiv:2309.03085 §4.1, eq. 69 | applies to every process, divisible or not; environment `Option n` | ⏳ |
| `ISM.sum_mul_mulVec_eq_trace` | expectation values are traces, `⟨A(t)⟩ = tr(A ρ(t))` | arXiv:2302.10778, eq. 18 | | ⏳ |
| `ISM.IsIdealMeasurement.pointer_expect` | the expected pointer reading of an ideal measurement in basis `V` is `⟨ψ, V diag(c) V† ψ⟩` | standard; arXiv:2302.10778 §4.1 | | ⏳ |
| `ISM.Qubit.not_commute_σy_σz` | with `U(π/4)† σ_z U(π/4) = σ_y`: the same configuration variable at two times gives noncommuting operators | standard | | ⏳ |
| `ISM.Qubit.reversedProcess_spec` | two qubit runs with the same `Γ(t)` for `t ≤ π/4` and the same evolution `W(t)` after `π/4` have different `Γ(π/2)` (swap vs. identity) | arXiv:2302.10778 (indivisibility); example ours | `Γ` up to `t₁` plus the full later dynamics does not fix `Γ` afterwards | ⏳ |
| `ISM.Qubit.not_exists_law` | **no autonomous law for `Γ`:** no `F` with `\|BA\|² = F(B, \|A\|²)` for all `2 × 2` unitaries `A`, `B` | — (this project) | elementary; we know no reference stating it in this form. Stated for `Fin 2`; `ISM.not_exists_law` covers every space | ⏳ |
| `ISM.not_exists_law` | no autonomous law for `Γ` on any configuration space with at least two elements | — (this project) | embeds the qubit example in two configurations | ⏳ |
| `ISM.forall_normSq_mul_eq_iff` | **what `Γ` must remember:** `\|BA\|² = \|BA'\|²` for every unitary `B` iff `A' = A D`, `D` diagonal of phases | standard mathematics; the reading is ours | `A = Θ(t₁)`, `B` = any later evolution. The future dynamics is arbitrary; for one fixed `B` less memory may suffice (open) | ⏳ |
| `ISM.forall_normSq_mul_eq_iff_bornDensity` | the same, in terms of states: the minimal memory is the density matrices `ρⱼ = Θ eⱼ eⱼᴴ Θᴴ` conditioned on each initial configuration | standard (tomography of pure states); arXiv:2302.10778 for `bornDensity` | given the moduli, `k − 1` relative phases suffice for a column with `k` nonzero entries | ⏳ |
| `ISM.Qubit.forall_normSq_U_mul_eq_iff` | **memory for a fixed future (field `σₓ`):** same `\|U(t)A\|²` for all `t` iff same `\|A\|²` and same `Im(ā₀ a₁)` (`= ⟨σ_y⟩_ρⱼ / 2`) in each column | — (this project) | `t` ranges over all of `ℝ`; `A`, `A'` need not be unitary | ⏳ |
| `ISM.Qubit.exists_same_future_not_phase` | for the field `σₓ`, strictly less memory is needed than for an arbitrary future | — (this project) | the two unitaries differ in the sign of `⟨σₓ⟩`, which is conserved | ⏳ |
| `ISM.forall_normSq_mul_eq_iff_futureObservables` | for a fixed set `S` of later evolutions, `A` and `A'` give the same `|U A|²` for all `U ∈ S` iff each `ρⱼ`, `ρ'ⱼ` agree on every observable in `futureObservables S` | — (this project); linearity of the Born rule | the minimal memory for a fixed future | ⏳ |
| `ISM.trace_mul_eq_zero_of_commute` | an observable that commutes with every evolution in `S` and has zero diagonal is orthogonal to all of `futureObservables S` | — (this project) | conserved off-diagonal directions are invisible to the future | ⏳ |
| `ISM.Qubit.trace_mul_σx_eq_zero` | under the field `σₓ`, `σₓ` itself is invisible to the future | — (this project) | why the sign of `⟨σₓ⟩` is not needed | ⏳ |
| `ISM.Triangle.trace_mul_eq_zero_iff` | for the triangle, the directions invisible to the whole future are exactly the span of the cyclic shift and its inverse (Hermitian: the energy and the circulation) | — (this project) | `futureObservables` has complex dimension 7 of 9 | ⏳ |
| `ISM.Triangle.forall_normSq_mul_eq_iff` | two Born representations have the same future under the triangle iff each pair of conditioned states differs by `p C + q Cᵀ` | — (this project) | memory beyond `Γ`: 4 of the 6 off-diagonal real numbers of each `ρⱼ` | ⏳ |
| `ISM.forall_trace_mul_eq_zero_iff_bohrComponent` | `X` is invisible to the whole future of `H` iff every Bohr component of `X` has zero diagonal | — (this project); standard Bohr-frequency decomposition | exactly what a Hamiltonian future can see | ⏳ |
| `ISM.exists_invisible_not_commute` | for `H = diag(0, 1)`, a coherence is invisible to the future although it is not conserved | — (this project) | invisible ≠ conserved with zero diagonal in general | ⏳ |
| `ISM.normSq_hamiltonianEvolution_apply` | Bohr expansion of the transition probabilities: `\|U(t)ᵢⱼ\|² = ∑ₐ_b Vᵢₐ V̄ⱼₐ Vⱼ_b V̄ᵢ_b e^{-it(λₐ-λ_b)}` for any `H = V diag(λ) V†`, `V` unitary | standard | the spectral decomposition is a hypothesis, not Mathlib's choice | ⏳ |
| `ISM.normSq_hamiltonianEvolution_neg_map_conj` | `-H̄` has the same transition probabilities as `H` (reversing time and energy) | standard | plain `H̄` gives `Γ(-t)` instead | ⏳ |
| `ISM.forall_normSq_hamiltonianEvolution_eq_iff` | **what Γ(t) fixes:** for `H` with nondegenerate Bohr frequencies and eigenvectors with no zero entry, on ≥ 3 configurations, and `H'` with the levels of `H` shifted by `c`, same `\|U(t)ᵢⱼ\|²` at every `t` iff `H' = D H D† + c` | — (this project); gauge invariance standard (Zimborás et al. 2013), identification problem classic (Le Bris et al. 2007; Burgarth–Yuasa 2012) | the levels are a hypothesis: from 6 levels on, the Bohr frequencies alone do not fix them (homometric sets) | ⏳ |
| `ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_reflect` | same, with the levels reflected (`λ' = c - λ`): iff `H' = c - D H̄ D†` | — (this project) | | ⏳ |
| `ISM.exists_equiv_levels_of_frequencies` | **differences in general position fix the levels:** if the differences `λₐ − λ_b` (`a ≠ b`) are distinct, three of them add up to zero only around a triangle `a → b → c → a`, and every difference of `λ'` is one of `λ` (≥ 3 indices), then `λ' ∘ s = λ + c` or `λ' ∘ s = c − λ` | turnpike problem; Piccard (1939), Bloom, J. Combin. Theory A 22, 378 (1977), Bekir–Golomb, IEEE Trans. Inf. Theory 53, 2864 (2007) | elementary special case of Piccard's theorem, proof ours; both conditions hold when the levels form a `B₃` set | ⏳ |
| `ISM.exists_sub_eq_sub_of_normSq_eq` | if `H` has nondegenerate Bohr frequencies and eigenvectors with no zero entry, every difference of levels of an `H'` with the same `Γ(t)` is one of `H` | — (this project) | uses Dedekind's lemma and a count of ordered pairs | ⏳ |
| `ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels` | **Γ(t) fixes a generic Hamiltonian, levels included:** for `H` with eigenvectors with no zero entry, ≥ 3 configurations, and levels in general position (distinct differences, zero-sum triples only around triangles), any Hermitian `H'` has the same `\|U(t)ᵢⱼ\|²` at every `t` iff `H' = D H D† + c` or `H' = c − D H̄ D†` | — (this project); levels step from Piccard's theorem (Bekir–Golomb 2007) | removes the hypothesis on the levels of `H'`; Bloom's homometric rulers fail the triangle condition, and remain open | ⏳ |
| `ISM.RulerQutrit.forall_normSq_hamiltonianEvolution_eq_iff` | for the three-level example (levels `0, 1, 4`), any Hermitian `H'` with the same `Γ(t)` is `D H D† + c` or `c − D H̄ D†` | — (this project) | shows the hypotheses are satisfiable | ⏳ |
| `ISM.forall_trace_mul_eq_zero_iff_commute_of_generic` | with nondegenerate Bohr frequencies and eigenvectors overlapping pairwise on some configuration, `X` is invisible to the whole future of `H` iff it commutes with `H` and has zero diagonal | — (this project) | when the sufficient criterion `trace_mul_eq_zero_of_commute` is also necessary | ⏳ |
| `ISM.eq_zero_of_forall_trace_mul_eq_zero_of_generic` | for a generic `H` (nondegenerate Bohr frequencies, eigenvectors overlapping pairwise on some configuration, `det \|V\|² ≠ 0`), only `0` is invisible to the whole future | — (this project); the question is observability / stroboscopic tomography (Jamiołkowski 1983) | the three conditions are explicit hypotheses, stated on Mathlib's `eigenvectorUnitary` | ⏳ |
| `ISM.forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic` | **a generic Hamiltonian future needs the full memory:** same future under `H` iff same future under every unitary | — (this project) | same conditioned projectors as for an arbitrary future | ⏳ |
| `ISM.TiltedQubit.forall_normSq_hamiltonianEvolution_mul_eq_iff` | a qubit with `H₀₁ ≠ 0` and `H₀₀ ≠ H₁₁` (tilted field) needs the full memory: same future iff column phases | — (this project) | contrast: the transverse field `σₓ` hides `⟨σₓ⟩` (`Examples/QubitMemory`) | ⏳ |
| `ISM.exists_eq_exp_of_continuous` | a continuous one-parameter group of complex matrices is `e^{tA}` | von Neumann (1929) | finite dimensions; proof via `∫₀^δ Θ` invertible | ⏳ |
| `ISM.exists_isHermitian_eq_hamiltonianEvolution` | **the Schrödinger equation from a continuous group:** a continuous one-parameter group of unitary matrices is `e^{-itH}` with `H` Hermitian | classical; Stone (1932) in infinite dimensions | the physical premise is time homogeneity of the Born representation | ⏳ |
| `ISM.exists_isHermitian_forall_normSq_eq_Γ` | a process whose Born representation is a continuous one-parameter unitary group is the process of a Hermitian `H` | — (this project) | answers "what selects Γ(t)" in this reading; why time homogeneity is open (Stage III) | ⏳ |
| `MeasureTheory.fourier_toLp_eq_of_integrable` | the `L²` Fourier transform of `f ∈ L¹ ∩ L²` with `𝓕 f ∈ L²` is the Fourier integral `𝓕 f` | standard (Plancherel) | in `ForMathlib/`; via tempered distributions | ⏳ |
| `ISM.FreeGaussian.freeGroup_gaussLp` | the free evolution of a Gaussian: `e^{-itH₀} e^{-πβx²} = β^{-1/2} B^{-1/2} e^{-πx²/B}`, `B = 1/β + 2πit`, with `H₀ = -½ d²/dx²` | textbook | Mathlib's Fourier convention `e^{-2πixξ}` | ⏳ |
| `ISM.FreeGaussian.tendsto_bornMeasure_freeGroup_gaussState` | **no sharp Born representation on ℝ:** for the free particle at `t > 0`, the Born probability of every set of finite length from the Gaussian state at `0` tends to `0` as its width tends to `0` | — (this project); free spreading is textbook | mass escapes to infinity, so no Markov kernel is the limit | ⏳ |
| `ISM.monoidHom_perm_eq_one_or_sign` | a multiplicative map from the permutations to `ℂ` is trivial or the sign | standard | | ⏳ |
| `ISM.exchange_symmetric_or_antisymmetric` | **bosons or fermions:** a nonzero wavefunction on ordered tuples whose relabelings act by phases (one phase per permutation) is symmetric or antisymmetric | textbook; Leinaas–Myrheim (1977) for why relabelings act through `Sₙ` in `d ≥ 3` | the topological half (fundamental group of the configuration space) is not formalized | ⏳ |
| `Matrix.PosSemidef.exists_eq_conjTranspose_mul_self` | a positive semidefinite matrix is `Xᴴ X` | standard | in `ForMathlib/` | ⏳ |
| `ISM.measKraus_isKrausFamily` | the Kraus operators of any measurement interaction form a Kraus family | standard | | ⏳ |
| `ISM.pointer_prob_eq` | **Born rule for any measurement:** pointer reads `b` with probability `⟨ψ, K_bᴴ K_b ψ⟩` | standard; arXiv:2302.10778 | | ⏳ |
| `ISM.exists_measKraus_eq` | every Kraus family is realized by a measurement interaction | Stinespring (1955) | | ⏳ |
| `ISM.exists_measurement_of_isPOVM` | **every POVM is realized by pointer configurations** | Naimark (1940) | pointer has as many configurations as outcomes | ⏳ |
| `ISM.projector_isKrausFamily` | spectral projectors of a degenerate observable form a Kraus family (Lüders measurement) | Lüders (1951) | | ⏳ |
| `ISM.sum_norm_sq_projector_mulVec` | **Born rule for degenerate observables:** `‖P_b ψ‖² = ∑_{a : f a = b} \|⟨v_a, ψ⟩\|²` | standard | | ⏳ |
| `ISM.twoMeasurements_apply` | two measurements in sequence: amplitude `(K₂_c W K₁_b U)ᵢⱼ` | Wigner (1963) | | ⏳ |
| `ISM.twoMeasurements_projector_eq_zero` | a Lüders measurement repeated at once never gives a different outcome | von Neumann (1932); Lüders (1951) | | ⏳ |
| `ISM.isDivisionTime_of_rankOne` | a measurement with rank-one Kraus operators makes its time a division time of system ⊗ pointer | — (this project) | does not hold in general for degenerate (Lüders) measurements | ⏳ |
| `ISM.IsIdealMeasurement.isDivisionTime` | **an ideal measurement in any basis creates a division event** for system ⊗ pointer | arXiv:2302.10778 (claim); proof ours | extends `measuredAt_isDivisionEvent` (`V = 1`, system alone) | ⏳ |
| `ISM.GenStochasticProcess.recordedAt_divisionDefect_le_pow` | **accumulating records:** `M` fragments with overlaps `≤ ε` give division defect `≤ (N − 1) εᴹ / 2` | Joos–Zeh (1985) for the overlap product; bound ours | | ⏳ |
| `ISM.GenStochasticProcess.ofUnitary_divisionDefect_le_of_interference` | small interference (`∑ᵢ \|Iᵢⱼ\| ≤ 2δ` for all `t ≥ t'`, `j`) gives division defect `≤ δ` | — (this project) | the interference matrix is `qCor` of arXiv:2512.18105, eq. 20 | ⏳ |
| `ISM.GenStochasticProcess.isDivisionEvent_toKernel_iff` | **on a finite space, kernel division events are matrix division events** | — (this project) | justifies the kernel definitions | ⏳ |
| `ISM.KernelProcess.translation_isDivisible` | uniform motion on `ℝ` is divisible | — | | ⏳ |
| `ISM.fermiMatrix_mem_colStochastic` | the two-fermion matrix of a unitary is stochastic | — (this project) | | ⏳ |
| `ISM.boseMatrix_mem_colStochastic` | the two-boson matrix of a unitary is stochastic | — (this project) | | ⏳ |
| `StronglyContSemigroup.exists_norm_le_exp` | `‖T t‖ ≤ M e^{ω t}` | Engel–Nagel (2000), ch. I | | ⏳ |
| `StronglyContSemigroup.continuous_apply` | `t ↦ T t x` is continuous | Engel–Nagel (2000), ch. I | | ⏳ |
| `StronglyContSemigroup.ofBounded_generator` | the generator of `exp(t A)` is `A`, on the whole space | standard | | ⏳ |
| `StronglyContSemigroup.inner_generator_add_inner_generator` | **the generator of isometries is skew-symmetric**, so `H = iA` is symmetric | Stone (1932), easy half | | ⏳ |
| `ISM.slaterMatrix_mem_colStochastic` | **`N` fermions under any unitary: the Slater matrix is stochastic** | — (this project) | proved without Cauchy–Binet | ⏳ |
| `ISM.boseMatrixN_mem_colStochastic` | **`N` bosons under any unitary: the permanent matrix is stochastic** | — (this project) | orbit counting over ordered tuples | ⏳ |
| `StronglyContSemigroup.dense_generator_domain` | **the domain of the generator is dense** | Engel–Nagel (2000), ch. II | | ⏳ |
| `StronglyContSemigroup.isClosed_generator` | **the generator is a closed operator** | Engel–Nagel (2000), ch. II | | ⏳ |
| `StronglyContSemigroup.bijective_sub_generator` | **Hille–Yosida, necessary half:** above the growth bound, `l − A` is a bijection from the domain onto `E` | Hille (1948), Yosida (1948); Engel–Nagel (2000), ch. II | bound in `norm_resolvent_le` | ⏳ |
| `StronglyContSemigroup.norm_resolvent_le` | the resolvent bound `‖R(l) y‖ ≤ M ‖y‖ / (l − ω)` | Engel–Nagel (2000), ch. II | | ⏳ |
| `StronglyContSemigroup.exists_generator_eq` | **Hille–Yosida, generation half:** under `HilleYosidaData A`, some C₀ semigroup with `‖T t‖ ≤ M` has generator exactly `A` | Hille (1948), Yosida (1948); Engel–Nagel (2000), ch. II, Thm. 3.8 | Yosida's proof with the power bounds, no renorming | ⏳ |
| `StronglyContSemigroup.mul_eq_one_of_generator_neg` | contraction semigroups with opposite generators are inverse: `S t * T t = 1` | standard | via a product rule for right derivatives | ⏳ |
| `StronglyContSemigroup.exists_unitary_of_isSelfAdjoint` | **Stone's theorem, hard half:** a self-adjoint `H` generates a C₀ semigroup of unitaries `U t` whose generator is `−i H` | Stone (1932); Engel–Nagel (2000), ch. II | time `t ≥ 0`; `U(−t) = U(t)*` gives the group | ⏳ |
| `StronglyContSemigroup.exists_isSelfAdjoint_of_unitary` | **Stone's theorem, converse:** the generator of a C₀ semigroup of unitaries is `−i H` with `H` self-adjoint | Stone (1932); Engel–Nagel (2000), ch. II | | ⏳ |
| `ContinuousLinearMap.traceIn_eq` | the trace of a positive operator does not depend on the Hilbert basis | standard | via `√ρ` and Parseval | ⏳ |
| `ContinuousLinearMap.IsDensityOperator.hasSum_re_inner` | **Born rule** for density operators: in any Hilbert basis, `⟪b i, ρ (b i)⟫` are probabilities | Born (1926), von Neumann (1932) | | ⏳ |
| `ContinuousLinearMap.IsDensityOperator.conj_unitary` | unitary channels `ρ ↦ U ρ U*` preserve density operators | standard | general channels not yet | ⏳ |
| `ContinuousLinearMap.IsDensityOperator.kraus` | channels with finitely many Kraus operators (`∑ Kᵢ* Kᵢ = 1`) preserve density operators | Kraus (1971) | infinitely many Kraus operators not yet | ⏳ |
| `ContinuousLinearMap.IsDensityOperator.kraus_hasSum` | channels with countably many Kraus operators (`∑ ‖Kᵢ v‖² = ‖v‖²`, `σ = ∑ Kᵢ ρ Kᵢ*` strongly) preserve density operators | Kraus (1971) | sums converge pointwise (strong topology) | ⏳ |
| `ContinuousLinearMap.hasSum_trace` | for trace-class `T` the diagonal sum converges in every Hilbert basis to `trace T` | standard | basis independence | ⏳ |
| `ContinuousLinearMap.IsDensityOperator.mem_traceClass` | density operators are trace class with trace one | standard | | ⏳ |
| `ISM.tsum_bornWeight_col` | for unitary `V`, every column of Born weights sums to one | standard (Parseval) | | ⏳ |
| `ISM.tsum_bornWeight_row` | for unitary `V`, every row of Born weights sums to one (doubly stochastic) | standard | | ⏳ |
| `ISM.bornProcess_apply` | `Γ t j {i} = |⟪e i, U t (e j)⟫|²` | Barandes, arXiv:2302.10778 | the Born representation on countable spaces | ⏳ |
| `StronglyContSemigroup.generator_expShift` | the generator of `e^{ω t} S t` is `B + ω` on the same domain | standard | | ⏳ |
| `StronglyContSemigroup.exists_generator_eq_add` | **Hille–Yosida, general growth bound**: `B + ω` generates a C₀ semigroup with `‖T t‖ ≤ M e^{ω t}` | Hille (1948), Yosida (1948); Engel–Nagel (2000), ch. II, Thm. 3.8 | `B` satisfies `HilleYosidaData` with constant `M` | ⏳ |
| `ContinuousLinearMap.polarV_comp_absOp` | **polar decomposition** `T = V |T|` | standard | | ⏳ |
| `ContinuousLinearMap.adjoint_polarV_comp` | `V* T = |T|` | standard | | ⏳ |
| `ContinuousLinearMap.mem_traceClass_iff` | **the two definitions of trace class agree**: `T ∈ traceClass ↔ tr |T| < ∞` | Reed–Simon I, §VI.6 | ties `traceClass` to the textbook definition | ⏳ |
| `ContinuousLinearMap.tsum_norm_inner_le_traceENN_absOp` | `∑ |⟪eᵢ, W S eᵢ⟫| ≤ tr |S|` for every contraction `W` | standard | key bound | ⏳ |
| `ContinuousLinearMap.traceNorm_add_le` | triangle inequality for the trace norm | standard | | ⏳ |
| `ContinuousLinearMap.traceNorm_smul` | `‖c T‖₁ = |c| ‖T‖₁` | standard | | ⏳ |
| `ContinuousLinearMap.eq_zero_of_traceNorm_eq_zero` | `‖T‖₁ = 0 → T = 0` for trace-class `T` | standard | | ⏳ |
| `ContinuousLinearMap.norm_trace_le` | `|tr T| ≤ ‖T‖₁` | standard | | ⏳ |
| `ContinuousLinearMap.mul_mem_traceClass` | trace class is a left ideal: `A T` trace class with `‖A T‖₁ ≤ ‖A‖ ‖T‖₁` | standard | | ⏳ |
| `ContinuousLinearMap.norm_trace_mul_le` | `|tr (A T)| ≤ ‖A‖ ‖T‖₁` | standard | | ⏳ |
| `ContinuousLinearMap.IsDensityOperator.norm_trace_mul_le` | expectation values: `|tr (A ρ)| ≤ ‖A‖` for a density operator `ρ` | von Neumann (1932) | | ⏳ |
| `IsSelfAdjoint.cayley_mem_unitary` | the Cayley transform of a self-adjoint operator is unitary | von Neumann (1930) | | ⏳ |
| `IsSelfAdjoint.eq_zero_of_cayley_apply_eq` | `1` is not an eigenvalue of the Cayley transform | von Neumann (1930) | | ⏳ |
| `IsSelfAdjoint.cayley_inverse` | `H ((1 - U) y) = i (1 + U) y` | von Neumann (1930) | `U` determines `H` | ⏳ |
| `IsSelfAdjoint.exists_eq_sub_cayley` | the domain of `H` is the range of `1 - U` | von Neumann (1930) | | ⏳ |
| `Complex.continuousOn_circleFun` | `circleFun f` is continuous on the unit circle | standard | uses that `f` vanishes at infinity | ⏳ |
| `IsSelfAdjoint.fc_mul` | `(f g)(H) = f(H) g(H)` (with `fc_add`, `fc_smul`, `fc_star`: a `*`-homomorphism) | standard | | ⏳ |
| `IsSelfAdjoint.norm_fc_le` | `‖f(H)‖ ≤ ‖f‖∞` | standard | | ⏳ |
| `IsSelfAdjoint.fc_resolvent_spec` | for `f(x) = 1/(x + i)`, `f(H) = (H + i)⁻¹` | standard | ties the calculus to `H` | ⏳ |
| `IsSelfAdjoint.fc_nonneg` | `f ≥ 0 → f(H) ≥ 0` | standard | | ⏳ |
| `IsSelfAdjoint.inner_fc_eq_integral` | **spectral theorem, measure form**: `⟪x, f(H) x⟫ = ∫ f dμₓ` for `f ∈ C_c(ℝ, ℝ)` | von Neumann (1930) | | ⏳ |
| `IsSelfAdjoint.spectralMeasure_univ_le` | `μₓ(ℝ) ≤ ‖x‖²` | standard | so `μₓ` is finite | ⏳ |
| `IsSelfAdjoint.norm_fb_le` | `‖f(H)‖ ≤ ‖f‖∞` | standard | | ⏳ |
| `IsSelfAdjoint.fb_mul` / `fb_star` / `fb_toBCF` | the bounded calculus is multiplicative, `*`-preserving, and extends the `C₀` calculus | standard | | ⏳ |
| `StronglyContSemigroup.mul_eq_one_of_generator_neg_of_core` | if `S` is a contraction semigroup whose generator is `-T.generator` on a dense `T`-invariant core, then `S t * T t = 1` | — | product rule on a core | ⏳ |
| `IsSelfAdjoint.tendsto_quot_expGroup` | the generator of `e^{itH}` is `i H` on the core `r(H)² E` | standard | | ⏳ |
| `IsSelfAdjoint.eq_fb_expI_of_generator` | **`e^{-itH}` is the functional calculus**: any contraction semigroup generated by `-i H` is `t ↦ f(H)` with `f(x) = e^{-itx}` | Stone (1932); Reed–Simon (1980) §VIII.4 | also gives uniqueness of the group | ⏳ |
| `IsSelfAdjoint.exists_generator_eq_fb` | Stone's unitary group generated by `-i H` equals `e^{-itH}` from the functional calculus | Stone (1932) | | ⏳ |
| `MeasureTheory.sum_integral_mul_eq_zero_of_cc` | a real combination of finite measures on `ℝ` with bounded measurable densities that kills `C_c` kills all bounded measurable functions | Riesz–Markov–Kakutani uniqueness | | ⏳ |
| `IsSelfAdjoint.inner_borel_self` | **spectral theorem, Borel form**: `⟪x, φ(H) x⟫ = ∫ φ dμₓ` | von Neumann (1930) | | ⏳ |
| `IsSelfAdjoint.borel_cc` | the Borel calculus extends the continuous one | standard | | ⏳ |
| `IsSelfAdjoint.borel_mul` | `(φ ψ)(H) = φ(H) ψ(H)` | standard | | ⏳ |
| `IsSelfAdjoint.borel_nonneg` / `isSelfAdjoint_borel` | `φ ≥ 0 → φ(H) ≥ 0`; `φ(H)` is self-adjoint | standard | | ⏳ |
| `IsSelfAdjoint.spectralMeasure_univ` | `μₓ(ℝ) = ‖x‖²` | standard | for unit `x`, `μₓ` is a probability measure (`isProbabilityMeasure_spectralMeasure`) | ⏳ |
| `IsSelfAdjoint.isStarProjection_spectralProj` | `E(A)` is an orthogonal projection | standard | | ⏳ |
| `IsSelfAdjoint.spectralProj_inter` / `spectralProj_univ` / `spectralProj_empty` | `E(A ∩ B) = E(A) E(B)`, `E(ℝ) = 1`, `E(∅) = 0` | standard | | ⏳ |
| `IsSelfAdjoint.inner_spectralProj_self` | **Born rule for a continuous observable**: `⟪x, E(A) x⟫ = μₓ(A)`, the probability that the value lies in `A` | von Neumann (1930) | | ⏳ |
| `IsSelfAdjoint.inner_fb_eq_integral` | `⟪x, f(H) x⟫ = ∫ f dμₓ` for complex bounded continuous `f` | standard | | ⏳ |
| `IsSelfAdjoint.spectralMeasure_rH` | `μ_{r(H) y} = |r|² μ_y` with `r(t) = (t + i)⁻¹` | standard | | ⏳ |
| `IsSelfAdjoint.norm_map_sq_eq_integral` | for `x ∈ dom H`: `t²` is `μₓ`-integrable and `‖H x‖² = ∫ t² dμₓ` | von Neumann (1930) | `H = ∫ λ dE(λ)`, domain | ⏳ |
| `IsSelfAdjoint.mem_domain_of_integrable` | `∫ t² dμₓ < ∞ → x ∈ dom H` | von Neumann (1930) | converse | ⏳ |
| `IsSelfAdjoint.inner_map_eq_integral` | **mean energy**: `⟪x, H x⟫ = ∫ t dμₓ` for `x ∈ dom H` | von Neumann (1930) | | ⏳ |
| `ContinuousLinearMap.norm_le_traceNorm` | `‖T‖ ≤ ‖T‖₁` for trace-class `T` | standard | | ⏳ |
| `ContinuousLinearMap.traceENN_absOp_le_of_tendsto` | lower semicontinuity of `tr |·|` under operator-norm limits | standard | | ⏳ |
| `ContinuousLinearMap.exists_tendsto_traceNorm` | **the trace class is complete**: a trace-norm Cauchy sequence converges in trace norm to a trace-class operator | Reed–Simon (1980) §VI.6 | | ⏳ |
| `ContinuousLinearMap.traceNorm_rankOne_le` | `‖|y⟩⟨x|‖₁ ≤ ‖x‖ ‖y‖`, and `tr (A |y⟩⟨x|) = ⟪x, A y⟫` (`trace_mul_rankOne`) | standard | | ⏳ |
| `ContinuousLinearMap.traceENN_absOp_le_of_weak` | lower semicontinuity of `tr |·|` under weak operator convergence | standard | | ⏳ |
| `ContinuousLinearMap.exists_finiteRank_traceENN_absOp_sub_le` | finite-rank operators are dense in the trace class | Reed–Simon (1980) §VI.6 | | ⏳ |
| `ContinuousLinearMap.exists_eq_trace_mul` | **dual of the trace class**: a linear `φ` with `|φ T| ≤ C ‖T‖₁` is `T ↦ tr (A T)` with `‖A‖ ≤ C` | Schatten–von Neumann; Reed–Simon (1980) Thm VI.26 | observables as the dual of states | ⏳ |
| `ContinuousLinearMap.norm_le_of_norm_trace_mul_le` | `|tr (A T)| ≤ C ‖T‖₁` for all `T` implies `‖A‖ ≤ C` (the pairing is isometric) | standard | | ⏳ |
| `ContinuousLinearMap.eq_of_trace_mul_eq` | `T ↦ tr (A T)` determines `A` | standard | | ⏳ |
| `StronglyContSemigroup.norm_pow_le_of_norm_le_inv` | `‖R‖ ≤ 1/l → ‖Rⁿ‖ ≤ 1/lⁿ`: the contraction case of the Hille–Yosida power bounds | standard | | ⏳ |
| `HilbertBasis.exists_isSelfAdjoint_diag` | for real `λᵢ` there is a self-adjoint `Λ` with `Λ bᵢ = λᵢ bᵢ`, generating `e^{-i t Λ}` | standard | via Stone's theorem (converse), no adjoint computed by hand | ⏳ |
| `ISM.exists_oscillator` | **harmonic oscillator** (number representation): a self-adjoint `H` with `H eₙ = ω (n + ½) eₙ` generating `e^{-i t H}` | textbook | position representation: `exists_oscillator_position` | ⏳ |
| `ISM.oscillator_period` | `e^{-i (2π/ω) H} = -1` | textbook | | ⏳ |
| `ISM.oscillator_bornKernel_periodic` | in every countable configuration basis the oscillator's Born kernels satisfy `Γ(t + 2π/ω) = Γ(t)` | this project | elementary consequence of `oscillator_period` | ⏳ |
| `ISM.oscillator_bornKernel_period` | `Γ(2π/ω)` is the identity kernel in every basis | this project | | ⏳ |
| `ISM.bornKernel_diagOp_self` | in the energy basis the Born process is trivial (`Γ(t) = id`) | Barandes (2023) | stationary states | ⏳ |
| `StronglyContSemigroup.norm_resolvent_iterate_le` | **Hille–Yosida, necessary half for all powers**: `‖T t‖ ≤ M e^{ω t}` and `l > ω` give `‖R(l)ⁿ y‖ ≤ M ‖y‖ / (l − ω)ⁿ` | Hille (1948), Yosida (1948); Engel–Nagel (2000), ch. II, Thm. 3.8 | `R(l)ⁿ` is the iterate of the Laplace-transform resolvent | ⏳ |
| `ISM.isMarkovKernel_localBornKernel` | for unitary `V` and unit `φ_y` the localized Born kernel is a Markov kernel | this project | | ⏳ |
| `ISM.localBornKernel_pointState_singleton` | with exact point states on a countable space it gives the Born weights `|⟪δₓ, V δ_y⟫|²` | this project | consistency with `bornKernel` | ⏳ |
| `ISM.localBornKernel_pointState_one` | ... and the identity kernel for `V = 1` | this project | | ⏳ |
| `ISM.localBornKernel_ne_id` | if `μ` has no atoms the localized Born kernel is never the identity: no exact localization on a continuum | this project | | ⏳ |
| `ae_eq_zero_of_integral_mul_exp_eq_zero'` | Fourier uniqueness: an integrable `g` on `ℝ` with vanishing Fourier transform is `0` a.e. | standard | deduced from uniqueness of characteristic functions | ⏳ |
| `ae_eq_zero_of_moments` | an `F ∈ L²(ℝ)` orthogonal to every `xⁿ e^{-x²/2}` vanishes a.e. | standard (Reed–Simon I) | the analytic core of the completeness of Hermite functions | ⏳ |
| `linearIndependent_gaussMomentLp` | the `xⁿ e^{-x²/2}` are linearly independent in `L²(ℝ)` | standard | | ⏳ |
| `span_hermiteBasis_Iic` | the first `n + 1` Hermite functions span the `p(x) e^{-x²/2}` with `deg p ≤ n` | standard | | ⏳ |
| `ISM.exists_oscillator_position` | **harmonic oscillator on `L²(ℝ)`**: a self-adjoint `H` with `H hₙ = ω (n + ½) hₙ` for the Hermite functions | textbook | identified with the differential operator in `exists_oscillator_position_oscDiff` | ⏳ |
| `oscDiff_gPoly` | on `p(x) e^{-x²/2}` the oscillator acts as `hermiteOp` on `p` | standard | pointwise derivatives | ⏳ |
| `inner_polyLp_hermiteOp` | `hermiteOp` is symmetric for the Gaussian inner product | standard | via the moment recursion `2 M(k+2) = (k+1) M(k)` | ⏳ |
| `hermiteBasis_eigenfunction` | **the Hermite functions are eigenfunctions of the oscillator**: `hₙ = q(x) e^{-x²/2}` a.e. with `-½ g'' + ½ x² g = (n + ½) g` | textbook | | ⏳ |
| `ISM.exists_oscillator_position_oscDiff` | **the position-space oscillator is the differential operator**: every `p(x) e^{-x²/2}` is in the domain of `H`, `H g = ω (-½ g'' + ½ x² g)` there, and these functions are a core (`H` is the closure) | textbook | | ⏳ |
| `LinearPMap.isSelfAdjoint_of_surjective` | **basic criterion**: densely defined, symmetric, `μ ∓ i T` onto for some `μ > 0` ⇒ self-adjoint | Reed–Simon I, Thm. VIII.3 | | ⏳ |
| `LinearPMap.isSelfAdjoint_add` | **Kato–Rellich**: `A` self-adjoint, `B` symmetric, `dom A ⊆ dom B`, `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` with `a < 1` ⇒ `A + B` self-adjoint | Kato (1951); Reed–Simon II, Thm. X.12 | | ⏳ |
| `MeasureTheory.Lp.mulBdd` | multiplication by a bounded measurable function, as a bounded operator on `L²(μ)` | standard | | ⏳ |
| `MeasureTheory.phaseMul` | the unitary phase `ψ ↦ e^{-i t f} ψ` on `L²(μ)` for real measurable `f` | standard | | ⏳ |
| `MeasureTheory.phaseGroup` | the strongly continuous unitary group `t ↦ e^{-i t f}` | Reed–Simon I, §VIII.3 | | ⏳ |
| `MeasureTheory.exists_isSelfAdjoint_mul` | multiplication by a real measurable `f` on `{ψ \| f ψ ∈ L²}` is self-adjoint | Reed–Simon I, Prop. 1 of §VIII.3 | | ⏳ |
| `StronglyContSemigroup.conj` | the semigroup `W⁻¹ T(t) W` conjugated by an isomorphism `W` | standard | | ⏳ |
| `MeasureTheory.kineticSymbol` | the symbol `2π² ‖ξ‖²` of `-½Δ` for the Fourier convention `e^{-2πi⟪x,ξ⟫}` (units `ħ = m = 1`) | Mathlib `SchwartzMap.laplacian_eq_fourierMultiplierCLM` | | ⏳ |
| `MeasureTheory.fourierL2` | the Fourier–Plancherel transform on `L²(V)` as a continuous linear equivalence | Mathlib `Lp.fourierTransformₗᵢ` | | ⏳ |
| `MeasureTheory.freeGroup` | the free evolution `e^{-it(-½Δ)}`: the phase group of the kinetic symbol conjugated by the Fourier transform | Reed–Simon II, §IX.7 | | ⏳ |
| `MeasureTheory.exists_freeHamiltonian_laplacian` | **the free Hamiltonian**: a self-adjoint operator on `L²(V)` with domain `{ψ \| ‖ξ‖² ψ̂ ∈ L²}` that equals `-½Δ` on Schwartz functions | Reed–Simon II, §IX.7 | | ⏳ |
| `MeasureTheory.Lp.fourierInv_ae_eq_integral` | on `L¹ ∩ L²` the `L²` inverse Fourier transform is the Fourier integral | standard | | ⏳ |
| `MeasureTheory.exists_schwartz_tendsto_freeHamiltonian` | Schwartz functions are a core for the free Hamiltonian `-½Δ` | Reed–Simon II, §IX.7 | | ⏳ |
| `MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add` | **Kato's theorem**: in dimension `≤ 3`, `-½Δ + W` is self-adjoint on the domain of `-½Δ` for real `W ∈ L² + L^∞`, with Schwartz functions as a core | Kato (1951); Reed–Simon II, Thm. X.15 | | ⏳ |
| `ISM.exists_hydrogen` | **the hydrogen atom** `-½Δ - κ/r` on `L²(ℝ³)` (atomic units, `κ = Z`) is self-adjoint on the domain of `-½Δ` | Kato (1951); Reed–Simon II, Thm. X.15 | | ⏳ |
| `ISM.isMarkovKernel_hydrogen_localBornKernel` | the localized Born process of hydrogen is a Markov kernel on `ℝ³` at every time | original to this project (built on Barandes' Born-rule dictionary) | | ⏳ |
| `ISM.Hydrogen.sr` | the smoothed radius `√(‖x‖² + ε²)` | proof device | | ⏳ |
| `ISM.Hydrogen.scale` | pullback f(sx) in L² | Teschl Thm. 10.3 | unnormalized for s positive, zero otherwise | ⏳ |
| `ISM.Hydrogen.Model` | free and Coulomb operators with Fourier domain and Schwartz core | ch. 16 | existence from the Kato construction | ⏳ |
| `ISM.Hydrogen.Model.W` | positive Coulomb multiplier for positive coupling | ch. 16 | free minus full Hamiltonian | ⏳ |
| `ISM.Hydrogen.Model.shift` | H minus real energy on the original domain | ch. 16 | unbounded operator | ⏳ |
| `ISM.Hydrogen.Shell` | angular labels at level n | Teschl §10.3 | orientation index shifted by ℓ | ⏳ |
| `ISM.Hydrogen.Radial.coeff` | generalized Laguerre coefficients | McCoy–Caprio §II | constant term one | ⏳ |
| `ISM.Hydrogen.Radial.series` | degree k radial polynomial over the rationals | ch. 16 | argument 2ar | ⏳ |
| `ISM.Hydrogen.Model.Sturmians` | fixed-scale test family with dual, action and totality | ch. 16 | realized by Coulomb.sturmians | ⏳ |
| `ISM.Hydrogen.Model.Sturmians.coefficients` | dual coordinates in a resonant shell | ch. 16 | restricted to eigenvectors | ⏳ |
| `ISM.Hydrogen.model_nonempty` | the model hypotheses are realized | Kato, ch. 16 | no Sturmian hypothesis | ⏳ |
| `ISM.Hydrogen.Model.virial` | twice eigenenergy times norm squared equals mean potential | Teschl Thm. 10.3 | finite dilations and core | ⏳ |
| `ISM.Hydrogen.Model.eigenvalue_neg` | all eigenvalues strictly negative | Teschl Thm. 10.3 | attractive coupling | ⏳ |
| `ISM.Hydrogen.Model.continuous_spectrum` | H−E injective with dense proper range for every E ≥ 0 | ch. 16 | includes zero, no claim of absolute continuity | ⏳ |
| `ISM.Hydrogen.Model.bohr` | all Bohr levels have nontrivial kernel | ch. 16 | one explicit eigenvector per level | ⏳ |
| `ISM.Hydrogen.Model.negative_spectrum` | negative spectral points are eigenvalues | ch. 16 | closed graph embedding and Coulomb decay | ⏳ |
| `ISM.Hydrogen.Model.finite_multiplicity` | negative eigenspaces finite dimensional | ch. 16 | unconditional on test families | ⏳ |
| `ISM.Hydrogen.Model.finite_below` | finitely many spectral points below each negative cutoff | ch. 16 | accumulation only possible at zero | ⏳ |
| `ISM.Hydrogen.card_shell` | the angular label count is n² | ch. 16 | excludes spin | ⏳ |
| `ISM.Hydrogen.Radial.equation` | generalized Laguerre differential equation | ch. 16 | polynomial identity | ⏳ |
| `ISM.Hydrogen.Model.Sturmians.coefficients_bijective` | resonant coefficients parametrize the full eigenspace | ch. 16 | conditional on a test family | ⏳ |
| `ISM.Hydrogen.Model.classification` | exact real spectrum and n² multiplicity | ch. 16 | reduction used by Model.spectrum | ⏳ |
| `ISM.Hydrogen.Coulomb.Fun3` | complex functions of three real coordinates | ch. 16 §5 | pointwise representatives | ⏳ |
| `ISM.Hydrogen.Coulomb.R` | Euclidean radius r | ch. 16 §5 | real value embedded in ℂ | ⏳ |
| `ISM.Hydrogen.Coulomb.X` | Cartesian coordinate | ch. 16 §5 | index in Fin 3 | ⏳ |
| `ISM.Hydrogen.Coulomb.Term` | Cartesian monomial with zero or one radial factor | ch. 16 §5 | homogeneous degree includes r | ⏳ |
| `ISM.Hydrogen.Coulomb.layer` | forms of degree k | ch. 16 §5 | complex linear span of terms | ⏳ |
| `ISM.Hydrogen.Coulomb.low` | all degrees strictly below k | ch. 16 §5 | algebraic sum | ⏳ |
| `ISM.Hydrogen.Coulomb.poly` | evaluate a complex polynomial on real triples | ch. 16 §5 | injective by polynomial uniqueness | ⏳ |
| `ISM.Hydrogen.Coulomb.mon` | pure Cartesian monomial | ch. 16 §5 | multi-index | ⏳ |
| `ISM.Hydrogen.Coulomb.plain` | homogeneous Cartesian polynomials | ch. 16 §5 | excludes an extra radial factor | ⏳ |
| `ISM.Hydrogen.Coulomb.layer_dim` | degree k has dimension (k+1)² | ch. 16 §5 | parity separates the two summands | ⏳ |
| `ISM.Hydrogen.Coulomb.slow` | continuous functions dominated by every positive exponential | ch. 16 §5 | constants may depend on the rate | ⏳ |
| `ISM.Hydrogen.Coulomb.D` | multiply by exp(−ar)/r | ch. 16 §5 | value at zero immaterial in L² | ⏳ |
| `ISM.Hydrogen.Coulomb.pairing` | bilinear integral of D against an L² function | ch. 16 §5 | linear extension outside slow, used only on slow | ⏳ |
| `ISM.Hydrogen.Coulomb.br` | dual pairing on Schwartz tests | ch. 16 §5 | bilinear | ⏳ |
| `ISM.Hydrogen.Coulomb.G` | ordinary exponential pairing | ch. 16 §5 | br applied to r times the form | ⏳ |
| `ISM.Hydrogen.Coulomb.coord` | coordinate as a continuous real-linear map | ch. 16 §5 | complex codomain | ⏳ |
| `ISM.Hydrogen.Coulomb.times` | coordinate multiplication on Schwartz functions | ch. 16 §5 | used for weak product rules | ⏳ |
| `ISM.Hydrogen.Coulomb.L` | weak action of T + a²/2 | ch. 16 §5 | T acts on the Schwartz argument | ⏳ |
| `ISM.Hydrogen.Coulomb.reachable` | lower terms solvable at a specified diagonal entry | ch. 16 §5 | only lower degrees allowed as preimages | ⏳ |
| `ISM.Hydrogen.Coulomb.triangular` | leading coefficient a(k+1) in the dual pairing | ch. 16 §5 | lower-degree remainder | ⏳ |
| `ISM.Hydrogen.Coulomb.lift_exists` | linear correction of every leading form | ch. 16 §5 | weak equation at fixed scale | ⏳ |
| `ISM.Hydrogen.Coulomb.root` | square root of the radius | ch. 16 §5 | real nonnegative branch | ⏳ |
| `ISM.Hydrogen.Coulomb.weight` | multiply by exp(−ar)/√r in L² | ch. 16 §5 | injective on continuous slow forms | ⏳ |
| `ISM.Hydrogen.Coulomb.normalized` | weighted orthonormal basis of the corrected degree | ch. 16 §5 | shell indices need not diagonalize angular momentum | ⏳ |
| `ISM.Hydrogen.Coulomb.test` | physical test exp(−ar) times conjugate form | ch. 16 §5 | conjugation converts bilinear pairing to inner product | ⏳ |
| `ISM.Hydrogen.Coulomb.dual` | conjugated D in L² | ch. 16 §5 | test divided by radius almost everywhere | ⏳ |
| `ISM.Hydrogen.Coulomb.domain_eq` | operator identity on the original hydrogen domain | ch. 16 §5 | via self-adjointness and the Schwartz core | ⏳ |
| `ISM.Hydrogen.Coulomb.phase` | imaginary Fourier exponent | ch. 16 §5 | frequency absorbs 2π | ⏳ |
| `ISM.Hydrogen.Coulomb.propagate` | shift all moments by a short frequency step | ch. 16 §5 | step length strictly less than a | ⏳ |
| `ISM.Hydrogen.Coulomb.moment_unique` | vanishing Cartesian moments of exp(−ar) f imply f = 0 | ch. 16 §5 | Fourier uniqueness in L² | ⏳ |
| `ISM.Hydrogen.Coulomb.complete_family` | both tests and duals total in ordinary L² | ch. 16 §5 | one fixed scale, dual equals test divided by radius almost everywhere | ⏳ |
| `ISM.Hydrogen.Coulomb.orthogonal_shells` | unequal shells orthogonal with weight 1/r | McCoy–Caprio §II | uses the dual identity | ⏳ |
| `ISM.Hydrogen.Coulomb.sturmians` | existence of a total fixed-scale family | ch. 16 §5 | every positive scale, any real coupling | ⏳ |
| `ISM.Hydrogen.Model.spectrum` | exact spectrum and n² spatial multiplicity | ch. 16 §5 | κ positive, real shifts, no additional spectral or Sturmian hypothesis | ⏳ |
| `ISM.Hydrogen.gsε` | the smoothed ground state `e^{-κ√(‖x‖² + ε²)}` | proof device | | ⏳ |
| `ISM.Hydrogen.gsG` | the radial factor `-κ gε / s` of `∇gε = gsG · x` | proof device | | ⏳ |
| `ISM.Hydrogen.dgs` | the line derivative `∂ᵥ gε` | proof device | | ⏳ |
| `ISM.Hydrogen.ddgs` | the second line derivative `∂ᵥ ∂ᵥ gε` | proof device | | ⏳ |
| `ISM.Hydrogen.lapGs` | the Laplacian of `gε` | proof device | | ⏳ |
| `ISM.Hydrogen.gs` | the hydrogen ground state `e^{-κ‖x‖}` (unnormalized; `κ = Z`, atomic units) | standard | | ⏳ |
| `ISM.Hydrogen.lapG` | the pointwise Laplacian `e^{-κr}(κ² - (d - 1)κ/r)` away from the origin | standard | | ⏳ |
| `ISM.Hydrogen.integral_gs_mul_laplacian` | Green's identity `∫ e^{-κr} Δχ = ∫ e^{-κr}(κ² - (d - 1)κ/r) χ` for Schwartz `χ`, `d ≥ 2` | standard | | ⏳ |
| `ISM.Hydrogen.zL` | `x₀ + c x₁` as a real-linear map `ℝ³ → ℂ` (for `c = ±i`, `x ± iy`) | proof device | | ⏳ |
| `ISM.Hydrogen.zmul` | `(x₀ + c x₁)ᵏ χ` as a Schwartz function | proof device | | ⏳ |
| `ISM.Hydrogen.dbar` | `∂₀ + c ∂₁` on Schwartz functions (Cauchy–Riemann for `c = i`) | proof device | | ⏳ |
| `ISM.Hydrogen.gsD` | `κ e^{-κr} ⟪x, v⟫ / r`, minus the line derivative of `e^{-κr}` (`0` at the origin) | proof device | | ⏳ |
| `ISM.Hydrogen.excited` | the hydrogen eigenfunction `e^{-κr/n} (x₀ + i x₁)ⁿ⁻¹` (`l = m = n - 1`, unnormalized) | standard (Griffiths–Schroeter, §4.2) | | ⏳ |
| `ISM.Hydrogen.rad` | the components `xᵢ / r` of the radial unit vector (`0` at the origin) | proof device | | ⏳ |
| `ISM.Hydrogen.cB` | the real-bilinear map `(a, b) ↦ conj a · b` on `ℂ` | proof device | | ⏳ |
| `ISM.Hydrogen.cm` | `conj φ · ψ` as a Schwartz function | proof device | | ⏳ |
| `ISM.Hydrogen.exists_hydrogen_excited_states` | **the Bohr levels**: for every `n ≥ 1`, `e^{-κr/n}(x₀ + i x₁)ⁿ⁻¹` is a nonzero vector in the domain of `-½Δ - κ/r` with eigenvalue `-κ²/(2n²)` | standard (Griffiths–Schroeter, §4.2) | proof reduces to the ground-state Green identity | ⏳ |
| `ISM.Hydrogen.exists_hydrogen_lower_bound` | **hydrogen is bounded below**: `Re ⟪ψ, Hψ⟫ ≥ -κ²/2 ‖ψ‖²` on the domain, for every real `κ` | standard; proof by completing the square (ground-state substitution) | with the ground state, `-κ²/2` is the bottom of the spectrum | ⏳ |
| `ISM.Hydrogen.energy_completed_square` | `⟪φ, Hφ⟫ + κ²/2 ‖φ‖² = ½ ∫ Σᵢ \|∂ᵢφ + κ (xᵢ/r) φ\|²` for Schwartz `φ` | standard | | ⏳ |
| `ISM.Hydrogen.pw` | the plane wave `e^{i k x₀}` on `ℝ³` | standard | | ⏳ |
| `ISM.Hydrogen.phL` | the linear phase `x ↦ i k x₀` | proof device | | ⏳ |
| `ISM.Hydrogen.pmul` | `e^{i k x₀} u` as a Schwartz function | proof device | | ⏳ |
| `ISM.Hydrogen.sc` | the dilation `x ↦ x / L` of `ℝ³` | proof device | | ⏳ |
| `ISM.Hydrogen.dil` | `u(x / L)` as a Schwartz function | proof device | | ⏳ |
| `ISM.Hydrogen.bumpC` | a smooth bump at `(2, 0, 0)`, `1` on radius `1/2`, supported in radius `1` | proof device | | ⏳ |
| `ISM.Hydrogen.bump` | that bump as a Schwartz function | proof device | vanishes on the unit ball | ⏳ |
| `ISM.Hydrogen.exists_hydrogen_continuum` | **the continuous spectrum of hydrogen**: every `E ≥ 0` is an approximate eigenvalue: `∀ ε > 0, ∃ ψ` in the domain, `‖ψ‖ = 1`, `‖Hψ - Eψ‖ < ε` | Weyl, *Math. Ann.* 68, 220 (1910); Reed–Simon I, Thm. VII.12 | approximate eigenvalue implies spectrum (no bounded inverse of `H - E`) | ⏳ |
| `ISM.Hydrogen.exists_hydrogen_ground_state` | **the hydrogen ground state**: `e^{-κr}` is in the domain of `-½Δ - κ/r` with eigenvalue `-κ²/2` | standard (Griffiths–Schroeter, *Introduction to Quantum Mechanics*, 3rd ed., §4.2) | | ⏳ |
| `HilbertBasis.hasSum_eigen` | for a self-adjoint `H` with an eigenbasis, `∑ ⟪bᵢ, x⟫ bᵢ → x` and `∑ λᵢ ⟪bᵢ, x⟫ bᵢ → H x`: the span of the eigenbasis is a core | standard | | ⏳ |
| `ISM.localBornKernel_neg` | a global sign of the evolution does not change the localized Born kernel | this project | | ⏳ |
| `ISM.oscillator_localBornKernel_periodic` | the oscillator's localized Born process on `ℝ` satisfies `Γ(t + 2π/ω) = Γ(t)` | this project | | ⏳ |
| `ISM.oscillator_localBornKernel_period` | `Γ(2π/ω) = Γ(0)`, and it is not the identity kernel on `ℝ` | this project | returns to the spread of the localized states | ⏳ |

## References

Each bibliographic reference must be checked by a human against the actual paper (that it
exists, and that it says what we cite it for).

| Reference | Cited in | Status |
|---|---|---|
| Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778 | code, README, book | ⏳ |
| Barandes, *The Stochastic-Quantum Theorem*, arXiv:2309.03085 | code, README, book | ⏳ |
| Barandes, *Quantum Systems as Indivisible Stochastic Processes*, arXiv:2507.21192 (journal: Stud. Hist. Phil. Sci., 2026?) | README, book | ⏳ |
| Zurek, *Decoherence, einselection, and the quantum origins of the classical*, Rev. Mod. Phys. 75, 715 (2003) | code, book | ⏳ |
| Barandes, *New Prospects for a Causally Local Formulation of Quantum Theory*, arXiv:2402.16935 | code, book | ⏳ |
| Bell, Physics Physique Fizika 1, 195 (1964); Clauser, Horne, Shimony, Holt, PRL 23, 880 (1969); Cirel'son, Lett. Math. Phys. 4, 93 (1980) | code, book | ⏳ |
| Ghirardi, Rimini, Weber, Lett. Nuovo Cimento 27, 293 (1980) (no signalling) | code, book | ⏳ |
| Wolf and Pérez-García, *Assessing dimensions from evolution*, arXiv:0901.2542 | code, book ch. 13 | ⏳ |
| Fanizza, Lumbreras and Winter, *Quantum theory in finite dimension cannot explain every general process with finite memory*, arXiv:2209.11225 | code, book ch. 13 | ⏳ |
| Littman, Sutton and Singh, [*Predictive Representations of State*](https://papers.neurips.cc/paper/1983-predictive-representations-of-state.pdf) (2001) | code, book ch. 13 | ⏳ |
| Nielsen and Chuang, *Quantum Computation and Quantum Information* (Cambridge, 2000) | code, book | ⏳ |
| Stueckelberg, *Quantum theory in real Hilbert space*, Helv. Phys. Acta 33, 727 (1960); Myrheim, arXiv:quant-ph/9905037 | code, book | ⏳ |
| Bourgain, Grünbaum, Velázquez, Wilkening, *Quantum recurrence of a subspace and operator-valued Schur functions*, arXiv:1302.7286 (2013) | code, book | ⏳ |
| Ahmadi, Belk, Tamon, Wendler, *Mixing in Continuous Quantum Walks on Graphs*, arXiv:quant-ph/0209106 | code, book | ⏳ |
| Bengtsson, Ericsson, Kuś, Tadej, Życzkowski, *Birkhoff's polytope and unistochastic matrices, N = 3 and N = 4*, Commun. Math. Phys. 259, 307 (2005), arXiv:math/0402325 | code, book | ⏳ |
| Zimborás et al., *Quantum transport enhancement by time-reversal symmetry breaking*, Sci. Rep. 3, 2361 (2013), arXiv:1208.4049 | code, book | ⏳ |
| Kraus, Ann. Phys. 64, 311 (1971); Naimark, Izv. Akad. Nauk SSSR Ser. Mat. 4, 277 (1940); Lüders, Ann. Phys. (Leipzig) 8, 322 (1951); Wigner, Am. J. Phys. 31, 6 (1963); von Neumann (1932) | code, book | ⏳ |
| Joos, Zeh, Z. Phys. B 59, 223 (1985) | code, book | ⏳ |
| Barandes, Hasan, Kagan, *The CHSH Game, Tsirelson's Bound, and Causal Locality*, Phys. Rev. A 114, 022208 (2026), arXiv:2512.18105 (qCor, eq. 20) | code, book | ⏳ |
| Benatti, Chruściński, Nichele, *Quantum versus classical P-divisibility*, Phys. Rev. A 110, 052212 (2024), arXiv:2405.05794 | code, book | ⏳ |
| arXiv:2602.01043, 2603.27369, 2608.04354, 2601.18720 (Calvo); Horsocrates (Rocq) | ROADMAP (2602.01043 also code, book) | ⏳ |
| Leinaas, Myrheim, *On the theory of identical particles*, Nuovo Cimento B 37, 1 (1977) | code, book | ⏳ |
| Engel, Nagel, *One-Parameter Semigroups for Linear Evolution Equations* (Springer, 2000); Stone, Ann. Math. 33, 643 (1932) | code, book | ⏳ |
| Hille, *Functional Analysis and Semi-Groups* (AMS, 1948); Yosida, J. Math. Soc. Japan 1, 15 (1948) | code | ⏳ |
| Piccard, *Sur les ensembles de distances des ensembles de points d'un espace euclidien* (Neuchâtel, 1939); Bloom, *A counterexample to a theorem of S. Piccard*, J. Combin. Theory A 22, 378 (1977); Bekir, Golomb, *There are no further counterexamples to S. Piccard's theorem*, IEEE Trans. Inf. Theory 53, 2864 (2007) | code, book | ⏳ |
| von Neumann, *Über die analytischen Eigenschaften von Gruppen linearer Transformationen und ihrer Darstellungen*, Math. Z. 30, 3 (1929) | code, book | ⏳ |
