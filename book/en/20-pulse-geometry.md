# 20. Reconstructing geometry with pulses

> Stage III.6.4.C. [Lean proofs](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/PulseGeometry.lean)
> and [Python experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/pulse_geometry.py).

You receive six numbered boxes. Each has a transmitter, a detector and
a clock. The cables are hidden and the clocks show different times. Can
you map the connections by choosing when and where to emit pulses and
observing only the responses?

In [chapter 19](19-integer-walk.md#two-rings-and-a-record) the same Bell
correlation survived different separations. Now we intervene. We seek
a specific distance, **the fewest steps in which a signal can travel
from one box to another**. A box number identifies a device. It tells
us nothing about its location.

## Try two hidden networks

Start at site 0 with recorded paths. Move the time slider. Each row gives
the probability of detecting the pulse at that site after the selected
number of steps. A common denominator makes the counts easy to compare.
Try these two changes separately.

1. Keep the source at 0, turn off recording and check the return to site 0
   at the fourth tick.
2. Record paths again, start at site 4 and check site 1 after a single tick.

{{#include ../pulse-lab.html}}

| Experiment | Network A | Network B |
|---|---:|---:|
| From 0 to 0 in four steps, recorded | $3/16$ | $3/16$ |
| From 0 to 0 in four steps, coherent | $1/16$ | $5/16$ |
| From 4 to 1 in one step, recorded | $1/2$ | $0$ |

There is a surprise in the first experiment. With recorded paths and
source 0, **all six detectors give the same distributions in both networks
at every time**, even beyond the last tick on the slider (`blind`).
Changing the intervention teaches us something that waiting longer
could never reveal.

## What we put in the boxes

Each site has two outputs. Connections of each type form a permutation
of the sites. One link takes one tick. The maps $p(y),q(y)$ specify
where each input to receiver $y$ comes from. The experimenter does
not know them. This table reveals the **destinations** for each source,
the inverse permutations.

| Source | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| First output, A and B | 1 | 0 | 3 | 2 | 5 | 4 |
| Second output, A | 2 | 4 | 5 | 0 | 1 | 3 |
| Second output, B | 2 | 4 | 5 | 0 | 3 | 1 |

In A, both neighbors that site 1 sends to can send a pulse back in one
tick. No site in B has that property. No relabeling can turn one network
into the other (`different`).

**Without recording** we use the [integer walk](19-integer-walk.md)
mixer. Start with $(1,0)$ at the source and zeros elsewhere. At each tick,

$$
u'_{y}=u_{p(y)}+v_{p(y)},\qquad
v'_{y}=u_{q(y)}-v_{q(y)}.
$$

After $t$ ticks, the probability at $y$ is $(u_y^2+v_y^2)/2^t$.
Ring translations give exactly the rule of the previous chapter
(`ring_step`). The signs explain why the networks can be distinguished
at the fourth tick even though all weights agree through the third
(`coherent`, `return_probabilities`).

**With recording**, each step leaves a fresh label of the port taken.
As [Brun, Carteret and Ambainis](https://arxiv.org/abs/quant-ph/0208195)
explain, recording the alternatives makes the histories distinguishable.
We add their squares separately and keep every trial. Each history
splits into two with equal weight (`recorded_step`). If $n_t(y)$ counts
paths from the source to $y$ in exactly $t$ steps,

$$
n_{t+1}(y)=n_t(p(y))+n_t(q(y)),\qquad P_t(y)=n_t(y)/2^t.
$$

Starting from 0, the counts after one step are $(0,1,1,0,0,0)$. Both
networks preserve the equalities $n_t(1)=n_t(2)$ and
$n_t(3)=n_t(4)=n_t(5)$. Exchanging the destinations of the outputs
from 4 and 5 moves equal quantities. This explains why the distributions
agree forever (`invariant`).

## When an arrival measures distance

With recording, $P_t(y)>0$ is equivalent to the existence of a directed
walk of length $t$ (`support`). Let $d(x,y)$ be the first time with
positive probability when starting at $x$. When each site can reach
every other, Lean proves (`first`, `zero`, `triangle`, `neighbor`) that

- $d(x,y)=0$ exactly when $x=y$.
- $d(x,z)\le d(x,y)+d(y,z)$ because we can concatenate walks.
- Between distinct sites, $d(x,y)=1$ exactly when there is a link
  from $x$ to $y$.

The outward and return trips may take different times. With access to
every transmitter and detector we recover directed adjacency between
distinct sites. Distance alone leaves port names, duplicate links and
self-loops unresolved. This is an instance of
[graph reconstruction from distance queries](https://arxiv.org/abs/1402.4037).

**Earliest possible time** means that the distribution assigns positive
weight to that instant. A single trial might arrive later. The weight
at the earliest instant is at least $2^{-d}$ (`first_bound`). If we
measure at time $d$ on $m$ independent preparations, the chance of
missing every arrival is at most $(1-2^{-d})^m$. An observed zero in
a finite sample cannot certify that a path is absent.

Without recording, no signal can arrive earlier than the links allow
(`cone`), but two shortest paths can cancel. In network C of the
[experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/pulse_geometry.py)
there are two three-step paths from 0 to 3. Their amplitudes reach the
same port with opposite signs. At time 3 the probability is $2/8$ with
recording and zero without it. The first coherent response occurs at
time 4 (`cancellation`). Interference can distinguish networks and can
also hide a shortest path.

## Clocks that show different times

Assume all clocks advance at the same rate. The clock at $x$ reads
$t+o_x$ at tick $t$, with a fixed unknown integer offset. Subtracting
the emission timestamp from the earliest arrival timestamp gives

$$
T_{xy}=d(x,y)+o_y-o_x.
$$

For example, if the trip takes one tick and the receiver is two ticks
behind, we get $-1$. Adding the two directions cancels offsets (`echo`).
For symmetric distances, half this sum gives the distance. Directed
networks require more information. The ambiguity between delays and
offsets is central to the analysis by
[Freris, Graham and Kumar](https://cs.nyu.edu/~apanda/classes/sp25/papers/time-sync-limits.pdf).

**What resolves the ambiguity here** is that every link takes one tick
and we can access every site in a strongly connected network. Consider
a candidate calibration $f$. Between distinct sites it must respect
the minimum travel time of one tick,

$$
f_y-f_x\le T_{xy}-1.
$$

On every actual link the right side is exactly $o_y-o_x$. Add the
inequalities along a path from $x$ to $y$. Intermediate terms cancel,
giving $f_y-f_x\le o_y-o_x$. A return path gives the opposite inequality.
Thus **every feasible calibration recovers the same relative offsets**
(`unique_offset`).

To compute them without knowing the links, use each distinct ordered pair
as a constraint of weight $T_{xy}-1$. Start all $f$ at zero and update
$f_y$ to the smaller of $f_y$ and $f_x+T_{xy}-1$. The program uses
[Bellman–Ford](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/2430d7903a5529451d80c17f89a41fe8_MIT6_006S20_lec12.pdf)
and fixes $f_0=0$ by subtracting a constant at the end. This recovers
$d(x,y)=T_{xy}+f_x-f_y$ and the links between distinct sites
(`recover`, `recover_edge`).

### A limit we can test

Leave only two terminals visible. In A choose 0 and 2, with synchronized
clocks. In B choose 0 and 3, with the second clock one tick behind.

| Network | Actual outward | Actual return | Recorded outward | Recorded return |
|---|---:|---:|---:|---:|
| A | 1 | 2 | 1 | 2 |
| B | 2 | 1 | 1 | 2 |

The available earliest arrival timestamps coincide (`hidden`).
Constraints from intermediate stations are missing. This equality
concerns earliest arrival times. Other measurements could distinguish
the networks.

## What can we say about causality?

If a device can retain a signal and wait, an event at $x$ at time $s$
can influence an event at $y$ at time $t$ when $d(x,y)\le t-s$.
This relation is reflexive, transitive and antisymmetric (`causal_refl`,
`causal_trans`, `causal_antisymm`). The local readings $S=s+o_x$ and
$U=t+o_y$ suffice to test it,

$$
(x,s)\preceq(y,t)\quad\Longleftrightarrow\quad T_{xy}\le U-S.
$$

We can therefore order events **before synchronizing the clocks**
(`local_order`). This tests the possibility of transmitting a signal.
Identifying the actual cause of an outcome would require knowing which
interventions occurred.

The reconstruction, counterexamples and Lean proofs are the project's
work. We supplied sites, two routes per site, unit delays, a common rate
and recording operations. We recovered a geometry of travel times.
The origin of the links and clock, spatial dimension and the gravitational
dynamics of [chapter 17](17-gravity.md) remain open.

## Clocks running at different rates

> Stage III.6.4.D. [Lean proofs](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/AffineTiming.lean)
> and [exact arithmetic experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/affine_timing.py).

You send one pulse when your clock reads 0 and another when it reads 1.
The receiver records 6 and 8. Does the receiving clock run twice as fast,
or did the second pulse take longer? Two effects matter. The outward and
return trips may take different times. Also, travel time on a given route
could change between emissions. Start with **different but stable** delays.

### Two emissions per pair

We follow the affine clock model of [Freris, Graham and Kumar (2011)](https://cs.nyu.edu/~apanda/classes/sp25/papers/time-sync-limits.pdf).
The clock at site $x$ reads $C_x(t)=a_x(t+b_x)$. Its rate $a_x$ is
positive and its offset $b_x$ is expressed in units of the underlying
time. The minimum directed delay $d_{xy}$ is still an integer number of
steps. Emission times and readings can be rational. As before we assume
access to the earliest possible responses.

For a pulse sent when the clock at $x$ reads $s$, the first arrival
reading at $y$ is (`send`)

$$
F_{xy}(s)=a_y\left(\frac{s}{a_x}+d_{xy}+b_y-b_x\right).
$$

Subtract two arrival readings and divide by the difference in send
readings. For $s_1\ne s_2$ this gives

$$
\frac{F_{xy}(s_2)-F_{xy}(s_1)}{s_2-s_1}=\frac{a_y}{a_x}.
$$

This determines the **relative rate**. Two exact samples per pair
predict every other reading (`slope`, `two_samples`). Choose a reference
clock $r$ to set the unit of time. Divide $F_{xy}(0)$ by the relative
rate $a_y/a_r$ and call the result $T_{xy}$. Then

$$
T_{xy}=a_r(d_{xy}+b_y-b_x).
$$

Two models give exactly the same responses if and only if their relative
rates and all these $T_{xy}$ agree (`same_data`). Rates of one and the
walk distances recover the previous unit-link model (`unit_response`).

### Five indistinguishable trips

Clock A reads $t$ and clock B reads $2(t+3-n)$. The trip from A to B
takes $n$ steps and the return trip $6-n$, with $n$ between 1 and 5.
Each direction is tested on a separate trial with the same local send
reading $s$. Leave compensation on and change only the outward delay.
Then turn compensation off and repeat.

{{#include ../clock-lab.html}}

With compensation the responses are always

$$
F_{AB}(s)=2s+6,\qquad F_{BA}(s)=s/2+3.
$$

At $s=2$ the receivers record 10 and 4. Even with all sites visible,
no number of emissions distinguishes the five delay splits (`ambiguous`).
We do know the total travel time. Adding $T_{xy}+T_{yx}$ cancels offsets
(`echo`). If an independent measurement guarantees symmetry, half the sum
gives each trip. Knowing a one-way delay independently also lets us solve
for the relative offset (`symmetric_delay`, `offset_from_delay`).

We can still decide whether an event **could influence** another. If
the sender reads $s$ and the receiving clock reads $u$ at the event of
interest, test $F_{xy}(s)\le u$, allowing waiting (`local_order`).
For a pulse leaving A at 2, an event at B at 9 is out of reach and one
at 10 is within reach in all five models.

### Which links are indispensable?

Add a third station C. To test whether a link from A to B is indispensable,
compare the earliest arrival with the arrival obtained by requiring the
pulse to go through C. We assume immediate forwarding. Both readings are
on clock B, so we can subtract them without synchronizing any clocks
(`relay_gap`),

$$
F_{CB}(F_{AC}(s))-F_{AB}(s)
=a_B(d_{AC}+d_{CB}-d_{AB}).
$$

- A zero difference means a shortest route goes through C.
- A positive difference **for every intermediate station** means that
  every network with those minimum times on those same sites needs a
  link from A to B.

This adapts the minimal realization of [Goldman (1966)](https://nvlpubs.nist.gov/nistpubs/jres/70B/jresv70Bn2p153_A1b.pdf)
to local clocks. Whenever a shortest route admits an intermediate stop,
we can divide it into two strictly shorter routes. Positive integer
delays between distinct sites guarantee termination. The indispensable
links suffice to reproduce all minimum times (`core_realizes`). Extra
links matching or exceeding the minimum leave first arrivals unchanged
(`realization_iff`).

The [experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/affine_timing.py)
has a cycle A → C → B → A with delays 1, 2 and 3. Clocks A, B and C
run at rates $1,2,3/2$ with zero offsets. We send from A at reading 2.

| Destination | Earliest reading | With required stop | Conclusion |
|---|---:|---:|---|
| B | $10$ | $10$ via C | Link A → B is optional |
| C | $9/2$ | $27/2$ via B | Link A → C is indispensable |

With hidden stations a link could contain several segments. Even with
full access we recover the minimal structure and leave the existence
of redundant cables open.

Another test eliminates offsets. Add the normalized readings $T$ around
a triangle and subtract the sum for the opposite direction. A nonzero
result rules out offsets alone as an explanation of the asymmetry.
If it vanishes for all triangles through a common reference, the
directional imbalance can be written as a difference of local values
(`circulation_eq`, `potential_iff`).

### When delay changes between pulses

Return to the two clocks. Both now read $t$. For emissions with
$0\le s\le4$, let the outward delay be $6+s$ and the return delay
$3-s/2$. Each lasts at least one unit. Adding each delay to the send
time $s$ gives $2s+6$ and $s/2+3$ again (`mimic`).

Thus **even inference of relative rate depends on stable travel times**.
This counterexample allows rational delays that change with emission
time and compares only that window. A third sample off the line would
falsify the stationary affine model. More points on the line within the
window leave both explanations open.

The project contributes the combined Lean development and reproducible
examples. So far we have supplied the clocks and propagation. We can now build
a device that produces its own records on the step grid.

## A four-site clock

> [Lean proofs](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/WalkClock.lean) · [Exact experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/walk_clock.py)

Prepare the [chapter 19](19-integer-walk.md) ring with four sites and
a single input $(1,0)$ at the origin. The detector asks whether the
packet is at site 0, preserving both channels there. Each yes produces
a click. A counter starts at zero and adds one for each click it stores.

**How often does it tick?** Advance eight steps several times. Then
inspect every four steps and repeat. Changing a control starts a fresh run.
Efficiency is the probability of storing a click. The simulator resets the
packet after every click, even if the record is lost.

{{#include ../walk-clock-lab.html}}

### What changes when we look

In the first probability column each row ends a separate free run.
In the other two we inspect the origin after every step. Recording is perfect.

| Step | Free occupation | Click at this step | First click at this step |
|---:|---:|---:|---:|
| 2 | $1/2$ | $1/2$ | $1/2$ |
| 4 | $0$ | $1/2$ | $1/4$ |
| 6 | $1/2$ | $1/2$ | $1/8$ |
| 8 | $1$ | $1/2$ | $1/16$ |

At step 4 the probability changes from zero to one half even if we
ignore the answer at step 2 and omit the reset. Measuring separated two
branches that could otherwise interfere (`disturbance`). We apply
[monitored recurrence by Bourgain and colleagues](https://arxiv.org/abs/1302.7286)
to the subspace of both channels at the origin.

Start with $(a,b)$ at 0 or 2. One step reaches only odd sites. Two
steps leave $(a-b,a+b)$ at the starting site and $(a+b,b-a)$ opposite.
Each pair weighs $2(a^2+b^2)$, half the total. On a negative result
erase both channels at the origin. Only the packet at 2 survives.
On a positive result keep the pair at 0 or prepare $(1,0)$ again.
The argument applies again in either case (`split`, `negative`,
`again` and `half`).

A first click at $2k$ requires $k-1$ negative results at even steps
followed by one positive result. Hence for $k\ge1$,

$$P(T=2k)=2^{-k},\qquad E[T]=4,\qquad \operatorname{Var}(T)=8.$$

If we inspect only every fourth step the packet reaches the opposite
site intact with both amplitudes multiplied by four (`transfer`). At step
4 it is at 2 and at step 8 it returns to 0. Both readings are certain
(`strobe`). The cycle repeats. Such regularity comes at a cost. Something
must count to four to schedule each inspection.

For the four-step transfer with the Hadamard coin see
[table 2 of Yalçınkaya and Gedik](https://arxiv.org/pdf/1407.0689#page=10).

### From the counter to time

Suppose that after measurement the register independently retains each
click with probability $\eta$. Losing the record leaves the disturbance
in place. Switching the detector off would change the dynamics. Let $C$
be the count after $2n$ steps with inspection at every step. Each pair
of steps gives a mark with probability $p=\eta/2$. In the generating
function the coefficient of $z^j$ gives the probability of $j$ marks,

$$E[z^C]=(1-p+pz)^n,\qquad P(C=0)=(1-p)^n.$$

At $\eta=0$ the counter stays at zero. For $\eta>0$ estimate elapsed
external steps by $\hat t=4C/\eta$. Since $E[C]=np$ and
$\operatorname{Var}(C)=np(1-p)$, the mean of $\hat t$ is $2n$ and its
relative root mean square error is $\sqrt{(1-p)/(np)}$ for $n>0$.
For example, over 200 steps with perfect recording we expect 50 ticks
and a root mean square error of 20 steps. An odd observation time
leaves one additional step uncounted.

For inspections every fourth step use $8C/\eta$. Each full group of
eight steps gives a certain click recorded with probability $\eta$.
The estimate is unbiased at multiples of eight. Between them the
counter alone cannot resolve the fraction of the cycle elapsed.

The register must distinguish $n+1$ possible values. Active reset
replaces two amplitudes with the initial pulse after each click, on
average $n/2$ times even with erasure. We assign no elapsed steps to it.
Keeping the projected branch avoids that operation with the same count
law. The energy of the apparatus and the origin of the step grid remain open.

In `ISM.WalkClock`, Lean verifies the waiting law (`waiting`), the generating
function with and without reset (`count_law`) and silence (`silent`).
We derive moments and error on paper here. The ring protocol, comparison
and formalization are this project's contributions.

Try `python3 scripts/walk_clock.py --eficiencia 4/5 --pasos 16`.
Repeat with `--sin-reinicio` and then with `--intervalo 4`. The program
propagates the individual branches with exact fractions.

## Independent ticks and position memory

> III.6.4.H · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockMemory.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_memory.py)

A clock register can report the same statistics for two preparations.
Can another measurement tell us which one we used? On this ring it takes
just one step after the first even inspection.


**What the register knows.** Following the distinction between clockwork
and register in [Silva, Nurgalieva and Wilming](https://arxiv.org/abs/2306.01829),
write one bit per two-step block. The detector asks whether the site is 0.
A click is saved independently with probability $\eta$. For any packet
localized at 0 or 2 and any finite string of bits,

$$
\Pr(B_1=b_1,\ldots,B_n=b_n)
=\prod_{k=1}^n p^{b_k}(1-p)^{1-b_k}.
$$

Here $p=\eta/2$. Words 101 and 110 both have weight $p^2(1-p)$.
The binomial count alone would not prove this equality. Every physical
branch leaves a localized packet, even if a click was lost. The next bit
is therefore one with probability $p$, with or without active reset
(`independent`). The increments are independent and the running count
is a Markov chain.

The induction works beyond the ring. Take a family of states closed under
positive-weight branches. For **all** starts in this family the same joint
product law holds exactly when each symbol has constant total weight across
the family. Necessity follows from one-letter words. For sufficiency sum
over the internal branches for the first symbol, which give the same law
for the remaining word (`product_iff`). Testing a single preparation would
not imply necessity across the entire family.

**What position reveals.** Prepare channel $(1,0)$ at 0 or 2. Measure
position at step 2 without resetting and discard the outcome. Only two
sites are possible at this time, so the clock's binary question suffices.
Use separate runs for each final readout. Repeat without the step-two
measurement for comparison.

| Start | Step 2 | Step 3 after measurement | Step 4 after measurement | Free step 4 |
|---|---|---|---|---|
| 0 | half each at 0 and 2 | 1 for certain | half each at 0 and 2 | 2 for certain |
| 2 | half each at 0 and 2 | 3 for certain | half each at 0 and 2 | 0 for certain |

[Barandes' criterion](https://arxiv.org/abs/2302.10778) requires a stochastic
matrix $K_t$ for each later time such that $\Gamma_t=K_t\Gamma_2$ for both
preparations. At step two the position columns coincide. Applying one matrix
preserves equality. The last column of the table rules out free division
(`free_failure`). After measurement, step three already rules out division
even though step four alone permits factorization.

The information survives inside each site. Starting at 0, the unnormalized
pairs at 0 and 2 are $(1,1)$ and $(1,-1)$. Starting at 2 exchanges them.
Projection separates sites and preserves the relative sign within each
pair. The next mixing sends both branches to 1 for the first start and
to 3 for the second.

**Vary the detector.** At step two measure position alone with probability
$r$ and resolve the channel as well with probability $1-r$. Discard all
outcomes. This choice changes the physical intervention. Efficiency $\eta$
only changes the register. Resolving channels leaves four alternatives
of weight $1/4$ for either start, with the same state in each branch up to
global sign. For a test of site 1 at step three,

$$
\Pr(X_3=1\mid X_0=0)=\frac{1+r}{2},\qquad
\Pr(X_3=1\mid X_0=2)=\frac{1-r}{2}.
$$

Thus **the cut divides all subsequent free position laws for these two
starts exactly when $r=0$** (`division`). In that case repeat the common
distribution in each column of $K_t$. For $r>0$ the probabilities differ
by $r$. Given only the cut position distribution, the best common prediction
is $1/2$ with worst absolute error $r/2$ (`minimax`). For instance at
$r=1/2$ one number must predict both $3/4$ and $1/4$.

**Scope.** [Didi and Barkai](https://arxiv.org/abs/2108.13047) study walks
induced by measurement. [Taranto et al.](https://arxiv.org/abs/1805.11341)
explain the role of the instrument. [Taranto, Elliott and Milz](https://arxiv.org/abs/2204.08298)
give examples of hidden memory with Markovian statistics. Here independence
is required only for one fixed detector. Even a classical simulator could
emit independent bits and store the start in another bit to answer the
step-three test. The example separates two predictions and leaves open
which model reproduces all interventions. The step grid is still external.

Run `python3 scripts/clock_memory.py`. The script follows the branches with
exact fractions and checks 18,360 word probabilities up to eight blocks.
The induction covers arbitrary lengths.

## Eight classical states

> III.6.4.I · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockAlphabet.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_alphabet.py)

One bit could remember which of two sites we started at. Now the
experimenter chooses the question **after** the simulator stores its
state. What must it store if we can also ask about the channel?


**Rules.** Prepare a packet at 0 or 2 with one of the four pairs below.
A common nonzero scale leaves probabilities unchanged. Stop immediately
or repeat two-step blocks. Measure site after each block and optionally
resolve the channel as well. The final query asks for current site,
current channel or site after one more step. Use separate trials for
different queries.

| Pair | Label | Channel zero $z$ | Right neighbor $x$ |
|---|---|---:|---:|
| $(1,0)$ | $Z_0$ | 1 | 1/2 |
| $(1,1)$ | $X_+$ | 1/2 | 1 |
| $(0,1)$ | $Z_1$ | 0 | 1/2 |
| $(1,-1)$ | $X_-$ | 1/2 | 0 |

For a pair $(a,b)$ the two columns are $a^2/(a^2+b^2)$ and
$(a+b)^2/[2(a^2+b^2)]$. The right neighbors of 0 and 2 are 1 and 3,
respectively. The simulator may randomize both its choice of stored
label and its response. All information connecting these operations
must pass through the label. The reader gets no free preparation data,
past outcomes or shared random seed.

**Why seven fail.** Immediate queries suffice. Any label used with
positive probability at site 0 must answer 0 with certainty on a site
test. Site 2 requires disjoint labels. Fix one of the sites.

Each classical label supplies a point $(z,x)$ in the unit square. Their
weighted average must equal the corresponding row of the table.
For $Z_0$, an average of 1 for $z$ forces every used label to have $z=1$.
Since $x$ averages to $1/2$, some label must have $x<1$. Proceeding around
the square, each row requires a label on its edge with one corner excluded.

$$
\begin{array}{c|cc}
Z_0 & z=1 & x<1\\
X_+ & x=1 & z>0\\
Z_1 & z=0 & x>0\\
X_- & x=0 & z<1
\end{array}
$$

The four sets are disjoint. Four labels per site are necessary even with
arbitrary real probabilities (`witness`, `lower`). This support argument
is related to the fooling sets of [Fiorini et al.](https://arxiv.org/abs/1111.0444).

**How eight suffice.** Store the site and row. At the end of each block
sample either site with probability $1/2$. If the site stayed the same,
advance one row cyclically. If it changed, move back one row. When
resolving the channel, use the new row's $z$ as the probability of
channel zero and replace the row with $Z_0$ or $Z_1$ according to the result.

For example, from $(0,Z_0)$ staying at 0 leaves $X_+$ and moving to 2
leaves $X_-$. One extra step leads to 1 in either case. Resolving the
channel as well splits that final step equally between 1 and 3.
The simulator needs only the current row for the internal calculation.

All eight preparations are accessible from the two original starts by
conditioning on the outcome of one block (`reachable`). In Lean,
`minimum` establishes the minimum for immediate queries and `path_law`
proves the same alphabet reproduces the joint weight of every finite
history and final test. Each history specifies which measurements were made.
Run `python3 scripts/clock_alphabet.py` to compare 32,576 terminal
probabilities across 8,144 histories up to four blocks using exact fractions.

**What we count.** Fixed-length storage requires three bits including
site and two if site is supplied separately (`public_site`). This is
the cost for these exact tests. A biased coin alone generates independent
ticks. The cost also differs from communication with [shared randomness](https://arxiv.org/abs/2207.02244).
For the two immediate internal queries, a shared fair bit $h$ lets us send
just $m$ and answer $m$ for channel zero and $m\oplus h$ for the right
neighbor. Choose $m$ to fix the deterministic answer. The other answer
is then fair. In our model retaining $h$ also costs memory.

## Memory and precision

> III.6.4.J · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockError.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_error.py)

Can you remove one of the four internal labels with a tolerance of
ten percentage points? Not yet. Eleven points suffice.


The site is known. Prepare one of the four rows above, store a label and
only then choose an immediate query. Ask for channel zero or the right
neighbor after one step. Encoding and decoding may use private randomness.
All shared information passes through the label. We measure the largest
absolute probability error over the four preparations and two queries.

| Labels | Fixed-length bits | Least worst-case error |
|---:|---:|---:|
| 1 | 0 | $1/2$ |
| 2 | 1 | $1/4$ |
| 3 | 2 | $(5-\sqrt{17})/8 \approx 0.109612$ |
| 4 | 2 | $0$ |

Three labels save one state. Saving a full bit requires accepting at least
25 percentage points of error. This result concerns a single query.
Next we combine measurements.

{{#include ../clock-error-lab.html}}

**Geometry.** Each label is a point $(z,x)$ in the unit square.
Encoding probabilities mix points. With three labels the mixtures form a
triangle. To achieve error at most $e$, the triangle must intersect all
four squares of half-width $e$ centered at the side midpoints. This
variant of the geometry of [nonnegative rank](https://arxiv.org/abs/1404.3240)
allows a separate choice of point in each square, one per preparation.

One label at the center gives error $1/2$, inevitable when approximating
0 and 1 by one number. For two, mix $(0,0)$ and $(1,1)$ to give $1/4$
or $3/4$ on both queries. No line improves on this. Project onto a normal
$(u,v)$ to the line. All responses project to the same value while the
extreme targets are $\max(|u|,|v|)$ apart. Projection error is at most
$e(|u|+|v|)$ per target, so $e\ge1/4$. With four labels use the midpoints
directly.

**The optimal triangle.** Set

$$
d=\frac{5-\sqrt{17}}8,\qquad t=\frac12-d,\qquad q=\frac12-2d,\qquad qt=d.
$$

Choose $A=(0,0)$, $B=(1,q)$ and $C=(q,1)$. To approximate $(1/2,0)$,
store $B$ with probability $t$ and $A$ otherwise. This gives $(t,d)$.
For $(1,1/2)$ store $C$ with probability $d/(1-q)$ and $B$ otherwise.
This gives $(1-d,t)$. Exchange coordinates for the other two targets.

**Why no triangle does better.** Suppose error is strictly below $d$.
In every direction some vertex must beat the extreme target projection
minus $d(|u|+|v|)$. Since $d<1/4$, this threshold lies ahead of the
center. Moving vertices radially out to the boundary preserves all
these witnesses.

Two vertices must be on parallel sides or on the same side. In the
latter case replace them with the endpoints of the side. After rotations
and reflections we have $(0,a),(1,b),(c,h)$ with the third vertex on or
above the line joining the first two. Here $a,b,c,h$ belong to $[0,1]$.

The base has height $a(1-z)+bz$. Near the bottom target both $z$ and
$1-z$ exceed $t$. The height must be below $d$, so $t(a+b)<d$ and
$a+b<q$. For the left target we need $z<d$ and $x>t$. The entire triangle
satisfies $c(x-a)\le(1-a)z$ since all three vertices do. Hence

$$
c(t-a)<d(1-a),\qquad (c-q)(t-a)<a(q-d).
$$

Since $t-a>d$, this gives $dc<dq+a(q-d)$, also when $c<q$.
By symmetry $d(1-c)<dq+b(q-d)$. Adding and using $a+b<q$ gives

$$
d<2dq+(a+b)(q-d)<2dq+q(q-d)=d.
$$

This is a contradiction. In `ISM.ClockError`, `one`, `two`, `three`
and `four` prove the minima. Run `python3 scripts/clock_error.py` to
check the mixtures using exact arithmetic in $\mathbb Q(\sqrt{17})$.

## When errors accumulate

> III.6.4.K · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockSequence.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_sequence.py)

What happens if you start with an error of 25 percentage points and keep
measuring? On the same ring the record error after four cycles can be
25 or nearly 68.36 points. The difference is when you compress.


**Two comparisons.** The starting site and observed history are public.
We charge only for the initial label, with private randomness. Measure
site in each two-step block. Depending on the outcome we may also resolve
the channel, continue, or end with one of the previous queries.

- For the **full record**, compare probabilities of the same event, such
  as a channel contradicting the ideal prediction at least once.
  The maximum over events is [total variation distance](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=63).
- For the **conditional future**, fix a history of positive probability in
  both models and compare what they predict from there. If one model
  assigns zero probability to the history, the discrepancy counts in
  the record and that conditional probability is undefined.

**One initial encoding.** Write $(z,x)$ for the probabilities of channel
zero and the right neighbor. Either site has probability $1/2$.
The four rows of the previous table give these response updates.

| Observation | New pair |
|---|---|
| Same site | $(1-x,z)$ |
| Site switch | $(x,1-z)$ |
| Channel zero | $(1,1/2)$ |
| Channel one | $(0,1/2)$ |

The first two rules swap coordinates and complement one. They preserve
the larger of the two query errors exactly. Resolving the channel puts
both predictors at the same pair for that outcome. Future prediction
error falls to zero. Probabilities already assigned to the history
can still differ.

These updates also work for the simulator's points in the square. They
need no interpretation as physical states. The reader can reconstruct
the transformation from the record.

**Why the bound holds for the entire record.** Mark the leaves of a
finite decision tree that form the event of interest. At a site test
its probability is the mean of the two continuation probabilities.
At a channel test it is $zA+(1-z)B$, where $A,B$ are success probabilities
from the two known preparations. The difference between predictors here
is $|z-z'|\,|A-B|\le |z-z'|$. By induction, no event exceeds the initial
error. The event probability is also affine in the initial pair.
Randomizing labels gives the same joint law as computing with their mean.

Immediate queries are still allowed. Consequently the four previous
minima are **unchanged** for the worst finite protocol, even if the
experimenter chooses actions based on outcomes. The cost of storing or
accessing the history is outside this result.

**Fresh compression.** Start in $Z_0$ or $Z_1$. A cycle lasts two blocks,
four steps. Measure site in both blocks and resolve the channel only at
the end. If the final site matches the site's initial value for this cycle,
the ideal channel flips. If the sites differ, it stays the same. Apply
the first two rows of the table twice to check.

After each reading the known channel allows exact continuation. For
comparison the second policy discards this information for prediction
after encoding it again with fresh randomness using the previous section's
encoder. This is deliberate information loss. Keep the record for scoring
both policies. Each site pair is equally likely and the channel violates
the ideal rule with probability $e$, the encoding error for either basis
state.

The ideal process never violates the rule. On every compatible history
of $k\ge1$ cycles the second policy assigns the ideal mass times $(1-e)^k$.
The remaining mass goes to histories impossible under the ideal model.
Thus the event of at least one violation attains total variation distance
between the records.

$$
D_{\rm once}(k)=e,\qquad D_{\rm fresh}(k)=1-(1-e)^k.
$$

{{#include ../clock-sequence-lab.html}}

With two labels $e=1/4$. After four cycles the second distance is
$175/256$. Yet on a compatible history the next cycle has error $1/4$
with fresh compression and zero if we use the observed channel. The
accumulation is specific to this policy.

In `ISM.ClockSequence`, `sequential_iff` proves the tree equivalence,
`bridge` and `from_packet` connect the branches to the walk, and
`conditional` and `remaining` handle the future. `repeated_bound` and
`repeated_sharp` prove the sharp bound for independent violation flags.
The full-record argument is given above. Run `python3 scripts/clock_sequence.py`
to compare 960 joint laws and 24,480 conditional predictions and enumerate
the two-label example through four cycles.

## Reading B when A ticks

> [Lean proofs](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockPair.lean) · [Experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_pair.py)

Calibrate over $m$ ticks of A. If B advanced by $X$ ticks during
calibration, how far will it advance in the next $k$? Fix $k$ before
looking. The forecast is $kX/m$. Select **Read B** to reveal a fresh
increment. Repeat with the same calibration or recalibrate. Only
$m,X,k$ enter the forecast.

{{#include ../clock-pair-lab.html}}

### The cost of waiting for A

Use two independent rings inspected at every step. They share a step
grid hidden from the predictor. In each two-step block the tick
probabilities are $p=\eta_A/2>0$ and $b=\eta_B/2$. Both counters
advance before each reading, so simultaneous ticks count. Assume
constant efficiencies, independent losses and simultaneous readings
without additional disturbance.

A first recorded A tick in block $n$ has probability $p(1-p)^{n-1}$.
Over those $n$ blocks B's increment has [generating function](https://www.randomservices.org/random/expect/Generating.html)
$h(z)^n$, where $h(z)=1-b+bz$. Averaging over the wait gives a geometric series,

$$G(z)=\sum_{n=1}^\infty p(1-p)^{n-1}h(z)^n
=\frac{p\,h(z)}{1-(1-p)h(z)}.$$

After each tick the next block has the same conditional law in either
detector branch. Successive intervals are independent. B's increment
$Y$ over $k$ intervals has generating function $G(z)^k$. The mean and
variance per interval are

$$\mu=G'(1)=\frac bp,\qquad
v=G''(1)+\mu-\mu^2=\frac{b(1-b)}p+\frac{(1-p)b^2}{p^2}.$$

The simulator uses $p=1/4$ and $b=1/2$. In 256 fixed blocks B has
mean 128 and variance 64. Stopping at A's 64th tick still takes 256
blocks on average. B's mean stays at 128 but its variance rises to 256.
The second term of $v$ measures that uncertainty.

### How far can the forecast miss?

Calibration and testing use disjoint windows. Their independent
increments have variances $mv$ and $kv$. Subtracting the forecast
cancels the mean. For $m>0$, a prescribed $k$ and $d>0$,

$$E[(Y-kX/m)^2]=v(k+k^2/m),\qquad
P(|Y-kX/m|\ge d)\le\frac{v(k+k^2/m)}{d^2}.$$

At $m=256$ and $k=64$ the mean squared error is 320. Its square
root is 17.89 ticks. Run `python3 scripts/clock_pair.py`. With seed 42,
$X=498$ gives a prediction of $124.5$ and the reading is 138. Use
`--observado 498` to repeat just the calculation.

What if the rates are unknown? For $m>16$ we can give a conservative
radius from the records alone. Set $s=\mu+1/2$. Since
$v=\mu+(1-2p)\mu^2\le s^2$, [Chebyshev's inequality](https://www.randomservices.org/random/expect/Variance.html)
gives $|X/m-\mu|\le4s/\sqrt m$ and $|Y-kX/m|\le4s\sqrt{k+k^2/m}$,
each with failure probability at most $1/16$. Bound $s$ using the first
and substitute in the second. With probability at least $7/8$,

$$|Y-kX/m|\le
\frac{4(X/m+1/2)\sqrt{k+k^2/m}}{1-4/\sqrt m}.$$

In the example the radius is 116.65 ticks. Coverage concerns repeated
pairs of calibration and test runs. If you keep one calibration, all
later forecasts share its error.

### When the link mimics a different rate

Now A sends a numbered message per tick and B reads on receipt.
Take $0<r\le p$. Add zero to the previous message's delay with probability
$r/p$. Otherwise add an independent geometric wait with parameter $r$,
lasting at least one block. Delay starts at zero before the first
message. Messages stay in order and delay can grow without bound.

Let $W_p(x)=px/[1-(1-p)x]$ generate one A wait. Multiplying by the
generating function of the increase in delay gives

$$W_p(x)\left[\frac rp+\left(1-\frac rp\right)W_r(x)\right]=W_r(x).$$

Each arrival interval has exactly the law of a slower emission when
$r<p$. Independent increments make the entire sequence agree in law.
Substituting $x=h(z)$ also matches B's readings. For example a source
with $p=1/2$ and this delay can mimic one with $r=1/4$ and immediate
delivery. Distinguishing them requires more information, such as a known
delay bound or independent emission records.

In `ISM.ClockPair`, `stopped` sums the two clock laws under independence.
Lean verifies the derivatives, variance identity, error given centered
moments (`risk`), tail inequality (`tail`) and delay identity (`mimic`).
We justify the probability interpretation, independence across windows
and joint coverage on paper here. The exact experiment keeps the
unresolved probability mass when truncating at 24 blocks.

[Echo between two ticks](13-what-a-process-remembers.md#echo-between-two-ticks) uses the first tick to act on a separate probe and the second to read it.

## Try it yourself

Run `python3 scripts/pulse_geometry.py --red A` from the project root.
The program supplies only timestamps to the reconstruction algorithm
and compares the resulting map with the known wiring.

1. Switch to `--red B --origen 4 --pasos 1`. Which link did you test?
2. Try `--red C --origen 0 --pasos 4` and explain the cancellation at 3.
3. Add seven to every offset with `--relojes 7 10 5 12 8 3`. Which
   quantities stay the same?
4. If a link could take two ticks, where would the calibration proof
   lose its guarantee of equality?
5. Run `python3 scripts/affine_timing.py --ida 2 --salida 2`. Repeat
   with `--ida 5`. Which independent information would let B tell them apart?
6. Add a link A → B of duration 4 to the cycle, then replace it with one
   of duration 1. Which change affects the minimum times?
