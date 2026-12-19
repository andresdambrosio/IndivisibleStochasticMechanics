# 19. Discrete physics from first principles and the Bell test

> Code in `IndivisibleStochasticMechanics/Examples/IntegerWalk.lean`.
> [Reproducible Python experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/integer_walk.py).

Imagine three detectors on a ring. We prepare the same site twice. Read out
immediately and detector 0 fires with certainty in both cases. Wait one tick
and one preparation lights up detector 1 with certainty, the other detector 2.
What information survived the first instant?

In [chapter 13](13-what-a-process-remembers.md#one-bit-before-fourier)
we saw how a relative phase can be invisible in the present distribution.
Here we work backwards. We **postulate a local rule on integers** and ask
which detector weights it admits. The result is the Hadamard walk studied by
[Nayak and Vishwanath](https://arxiv.org/abs/quant-ph/0010117), with periodic
boundary conditions. The choice of assumptions for this test and the Lean
formalization are this project's work.

## What we put in

1. Space is a ring of $N\ge 1$ sites. Time advances in synchronous ticks.
   Each site receives two signed integers $a,b$. These are computational
   variables. Their physical interpretation remains open.
2. Every site uses the same linear mixer $(a,b)\mapsto(a+b,a+s b)$ with
   $s\in\{-1,1\}$. Send the first output to the right neighbor and the
   second to the left. We have fixed three signs and the magnitudes of
   all four coefficients.
3. Channel weights add. One function $w$ applies everywhere, with
   $w(z)\ge 0$, $w(0)=0$ and $w(1)=1$. Detection probabilities are relative
   weights. We require a common gain $g$ independent of the mixer's inputs.

$$
w(a+b)+w(a+s b)=g\,[w(a)+w(b)] \quad (a,b\in\mathbb Z).
$$

Why ask for local balance? If the total weight of a packet depended on its
internal mix, normalization could change the relative weight of a distant
packet before they could meet. This is a strong physical assumption. We
also chose to add weights across channels and signed integers for different
contributions to the same channel.

## What follows

**Theorem** (`ISM.IntegerWalk.rigidity`). These assumptions force

$$
s=-1,\qquad g=2,\qquad w(z)=z^2.
$$

Try $(1,0)$ first. Both outputs are 1, so $g=2$. With $s=1$ the input
$(1,-1)$ would give two zeros, impossible since $2[1+w(-1)]\ge 2$.
With $s=-1$ the input $(0,b)$ gives $w(-b)=w(b)$. Set $b=1$ to obtain

$$
w(a+1)=2w(a)-w(a-1)+2.
$$

Starting from 0 and 1 we get 4, 9, 16… Induction gives the square on
the natural numbers and symmetry extends it to all integers. The identity
$(a+b)^2+(a-b)^2=2(a^2+b^2)$ checks that the solution works.

The derivation assumes a linear mixer and readout proportional to weight.
The Born rule for general preparations and measurements remains open here.

## What the detector sees

Write $R_x,L_x$ for the two integers at site $x$. One tick gives

$$
R'_x=R_{x-1}+L_{x-1},\qquad L'_x=R_{x+1}-L_{x+1}.
$$

Indices are taken modulo $N$. Transport permutes the channels, so the total
weight $W=\sum_x(R_x^2+L_x^2)$ doubles at each tick. For $W_0>0$ the position
probability is

$$
P_t(x)=\frac{R_x(t)^2+L_x(t)^2}{2^t W_0}.
$$

Lean verifies weight growth, normalization and the dependence cone
(`double`, `total`, `law`, `cone`). If two states agree within $t$ sites of
$x$, their two integers at $x$ agree after $t$ ticks. To compare local
probabilities we also need equal total initial weights.

Back to the three detectors. Put $(1,1)$ or $(1,-1)$ at site 0 and zeros
elsewhere. Even the weights of the individual channels agree. The first
pair gives $(2,0)$ and the second gives $(0,2)$. After transport we obtain
the table verified by `interference`.

| Preparation | Initial law on sites 0, 1, 2 | After one tick |
|---|---|---|
| $(1,1)$ | $(1,0,0)$ | $(0,1,0)$ |
| $(1,-1)$ | $(1,0,0)$ | $(0,0,1)$ |

Each time column represents a separate trial with a terminal measurement.
Try `python3 scripts/integer_walk.py --sitios 3 --pasos 1`.

What changes if you inspect the same ring repeatedly? In the
[four-site clock](20-pulse-geometry.md#a-four-site-clock) the act of reading changes the returns.

## Memory of two systems

> Code in `IndivisibleStochasticMechanics/Examples/IntegerBell.lean`.
> [Experiment with exact fractions](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/integer_bell.py).

Two laboratories each receive one system. Each lab chooses between reading
its two channels directly (setting 0) and applying the sum and difference
mixer first (setting 1). We read the ports before transport. We are looking
for a difference **visible only when the records are compared**.

### A composition hypothesis

Postulate four signed integers, one per pair of ports. For independent inputs
multiply their components. To couple them at the source, swap the entries
of the second row and negate the new right entry. Starting with $(1,1)$
and $(p,q)$ gives

$$
\begin{pmatrix}p&q\\p&q\end{pmatrix}
\longrightarrow
M(p,q)=\begin{pmatrix}p&q\\q&-p\end{pmatrix}.
$$

The exchange preserves the sum of squares (`prepare`, `couple_total`).
The source is fixed before the settings $x,y$ are chosen independently
of the preparation. Each trial uses a fresh copy. If $x=1$, Alice mixes
the two entries of **each column**. If $y=1$, Bob mixes the entries of
**each row**. Call the resulting array $C$ and the initial sum of four
squares $W>0$. Our joint rule is

$$
P(i,j\mid x,y)=\frac{C_{ij}^2}{2^{x+y}W}.
$$

Both orders of evaluation give the same table (`commute`). Each mixing
doubles the total weight, so probabilities sum to one (`law`). Without
the coupling a product input still gives product probabilities (`product`).

**Why no message can be sent.** When Bob mixes a row, both its sum of
squares and the denominator double. Alice's probability for that row stays
the same. The argument for columns is identical. Lean verifies both
marginals for any nonzero initial table (`alice`, `bob`). For $M(p,q)$
each side always sees 50/50 (`uniform`).

Try $M(1,1)$ and $M(1,-1)$. Direct readout on both sides gives probability
$1/4$ for each pair in both preparations. When only Bob mixes, the results
always agree in the first case and always differ in the second
(`sign_memory`). The missing information is **the relative sign in the
joint array**. This identifies where we store it in the calculation.
What physically sustains it across separated labs remains open.

### The Bell test

Assign $+1$ to port 0 and $-1$ to port 1. The correlation $E_{xy}$ is
the probability of agreement minus that of disagreement. Use the
[Clauser, Horne, Shimony and Holt](https://doi.org/10.1103/PhysRevLett.23.880)
combination from [chapter 11](11-composite-systems.md),

$$
S=E_{00}+E_{01}+E_{10}-E_{11}.
$$

For $M(5,2)$ we get the following exact probabilities (`tables`).
Each row represents an alternative experiment.

| $xy$ | $P(00)$ | $P(01)$ | $P(10)$ | $P(11)$ | $E_{xy}$ |
|---|---:|---:|---:|---:|---:|
| 00 | 25/58 | 4/58 | 4/58 | 25/58 | 21/29 |
| 01 | 49/116 | 9/116 | 9/116 | 49/116 | 20/29 |
| 10 | 49/116 | 9/116 | 9/116 | 49/116 | 20/29 |
| 11 | 4/58 | 25/58 | 25/58 | 4/58 | −21/29 |

For instance, in the second row Bob sends $(5,2)$ to $(7,3)$ and
$(2,-5)$ to $(-3,7)$. That accounts for the squares 49 and 9. In all,

$$
S=\frac{21+20+20+21}{29}=\frac{82}{29}\approx 2.827586.
$$

Suppose the devices carry shared instructions $\lambda$ whose distribution
$\mu$ is independent of the settings. If they respond independently given
these instructions, we would have

$$
P(i,j\mid x,y)=\sum_\lambda \mu(\lambda) A(i\mid x,\lambda) B(j\mid y,\lambda).
$$

The local means lie between $-1$ and $1$. Using the same $\mu$ in all four
experiments gives $|S|\le 2$ by [Bell and CHSH](https://arxiv.org/abs/1303.2849)
(`classical_bound`, finite hidden variable). Our table violates this
(`witness`, `no_local`). The operations act on separate indices, but the rule
computes a **joint probability**. How to generate two distant records on
each trial remains open. No signalling and Bell factorization are different
requirements.

### Where the square root of two comes from

For any source with rows $(a,b)$ and $(c,d)$, write $u=a-d$ and $v=b+c$.
Expanding the four readouts (`score`) gives

$$
S=\frac{u^2+2uv-v^2}{W},\qquad
2W-u^2-v^2=(a+d)^2+(b-c)^2.
$$

The key identity is

$$
(u^2+2uv-v^2)^2+(u^2-2uv-v^2)^2=2(u^2+v^2)^2.
$$

The second square is nonnegative, giving $|S|\le 2\sqrt2$.
This is [Tsirelson’s bound](https://doi.org/10.1007/BF00417500).
Here each finite preparation has a rational score, so the inequality
is strict (`strict`).

Could a smaller bound work? Start at $(1,0)$ and generate successive
**preparations** by $(p,q)\mapsto(2p+q,p)$. The quantity $p^2-2pq-q^2$
changes sign at each step. Its square remains 1. Thus, along this sequence
(`seeds_spec`, `gap`),

$$
8-S^2=\frac{4}{(p^2+q^2)^2}.
$$

| $(p,q)$ | $S$ | $8-S^2$ |
|---|---:|---:|
| $(1,0)$ | 2 | 4 |
| $(2,1)$ | 14/5 | 4/25 |
| $(5,2)$ | 82/29 | 4/841 |
| $(12,5)$ | 478/169 | 4/28561 |

The denominator grows without bound. **The supremum is exactly $2\sqrt2$**
(`sharp`). Reproduce the third row with
`python3 scripts/integer_bell.py 5 2`.

### What the rule explains and what it assumes

No signalling alone also admits a
[Popescu–Rohrlich box](https://doi.org/10.1007/BF02058098).
Give each pair satisfying $i+j=xy\pmod 2$ probability $1/2$. Each side
sees 50/50, yet the correlations are $1,1,1,-1$ and $S=4$ (`pr_uniform`,
`pr_score`). Both our calculation and the quantum bound from chapter 11
exclude that box (`pr_excluded`).

The construction and arithmetic proof are this project's exercise.
Normalizing the four integers by $\sqrt W$ recovers real two-qubit
amplitudes and the $Z,X$ measurements. We assumed composition by pairs,
linear mixing and a joint square rule. Deriving this composition from
independent physical principles remains open.

We also supplied the initial ratio $p:q$. Repeating the original mixer
on $(1,0)$ before this coupling gives either one empty channel or equal
channels. That protocol obeys $|S|\le 2$ (`from_basis`). The recurrence
in the table selects different sources. It does not describe the free
evolution of one source. Four growing integers also cost more and more
bits. A dense array with two ports per system would have $2^k$ entries
for $k$ systems.

## Three sites and three steps

> Stage III.6.3. Code in `IndivisibleStochasticMechanics/Examples/WalkSource.lean`.
> [Reproducible experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/walk_source.py).

Where could an unequal input such as $(2,1)$ come from? Repeating the mixer
at an isolated site starting with $(1,0)$ gives $(1,1)$, then $(2,0)$,
then $(2,2)$ and so on. On a ring, two integers can arrive **from different
neighbors**. We will use that transport to prepare the source.

### Preparing and counting all sites

Choose the ring size $N$ and duration $t$ before the trial. Put $(1,0)$ at
the origin and zeros elsewhere. Apply this chapter's integer version of
the [Nayak and Vishwanath walk](https://arxiv.org/abs/quant-ph/0010117).
At each site $z$ we now have a pair $(p_z,q_z)$. The total weight is
$2^t$ (`budget`).

Prepare the other two-channel input with the same mixer, $(1,0)\mapsto(1,1)$.
Apply the signed exchange of the previous section at every site. This gives
one block $M(p_z,q_z)$ per site (`block_eq`). Only then are the settings
chosen independently of the source. Keep the site as an auxiliary label.
The readout mixers act within each block and never mix different sites.

Let $C_z$ be the block after applying settings $x,y$. The detector records
ports $i,j$ and ignores the site. **We sum the squares**,

$$
P_t(i,j\mid x,y)=\frac{\sum_z C_z(i,j)^2}{2^{t+1+x+y}}.
$$

The additional factor of 2 comes from preparing $(1,1)$ and the two
possible further factors of 2 come from the settings. Adding integers
before squaring would describe a different experiment with interference
between sites. Our rule is equivalent to averaging the site tables with
weights

$$
\pi_z=\frac{p_z^2+q_z^2}{2^t}.
$$

These weights sum to one and are independent of the settings. An empty
site contributes zero. Lean verifies the equivalence and normalization
(`split_site`, `site_law`, `law`). For any $N\ge1$ and any $t$, each
observer sees 50/50 regardless of the other observer's choice (`uniform`).

### The first crossing of the classical bound

Each row represents a fresh preparation stopped at the indicated step.

| Step | Site 0 | Site 1 | Site 2 | $S$ |
|---:|---|---|---|---:|
| 0 | $(1,0)$ | $(0,0)$ | $(0,0)$ | 2 |
| 1 | $(0,0)$ | $(1,0)$ | $(0,1)$ | 0 |
| 2 | $(1,1)$ | $(0,-1)$ | $(1,0)$ | 1 |
| 3 | $(1,1)$ | $(2,1)$ | $(-1,0)$ | 5/2 |

Follow site 1 on the final step. It receives the sum $1+1=2$ from site 0
and the difference $1-0=1$ from site 2. This produces the desired ratio.
Keeping only that site would give $S=14/5$. In the full experiment
the weights are $2/8,5/8,1/8$. Both other sites have $S=2$, giving

$$
S=\frac28\,2+\frac58\,\frac{14}{5}+\frac18\,2=\frac52.
$$

Check this directly in the sixteen probabilities
(`three_steps`, `evolution`, `counts`, `tables`).

| $xy$ | $P(00)$ | $P(01)$ | $P(10)$ | $P(11)$ | $E_{xy}$ |
|---|---:|---:|---:|---:|---:|
| 00 | 3/8 | 1/8 | 1/8 | 3/8 | 1/2 |
| 01 | 7/16 | 1/16 | 1/16 | 7/16 | 3/4 |
| 10 | 7/16 | 1/16 | 1/16 | 7/16 | 3/4 |
| 11 | 1/8 | 3/8 | 3/8 | 1/8 | −1/2 |

### When transport suffices

Averaging the CHSH expression for each block cancels the local denominators.
For our choice of signs,

$$
S=2+\frac{4}{2^t}\sum_z q_z(p_z-q_z).
$$

Therefore $S>2$ if and only if the sum is positive (`score`,
`violation_iff`). Other blocks can offset a favorable one. The average
obeys Tsirelson's bound (`tsirelson`).

**Three sites and three steps are the minimum for $|S|>2$ in this
protocol** (`first_violation`). There are two reasons.

1. On a ring with one or two sites both neighbors coincide. Each pair
   comes from a single mixer. Having one empty channel or two equally
   large magnitudes is preserved forever (`small_ring`).
2. On any ring through the second step every site has the same property
   (`early`). The first step distributes two units. If they separate, on
   the second step each channel receives at most one unit in absolute value.

In both cases every positive-weight block satisfies $|S|\le2$, hence so
does the average. The minimum depends on the specified initial pulse,
walk, coupling and readouts.

### Resources and physical scope

The example uses six integer channels for three steps, with nine two-input
mixes and three simultaneous shifts. Adding the second system gives twelve
joint entries. The unreduced denominators are 16, 32 and 64. We keep
every trial. In general, the walk integers satisfy
$|p_z|,|q_z|\le\sqrt{2^t}$ (`channel_bound`). A direct implementation
uses $2Nt$ additions or subtractions for the walk and $O(N(t+1))$
working bits. From the project root try
`python3 scripts/walk_source.py --sitios 3 --pasos 3`.

The construction and the proof of minimality are this project's work.
Transport explains how the imbalance arises. We still postulate the
coupling and joint readout. The auxiliary position labels blocks which
can themselves violate [CHSH](https://doi.org/10.1103/PhysRevLett.23.880).
Averaging over that label therefore does not give a factorization into
local responses (`no_local`). The walk takes place **at the source**.
We can now follow the two systems on their journey.

## Two rings and a record

> Stage III.6.4.A. Code in `IndivisibleStochasticMechanics/Examples/BellFlight.lean`.
> [Exact arithmetic experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/bell_flight.py).

Alice and Bob receive the two systems from the three-site source. Each
writes down zeros and ones. When they compare their lists they want to
know whether a copy of Bob's input port survived the journey. What should
they measure? How much does the distance matter?

### Separating the systems

Align two rings of $L$ sites with a common origin. Emit each block
$M(p_z,q_z)$ at that origin. The label $z$ remembers which preparation
site supplied the block. It remains an internal index throughout the trip.
The new positions are $a$ and $b$. At each tick both of Alice's ports move
one site to the left together and both of Bob's move one site to the right.
After $k$ steps they are at

$$
(a,b)=(-k,k)\pmod L.
$$

For $L=17$ and $k=4$ they reach 13 and 4. The shorter arc measures eight
sites. In general its length is $2k$ while $4k\le L$ (`location`, `distance`).
After that the systems may approach each other again. Transport only
permutes positions. Summing squares over all positions preserves all 16
port probabilities for any travel time and any walk preparation (`preserve`).
To reach a separation of at least $D$ sites with $S=5/2$, take $k=D$ and
$L=4D+1$ (`far_apart`).

### A bit that changes what we can predict

Give Bob a bit $h$ initially set to zero. At departure, for each input
port $j$ apply $h\mapsto h\oplus j$, where $\oplus$ means addition modulo
two. Each signed entry keeps its value and changes address as needed.
Choose settings later, independently of the preparation. Sum squares over
$z,a,b,h$ and keep every trial. For $t$ preparation steps the divisor
is still $2^{t+1+x+y}$. The two labs' operations commute (`order_independent`).

Consider a row $(u,v)$ just before Bob mixes. With no copy the output
weights are $(u+v)^2$ and $(u-v)^2$. With a copy we have two distinguishable
rows, $(u,0)$ and $(0,v)$. Mix each row and add the squares. **Both ports
now have weight $u^2+v^2$**. The cross terms $\pm 2uv$ disappear from the
readout. This loss of interference through a distinguishable record is
discussed by [Zurek](https://arxiv.org/abs/quant-ph/0105127) and in
[chapter 10](10-collapse-and-decoherence.md).

Applying the same operation again before mixing restores the initial
bit and the entire table (`reverse_record`, `recover`). Bob needs control of
the only copy. Ignoring the bit or deleting a list after readout cannot
implement that reversal.

| Treatment of the bit | $E_{00}$ | $E_{01}$ | $E_{10}$ | $E_{11}$ | $S$ |
|---|---:|---:|---:|---:|---:|
| No copy | $1/2$ | $3/4$ | $3/4$ | $-1/2$ | $5/2$ |
| Copy retained and ignored | $1/2$ | $0$ | $3/4$ | $0$ | $5/4$ |
| Copy undone before mixing | $1/2$ | $3/4$ | $3/4$ | $-1/2$ | $5/2$ |

Each lab sees 50/50 in all three cases (`uniform`). When Bob reads directly,
even comparing both lists yields the same table for either of Alice's
settings. **A test that distinguishes the histories** uses direct readout
by Alice and mixing by Bob. The expected frequency of $(0,0)$ changes
from $7/16$ to $1/4$ with the copy (`memory`). Detecting this requires
comparing results. Alice alone cannot tell what Bob did.

### How many records suffice?

On each trial a draw independent of the source and settings decides
whether to make and retain a copy, with probability $r$. Average all
trials. For this source and these four readouts, the combination of
[Clauser, Horne, Shimony and Holt](https://doi.org/10.1103/PhysRevLett.23.880)
is

$$
S(r)=(1-r)\frac52+r\frac54=\frac52-\frac54r.
$$

For $r<2/5$ the score exceeds the local bound. What happens from $2/5$
onward? Satisfying a single inequality leaves this question open. We
can settle it by constructing **all 16 probabilities** from local responses.

1. The source shares two independent bits $s,c$ with $P(s=0)=5/8$ and
   $c$ fair. Alice returns $c\oplus(xs)$.
2. Bob returns $c$ with probability $(1+m_{ys})/2$ and the opposite bit
   otherwise. Rows in the matrix correspond to $y$ and columns to $s$.

$$
m=\begin{pmatrix}
1 & -1/3\\
(1-r)/5 & 5(1-r)/3
\end{pmatrix}.
$$

At the threshold the bottom right entry equals one. Below the threshold
it exceeds one and would require a probability greater than one. For
$2/5\le r\le1$ all responses are valid. For example, when $x=y=0$ the
correlation is $5/8-(3/8)/3=1/2$. Lean checks each probability
(`local_formula`) and proves that a local factorization with a finite
shared variable independent of the settings exists **if and only if**
$r\ge2/5$ (`local_iff`). When every trial has a copy, one shared bit
suffices for any walk preparation (`local_record`). The 40% threshold
is specific to this protocol. Reaching it does not imply that all
interference has disappeared.

### Where did the memory go?

In this calculation the information missing from the individual
distributions lies in how the signed entries combine with the record.
A dense table reserves $8NL^2$ integers for $N$ labels, two positions,
one bit and four port pairs. During this trip at most $4N$ entries are
nonzero before readout. This simulation cost leaves the physical storage
requirements of each system open.

Distance can grow with the table unchanged. At fixed distance a record
can change the table. Thus **these correlations alone cannot determine
distance**. The calculation also leaves open whether the physical carrier
is a relation or a more fundamental joint state. We supplied the rings,
clock and composition rule. How each laboratory produces its own outcome
still needs an explanation. The next test will compare a common source
with two independently prepared sources.

This protocol and its Lean proof are the project's work.
Try `python3 scripts/bell_flight.py --largo 17 --pasos 4 --registro 2/5`.
Change the last value to `39/100` and `41/100` to cross the threshold.

## Two sources and shared memory

> Stage III.6.4.B. Code in `IndivisibleStochasticMechanics/Examples/BellNetwork.lean`.
> [Experiment with all 64 probabilities](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/bell_network.py).

Alice, Bob and Charlie bring their records to the same table. They compare
their lists in pairs and find no correlations. When they use all three
lists together, they discover that reproducing the data with local
instructions would require coordination between the sources. How can
something disappear from **every** pairwise comparison?

We use the network of [Branciard, Rosset, Gisin and Pironio (2012), sections II and III](https://arxiv.org/abs/1112.4502).
One source sends a system to Alice and one to Bob. A second, independent
source sends one to Bob and one to Charlie.

```text
Alice  ←  left source  →  Bob  ←  right source  →  Charlie
 x, a                    b₀, b₁                    z, c
```

The outer labs choose direct readout or mixing. Their settings $x,z$ are
independent of the sources and of each other. Bob applies a fixed operation
to both inputs and records **two bits on the same trial**. We keep all
four central outcomes.

### From the walk to the three lists

Each source uses the initial preparation with probability $1/5$ and the
three-step walk with probability $4/5$. We chose this mixture to balance
the two signals we will measure. Five integer blocks suffice, two copies
of the pulse and the three walk sites.

$$
(p,q)=(1,0),(1,0),(1,1),(2,1),(-1,0).
$$

Their probabilities are $1,1,2,5,1$ divided by ten, proportional to
$p^2+q^2$. For every setting pair Lean checks that summing over the
outcomes gives the product law for the two source labels
(`independent_labels`). Independent preparation is a design assumption.

To compute the probability of outer results $a,c$, take row $a$ of the
left block after setting $x$ and row $c$ of the right block after $z$.
Call them $u$ and $v$. Our assumed composition assigns the central ports
the array $M_{ij}=u_i v_j$. Bob groups entries by parity $b_0$ and takes
their sum or difference according to $b_1$. This implements the Bell
basis readout of [Branciard et al.](https://arxiv.org/abs/1112.4502)
in integers. Write $\sigma(i)=(-1)^i$. Then

$$
F_b=M_{0,b_0}+\sigma(b_1)M_{1,1-b_0}.
$$

Sum $F_b^2$ over all 25 label pairs and divide by $800\cdot 2^{x+z}$.
Each source weighs 20, the central mixer doubles the weight and each
outer mixer does the same. This gives all 64 probabilities (`table`,
`law`) with $\eta=9/25$,

$$
P_\eta(a,b_0,b_1,c\mid x,z)=
\frac{1+\eta\,\sigma(a)\sigma(c)
[\sigma(b_0)+\sigma(x)\sigma(z)\sigma(b_1)]}{16}.
$$

Ignore Bob and each pair $(a,c)$ has probability $1/4$. Ignore either
outer lab and each remaining triple of bits has probability $1/8$
(`endpoints`, `left_center`, `right_center`). Yet at $x=z=0$ the probability
of four zeros is $43/400$, compared with $1/16$ for four independent coins.

### Which information can we discard?

Reverse the sign of the second row of $M$ before the central readout.
This preserves **every input square**, even with both labels known.
The sum and difference outputs exchange places. Four zeros now have
probability $1/16$ (`same_weights`, `swap`, `memory`). Keeping just the
squares after the intervention loses information needed for prediction.

Do we have to store the whole joint array? For this measurement we can
summarize each pair separately. For a given outer setting and outcome,
sum over the five labels on that side and store three integers,

$$
T=\sum(u_0^2+u_1^2),\qquad D=\sum(u_0^2-u_1^2),\qquad
K=\sum 2u_0u_1.
$$

$K$ retains the relative sign. Expanding the square and using independent
blocks gives (`contract`, `pairwise`)

$$
2\sum_{l,r}F_b^2=T_L T_R+\sigma(b_0)D_L D_R+\sigma(b_1)K_L K_R.
$$

The left triple is $2^x(10,6\sigma(a),6\sigma(a)\sigma(x))$. On the
right replace $x,a$ by $z,c$. This explains $9/25=(6/10)^2$. Storing
the complete input takes $25\cdot16=400$ integers per setting pair.
Two triples suffice for one probability, or 24 integers to cache all
eight triples. These are computational costs. The triples depend on the
settings and on the outcomes whose probability we seek. Sending them to
Bob during the trial would introduce communication.

### One common cause and two independent causes

Consider a specific physical explanation. Each source distributes
classical instructions to its two recipients. Alice uses $x$ and instruction
$l$, Charlie uses $z$ and instruction $r$, and Bob can combine $l,r$.
Each device can use private randomness. No messages pass between labs
during a trial. **Bilocality** requires independent instructions,

$$
P(a,b,c\mid x,z)=\sum_{l,r}\mu(l)\nu(r)
 A(a\mid x,l)B(b\mid l,r)C(c\mid z,r).
$$

For each setting pair, compute the average $E^y_{xz}$ of
$\sigma(a)\sigma(b_y)\sigma(c)$. The index $y$ selects a column from
Bob's list. The inequality of [Branciard et al., equations 21–23](https://arxiv.org/pdf/1112.4502#page=7)
reads

$$
I=\frac14\sum_{x,z}E^0_{xz},\quad
J=\frac14\sum_{x,z}\sigma(x)\sigma(z)E^1_{xz},\quad
\sqrt{|I|}+\sqrt{|J|}\le1.
$$

Why does independence matter? If Alice's mean responses at fixed instruction
are $A_0,A_1$, the absolute values of their half-sum and half-difference
add up to at most one. The same holds for Charlie. Independence bounds
$|I|$ by the product of their mean absolute half-sums and $|J|$ by the
product for the half-differences. The geometric mean of each pair is at
most its arithmetic mean (`budget`, `test_le`, `bilocal_bound`).

For our walk **$I=J=9/25$ and the sum of roots is $6/5$**.
This excludes every finite bilocal model of this form (`not_bilocal`).
Allowing a common cause gives an exact local explanation.

1. Each outer lab receives a mode and a mask, $(s,u)$ and $(t,v)$. Modes
   are fair and agree with probability $q$. Masks are independent fair
   bits, independent also of the modes.
2. Alice returns $u\oplus xs$ and Charlie returns $v\oplus zt$. Bob knows
   both instructions. If the modes differ he returns two independent fair
   bits. If they agree, bit $b_s$ equals $u\oplus v$ with probability
   $(1+w)/2$ and its opposite otherwise. The other bit is fair and independent.
3. These rules give $P_\eta$ with $\eta=qw/2$ (`linked_eq`). A single
   shared mode, $q=1$ and $w=18/25$, reproduces all 64 probabilities
   (`common`). This uses three shared bits in total and private randomness
   at Bob's lab. Independent sources have $q=1/2$ and choosing $w=4\eta$
   suffices whenever $0\le\eta\le1/4$ (`bilocal_iff`).

**A noise control.** With probability $r$ replace both central bits by
two independent fair coins. Keep the outer records and every trial.
Now $\eta=(1-r)9/25$. A finite bilocal model exists exactly when
$r\ge11/36$ (`noise_threshold`). This is the visibility threshold
$2\eta=1/2$ of [Branciard et al., section III](https://arxiv.org/abs/1112.4502)
applied to this preparation. The project contributes the walk realization,
the calculation with triples and the Lean verification.

Run `python3 scripts/bell_network.py --tabla` and repeat with
`--ruido 11/36`. The program compares all 64 probabilities in exact
arithmetic.

**Where does memory reside?** The three lists together contain information
that no pair of lists reveals. For prediction, the triples for each source
and the composition rule suffice. For separate outcome generation,
independent classical instructions fail. The choice between a relational
and a global physical carrier remains open, as does the mechanism producing
a definite outcome in each device.

## What would unification require?

Divide each channel by $\sqrt{W_t}$ and the mixer becomes
$\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$. We recover a known
quantum walk. The integers can grow without bound. We supplied the ring
and the clock. Why nature would choose these ingredients is still open.

- **Composition.** Two independent sources let us test local instructions.
  We still need to derive the signed product rule and explain how separate
  records arise. A stronger test should include operations outside this
  real family.
- **Matter and relativity.** We seek a family with a controlled low-energy
  limit. [D’Ariano and Perinotti](https://arxiv.org/abs/1306.1934) obtain
  Dirac dynamics in a regime of an automaton that assumes unitarity. We need
  to justify each assumption, bound the detector errors, introduce interactions
  and look for signs of a preferred frame.
- **Gravity.** A particle on a prescribed metric, as in
  [Arrighi, Facchini and Forets](https://arxiv.org/abs/1505.07023), provides
  a first check. Dynamical geometry requires rules for how matter changes
  causal relations and how these affect matter in return. Among other
  predictions, one law should recover the [clock in chapter 17](17-gravity.md)
  and the weak-field limit.

A discrepancy that vanishes under mesh refinement may be numerical error.
A claim of new physics needs an independently fixed physical scale and a
prediction that could rule the model out.

Which parts of this picture can we infer if we take away the coordinates?
[Chapter 20](20-pulse-geometry.md) compares two wirings with the same
recorded probabilities and different coherent returns.

## Exercises

1. Drop nonnegativity. Check that $s=1$, $g=2$ and $w(z)=z$ satisfy balance.
   Why does the probability interpretation fail?
2. Start with $(1,1)$ at site 0 of a seven-site ring. Compute $P_4(2)$
   and compare with discarding signs at every step.
3. Which weights would the rule $(a,b)\mapsto(a,b)$ admit? What does this
   tell us about the role of the mixer in the theorem?
4. Compute the tables of $M(1,1)$ and $M(1,-1)$ for settings 00 and 01.
   What information can you obtain with access to Alice’s record alone?
5. Show that $M(p,q)$ gives $S>2$ for $p>q>0$. What part of the preparation
   would need justification if you had only the original mixer?
6. At the third step, compute each site's contribution to the sum in
   `violation_iff`. What would change if you averaged the three sites equally?
7. Run the experiment with two sites and ten steps. Explain why a longer
   preparation time can never suffice on that ring.
8. For $L=8$, compare trips of two and four steps. Can you infer separation
   from the value of $S$?
9. At $r=2/5$, compute $P(0,0\mid 0,1)$ using the shared bits and again
   from the trial mixture. What information is missing if you see only one list?
10. Compute the frequency of four zeros if both central wires undergo
    a phase reversal. What happens to the three pairwise distributions?
11. In the local simulation keep $w=18/25$ and change $q$ from 1 to $1/2$.
    What are $I$ and $J$ now? Which information did the network lose?
