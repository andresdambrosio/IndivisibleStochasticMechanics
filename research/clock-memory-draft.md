# Markovian clock records from a four-site quantum walk

Working research note · 21 December 2026 · revision f65441a. Section 5 distinguishes the formal statements from the full-record calculation. Independent review is pending. No priority claim.

## Abstract

A binary clock record can have independent increments even when position fails a stochastic factorization test between successive ticks. For two antipodal preparations of a four-site Hadamard walk, one extra position test detects every positive probability of leaving the internal channel unresolved. Its optimal worst-case prediction error from the cut distribution is half this probability. For a specified larger query set, we prove an exact classical memory cost of eight states including position. The lower bound allows stochastic encoding and decoding. The upper bound reproduces every finite measured path. With the site supplied, we obtain the exact minimax errors $1/2,1/4,(5-\sqrt{17})/8,0$ for one to four private-randomness labels and an immediate choice between two internal queries. With public histories the same minimax curve holds over finite adaptive trees for a single initial encoding. Repeated encoding can instead make record error approach one.

## 1. From a monitored walk to an ordered record

Use the four-cycle with internal amplitudes $(a,b)$ mixed to $(a+b,a-b)$ before the two outputs move right and left. Normalizing squared amplitudes accounts for the common factor two in the weight per step. The four-step antipodal transfer is known from [Yalçınkaya and Gedik, table 2](https://arxiv.org/abs/1407.0689). We monitor return to a two-channel site as in [Bourgain et al.](https://arxiv.org/abs/1302.7286), separating clockwork and register as in [Silva et al.](https://arxiv.org/abs/2306.01829).

Start localized at either even site. After two steps the local and opposite pairs are $(a-b,a+b)$ and $(a+b,b-a)$. Each carries half the total weight. Either outcome of a site measurement leaves another localized packet. Retain an origin click independently with probability $\eta$. Even resetting on physical clicks preserves the localized family. Conditioning on the first physical branch and inducting on the suffix gives $P(w)=(\eta/2)^k(1-\eta/2)^{n-k}$ for each particular word with $k$ ones in $n$ blocks. No binomial coefficient appears. The same proof applies to any closed family of instrument states with a common one-symbol law.

## 2. A position cut can fail while the record is independent

Use channel $(1,0)$ at site 0 or 2, with no active reset. Position at step two is uniform on the even sites. A common stochastic postprocessing of identical columns must preserve equality, the [Barandes](https://arxiv.org/abs/2302.10778) test restricted to these preparations. In the free walk, step four contradicts equality. With a position projection at step two, the conditional internal signs route both outcomes to site 1 from start 0 and to site 3 from start 2 at step three. This test ends the run.

Randomly resolve the internal channel as well with probability $1-r$. Discard the measurement output. Full resolution produces the same uniform mixture of four site-channel basis packets for both starts. Thus all later free position columns agree if $r=0$. At step three the respective probabilities of site 1 are $(1+r)/2$ and $(1-r)/2$. This proves necessity too. Their midpoint minimizes worst absolute error among predictors given only the common position distribution. The value is $r/2$.

[Taranto et al.](https://arxiv.org/abs/1805.11341) study instrument-dependent memory. [Taranto, Elliott and Milz](https://arxiv.org/abs/2204.08298) already establish hidden memory phenomena under substantially different tests. The above witness alone admits a classical simulator storing the start bit. It does not rule out classical memory or demonstrate autonomous time.

## 3. Exact classical state count for additional queries

**Protocol.** At an even boundary the preparer can supply either even site and any of four normalized rays $Z_+=(1,0), Z_-=(0,1), X_+=(1,1)/\sqrt2, X_-=(1,-1)/\sqrt2$. All eight are accessible by conditioning the first two-step measurement on its outcome with either resolution and either antipodal start. Allow repeated two-step blocks ending in position measurement, optionally resolving the channel. Allow terminal tests of current position, current channel, or position after one further step. The terminal query is chosen after encoding. The simulator is a classical probability distribution on a finite alphabet with stochastic transitions and readouts. All preparation-dependent information, including the site, must pass through that alphabet. No correlated side information is available to the reader.

**Upper bound.** Eight states suffice. Store the site and ray. The two maps of section 1 preserve the four rays up to scale and global sign. Sample a branch with probability one half, update the pair by its map, and if resolving the channel sample according to the squared components and replace by the corresponding basis ray. This yields the correct state for the next query on every positive branch. Terminal readouts use the stored pair. Independent loss and active reset can be added locally.

**Lower bound.** States used at different sites have disjoint supports because current position is a deterministic test. Fix one site. Consider the two probabilities of channel zero and of reaching its right neighbor after one step. In the displayed ray order the points are $(1,1/2),(0,1/2),(1/2,1),(1/2,0)$. Each classical state supplies a point in the unit square. For a preparation with mean response $(1,1/2)$, every label used must have first response one and at least one must have second response strictly below one. Going around the boundary, the four preparations therefore require witnesses in

$$
\{z=1,x<1\},\quad \{x=1,z>0\},\quad \{z=0,x>0\},\quad \{x=0,z<1\}.
$$

These half-open sides are pairwise disjoint, including at corners. This is the support argument formalized by `witness` and `unique_side`. Compare the fooling-set method in [Fiorini et al.](https://arxiv.org/abs/1111.0444). Hence four states per site are necessary even with randomized encoding and decoding. The two sites give eight, or three bits of fixed-length storage.

**Limits.** This argument charges the site to memory. A publicly supplied site changes the bound to four internal labels. The menu allows channel queries and conditional preparations beyond section 2. The result does not apply to the tick stream alone. The encoder and reader may each randomize privately. A free shared seed would invalidate the single-response-per-label premise. For the internal terminal tests alone, share a fair bit $h$, send one bit $m$, and answer the two tests by $m$ and $m\oplus h$. Set $m$ to make the deterministic response correct. The other response is fair. This comparison concerns one terminal query only.

## 4. Sharp approximate cost of the immediate internal tests

Let $D$ consist of the four midpoints of the unit square. At known site, a decoder label $i$ gives two probabilities $p_i$ in this square. A randomized encoder assigns weights $w_{ai}$ to the labels for preparation $a\in D$, with nonnegative entries summing to one for each preparation. No seed passes separately to the reader. The query arrives after encoding. Write

$$
E_n=\min_{p,w}\max_{a\in D}\left\|\sum_{i=1}^n w_{ai}p_i-a\right\|_\infty.
$$

**Theorem.** $E_1=1/2$, $E_2=1/4$, $E_3=d=(5-\sqrt{17})/8$, and $E_n=0$ for $n\ge4$.

**Construction.** Take the center for one label, the diagonal corners with mixtures giving the quarter and three-quarter points for two, and the four target points for four. Extra labels can be ignored. For three, put $t=1/2-d$, $q=1/2-2d$. The equation $8d^2-10d+1=0$ gives $qt=d$. Use the triangle with vertices $(0,0),(1,q),(q,1)$. Its lower edge contains $(t,d)$, approximating $(1/2,0)$. Its descending edge contains $(1-d,t)$, approximating $(1,1/2)$. Reflection across the diagonal handles the remaining preparations.

**Optimality.** A single response must approximate zero and one. For any direction $(u,v)$ the width of the target set is $\max(|u|,|v|)$. In a normal direction to the segment joining two responses, both endpoints project to the same value, so twice the maximum projection error must cover this width. The required coordinate error is at least $1/4$.

Suppose a triangle attains error strictly smaller than $d$. For every nonzero direction its support relative to the center must strictly exceed

$$
\frac12\max(|u|,|v|)-d(|u|+|v|)>0.
$$

This follows by projecting the mixture for the extremal target. Radial extension to the square boundary preserves that strict inequality. Two vertices lie on parallel sides or on one side. In the latter case extend the pair to the endpoints of that side. By square symmetries take the vertices as $(0,a),(1,b),(c,h)$ with $h\ge a+(b-a)c$.

The support test with normal $(b-a,-1)$ gives $(a+b)/2<d(1+|b-a|)$, hence $a+b<d/t=q$. For the left side, use normal $(a-1,c)$. The triangle satisfies $c(x-a)\le(1-a)z$ in response coordinates $(z,x)$. The strict support inequality, using just the left target, requires $c(t-a)<d(1-a)$. Thus $(c-q)(t-a)<a(q-d)$. Since $t-a>d$, this implies $dc<dq+a(q-d)$, including the case $c<q$. Reflection gives $d(1-c)<dq+b(q-d)$. Summing would give $d<2dq+q(q-d)=d$, a contradiction.

**Scope.** This is a one-query minimax theorem with known site. Three labels are fewer than four but still require two fixed-length bits. The conditional prediction and joint record objectives require a sequential argument.

## 5. Initial encoding and repeated compression

**Resources.** The observer knows the starting site, subsequent sites, settings and any resolved channels. The preparer transmits one label before the protocol. No preparation information bypasses the encoder. Public record storage and computation are free. Protocols are finite binary trees. A site node advances by one two-step block and reports stay or switch. A channel node resolves the current channel. Neighbor tests terminate. Every choice can depend on previous public outcomes.

**Proposition.** Given responses $p=(z,x)$ and $p'=(z',x')$, the supremum over protocols of the [total variation distance](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=63) between their transcript laws is $\|p-p'\|_\infty$. This norm controls every continuation on common positive histories. The worst future discrepancy equals the original norm until channel resolution and vanishes thereafter.

**Proof.** The stay and switch updates are $(1-x,z)$ and $(x,1-z)$, respectively. The site outcome is fair regardless of input. Both maps preserve the norm of differences. At a channel node the two posterior pairs are $(1,1/2)$ and $(0,1/2)$, depending solely on outcome. For a fixed event of interest, terminal event probabilities are constants, coordinates or their complements. At site nodes the event probability is the average of two continuation probabilities. At channel nodes it is $zA+(1-z)B$, where $0\le A,B\le1$ are continuation probabilities independent of the input. Thus its change is bounded by $|z-z'|$. Induction bounds every event and proves affinity in the initial pair. An immediate test attaining the larger coordinate difference supplies equality. Conditioning on a common prefix factors out its mass and leaves the updated pair. Histories impossible in either model are excluded from this conditional comparison.

A mixture of decoder points therefore induces the transcript law for their mean. Section 4's constructions attain their immediate bounds for every finite tree. Any competing decoder must answer immediate queries, so the same minima hold. Decoder points throughout the square are classical response parameters and need not be physically preparable rays.

**A contrasting policy.** Prepare a basis ray. Inspect the site twice over four steps, resolving the channel only on the second inspection. The channel flips precisely when the final site equals the starting site. The same identity applies relative to the most recently observed channel for every new cycle. Retaining that channel gives exact continuation. Alternatively, re-encode it each cycle using the section 4 construction with fresh independent coins and predict only from the new label and the site record within this cycle. Both basis rays have absolute channel error $e=E_n$ under those encoders. Conditional on each site pair the probability of violating the ideal rule is exactly $e$.

For $k\ge1$ cycles the violation flags under this policy are independent Bernoulli variables. The probability of at least one violation is $1-(1-e)^k$. On a history allowed by the ideal law the ratio of simulated to ideal mass is $(1-e)^k$, since the site outcomes have the same uniform probabilities throughout. All additional mass lies outside ideal support. This proves equality with total variation of the complete record. With one initial encoding the corresponding ratio is $1-e$ and distance is $e$. These are properties of the two specified policies. Repeated loss is avoidable when the resolved channel is freely available. The optimal simulation cost with a bounded rolling memory and restricted record access remains open.

## Reproduction

At [revision f65441a](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/commit/f65441a) run `lake build --wfail`, `python3 scripts/check_trusted.py`, `python3 scripts/clock_memory.py` and `python3 scripts/clock_alphabet.py`. Sections 1–2 use `ISM.ClockMemory`. Section 3 uses `ISM.ClockAlphabet`. The theorem `minimum` handles the immediate tests, `reachable` establishes access to each preparation, `public_site` bounds the internal alphabet and `path_law` proves joint probabilities for every finite history and terminal query. A path fixes the measurement choices along its branches. Summing the disjoint leaves gives the result for any finite adaptive query tree. The independent fraction calculation checks 32,576 conditional terminal probabilities over 8,144 positive paths through depth four, including empty paths.

In `ISM.ClockError`, the statements `one`, `two`, `three` and `four` certify minima, including attainment. Run `python3 scripts/clock_error.py` to verify the encoders by arithmetic in $\mathbb Q(\sqrt{17})$. The four exact claims concern alphabet sizes one through four. Padding above four is immediate on paper.

In `ISM.ClockSequence`, `sequential_iff`, `conditional` and `remaining` cover the event and conditional bounds. `turn_update`, `bridge` and `from_packet` link these calculations to the walk. For repeated compression `cycle_error` computes the two-block response, and `repeated_bound` and `repeated_sharp` treat the independent flag law. The reduction of the full record to flags is the paper argument in section 5. Run `python3 scripts/clock_sequence.py` for 960 exact joint-law comparisons and 24,480 conditional checks, plus enumeration of up to four cycles with two labels.

For a separate enumeration of reachable labels, run `python3 -B research/clock-memory-rays.py` from the repository root in the checkout containing this note.

### Literature checks for section 3

The original geometric interpretation via a diamond inside a square belongs to the family of nested polygon problems. Compare [Fawzi and Parrilo, §2.7.2](https://arxiv.org/pdf/1404.3240#page=21). Here the same encoding must serve both binary queries, with normalized responses for each classical label. The terminal channel and direction tests are the Z and X statistics of a restricted qubit. Compare [Hazra, Saha and Chakraborty](https://arxiv.org/abs/2612.18586), whose distinguishability question differs from exact alphabet size. Neither reference establishes priority for this clock protocol. Treat section 3 as a worked model until that comparison is complete.
