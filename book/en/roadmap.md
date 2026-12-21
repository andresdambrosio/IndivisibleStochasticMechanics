# Research roadmap

**Can one discrete law predict records, compose independent systems and
generate the clocks and geometry we use to measure them?**

We can represent the experiments studied so far using stochastic
processes. For a qubit with restricted controls we can also calculate
the future from two probabilities. We still supply extra rules to combine
systems and propagate signals. The priority is to learn which rules we
can derive and how to detect missing information.

This overview adds the four controls and monitored clock to the [review through III.6.4.D](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/tree/88074d43dc75d7f8ff4bc84f39b3e5e71782bd7c).
The [technical roadmap](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md)
retains the tasks and sources by stage. The [Spanish research proposal](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/PROPUESTA.md)
develops the assumptions and calculations.

## What we proved and what remains

The 25 primary milestones in I and 73 in II are complete. These counts
exclude subtasks and transfers. The scope of each proof matters more
than the number of checked boxes.

### I and II · The correspondence and its physical tests

| Verified result | Limit of the conclusion |
|---|---|
| [Barandes' correspondence](08-stochastic-quantum-theorem.md). In finite dimensions every stochastic matrix has a unitary realization with an environment. For a single matrix of size $N$, an environment of $N$ states suffices and is necessary in the worst case. | We fix the initial environment. Transitions from the initial time leave correlations between times and responses to interventions open. |
| [Measurement](09-measurement-and-born-rule.md), [decoherence](10-collapse-and-decoherence.md) and [composite systems](11-composite-systems.md). Models of apparatuses, records, division events, no signalling and Bell bounds. | The construction uses a composition rule. The physical mechanism producing separate records remains open. |
| [Identical particles](14-identical-particles.md), [operators](15-infinite-dimensions.md) and [the continuum](16-processes-on-a-continuum.md). Oscillator, free particle, completeness of Coulomb Sturmians and hydrogen spectrum with spatial multiplicity $n^2$ for bound levels. | The topological part of exchange, absolute continuity of its continuous part and the limit of a discrete rule remain separate questions. |
| [Circuits](18-quantum-computing.md). Partial and adaptive readout, Deutsch–Jozsa, Grover, Fourier and Shor for finding a proper divisor. | The cost uses the operations specified in the chapter. Simulators still need comparison at equal precision, including preparation, calibration and sampling. |

### III and V · From representation to prediction

| Question | Evidence and next test |
|---|---|
| What does the process remember? | In [chapter 13](13-what-a-process-remembers.md), two field histories give identical transition probabilities up to a cut and different results after the same continuation. Unrestricted futures require the conditional states. Restricted controls can require less. |
| What does that memory cost? | The five [III.0 tests](13-what-a-process-remembers.md) include a two-test predictor and a lower bound of $K-1$ states for $K$ exact probabilities of a specified rotation using a homogeneous Markov chain with fixed readout. A comparison in bits and time at fixed error remains open. |
| What happens under composition? | For two Fourier circuit probes the complete intermediate distribution agrees and the outputs have disjoint supports. The optimal common total variation error is $1/2$. One bit selects between the two laws if we already know them. Generating them through a common update remains open. |
| Where is the information? | In [chapter 19](19-integer-walk.md), three sites and three steps give CHSH $5/2$. In a separate test two sources give $6/5$ against the bilocal bound of 1. Two triples per query reproduce the joint calculation. They still depend on the settings and outcomes queried. |
| Which geometry do pulses reveal? | [Chapter 20](20-pulse-geometry.md) recovers distances with unit links and full access. Affine clocks and unequal stable delays allow us to identify relative rates, possible influence and indispensable links. One-way times can remain ambiguous. We supply the links and clocks. |

The bit used to represent complex amplitudes with real numbers in chapter 12, the bit distinguishing two Fourier probes
and the port record of chapter 19 serve different purposes. Comparing
two descriptions requires specifying the same controls, accounting for
shared data and including the cost of generating each output.

### The common question

The qubit predictor assumes a state space and a rotation rule. The Bell
network assumes a rule for combining sources. The pulse map assumes
routes and clocks. Each model gives exact predictions within its scope.
**The decisive test is to keep the same preparation, update rule and
description of records when we change the control.** If every change
requires supplying the answer again, the model still lacks autonomy.

Stage V also asks whether the complex structure can be dispensed with.
Rewriting equations in real numbers can retain all phase information.
Testing this hypothesis requires specifying which operations are allowed
and accounting for every shared resource.

## One experiment, four controls

**Verified model.** We use the [two histories of chapter 17](17-gravity.md#two-histories-a-clock-could-distinguish).
A classical source starts with either sign with equal probability.
It keeps its sign with probability $q$ and switches with probability
$1-q$. In each interval the sign sets a relative phase $+\alpha$ or
$-\alpha$ on a probe. The probe starts in $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$.
We ask whether it returns to this state. The intermediate control acts
only on the probe.

Lean proves all four entries. We combine [Hahn's echo idea](https://doi.org/10.1103/PhysRev.80.580)
with the comparison of interventions in [Pollock et al.](https://arxiv.org/abs/1801.09811).

| Action between intervals | Return probability | At $\alpha=\pi/4$ and $q=1$ |
|---|---:|---:|
| Leave the probe alone | $1-q\sin^2\alpha$ | $1/2$ |
| Swap the levels with $X$ | $1-(1-q)\sin^2\alpha$ | $1$ |
| Measure in the $0,1$ basis and discard the result | $1/2$ | $1/2$ |
| Prepare the probe again in $\lvert+\rangle$ | $\cos^2(\alpha/2)$ | $(2+\sqrt2)/4$ |

Swapping the levels reverses the relative phase accumulated in the
first interval. Histories that added their phases now cancel them.
The source stays 50/50 in each interval separately. Setting $q=0$
exchanges the first two results of the example. At $q=1/2$ they agree.
If $\sin\alpha=0$, none of these readouts determines $q$.

[Chapter 13](13-what-a-process-remembers.md#four-controls) derives the update,
the missing correlation and the error bounds. The source is classical.

[Echo between two ticks](13-what-a-process-remembers.md#echo-between-two-ticks) compares four controls with independent and repeated waits.

[Independent ticks and position memory](20-pulse-geometry.md#independent-ticks-and-position-memory) shows that a memoryless record can coexist with a nondividing position cut. One classical bit explains the test between ticks.

[Eight classical states](20-pulse-geometry.md#eight-classical-states) gives the cost for a larger set of tests. With a known site four internal states are necessary. [Memory and precision](20-pulse-geometry.md#memory-and-precision) gives the sharp error for two immediate queries. [When errors accumulate](20-pulse-geometry.md#when-errors-accumulate) distinguishes one initial encoding from repeated compression. The cost of record access remains open.

## Where to go next

1. **Vary the sign during the wait.** Can we distinguish autonomous
   source memory from clock uncertainty?
2. **Extend prediction to two systems.** Require a rule generating
   all 64 probabilities of the Bell network and predicting an additional
   setting fixed before calibration. Compare pair data, a joint state and
   a real representation with a shared bit. Audit source independence.
   Testing sensitivity to complex phases requires going beyond the
   present real readouts.
3. **Measure computational cost.** Generate the Fourier probe laws
   from the circuit. Compare against permutations, cancelling Hadamard
   pairs and Clifford circuits. Separate computing a probability from
   producing samples. Large division defects also occur in circuits that
   are easy to simulate.
4. **Recover matter.** In parallel, fix two modes on a ring, detector
   windows and physical time. Bound the change in probabilities under
   grid refinement. Separate mesh, truncation, preparation and rounding.
   Move to the oscillator and hydrogen once we have a transferable bound.
   Interactions, fields and a common relativistic limit remain to be derived.
5. **Test a new law.** Work on a [clock in a fixed geometry](17-gravity.md)
   can start now, following [Zych et al.](https://arxiv.org/abs/1105.4531).
   Unification would require a law for the response of geometry to matter
   and of matter to geometry. Require conservation, causal consistency,
   the weak-field limit and a measurable difference with parameters fixed
   in advance. If the difference disappears under refinement or calibrated
   noise reproduces it, state which alternatives remain indistinguishable.

## IV · Checking the evidence

At `baa026d`, 1,035 declarations in [TRUSTED.md](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/TRUSTED.md)
awaited human review. Lean checks the consequences of the definitions.
Checking that those definitions express the physical question is another
task. Start with the process, dilation, division, predictor, independence
of sources and clocks. Continue external replication, documentation and
Mathlib contributions in parallel.

The [full plan](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md)
also retains minimal environments, time homogeneity, thermodynamics,
field theory, topology, representation freedom and causal locality.
The proposed order of work is the project's recommendation. An
impossibility proof or equivalence under precise assumptions can also
settle a question.
