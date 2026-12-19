# 1. Why reformulate quantum mechanics

## The theory that works and that nobody understands

Quantum mechanics is the most predictively successful physical theory in history. Yet its
textbook formulation, that of Dirac (1930) and von Neumann
([1932](https://doi.org/10.1515/9781400889921)), has an awkward structure:

1. We represent a pure state by a unit vector $|\psi\rangle$ in a Hilbert space.
   A global phase, such as multiplying the whole vector by $-i$, leaves the
   physical state unchanged.
2. For a closed system we use Schrödinger's **unitary evolution**.
3. For an ideal projective measurement we use the **Born rule**
   ([Born, 1926](https://doi.org/10.1007/BF01397477)) to calculate probabilities
   and the **projection postulate** to assign a state once we know the outcome.
   For an orthonormal basis, the probability of outcome $i$ is
   $P(i)=|\langle i|\psi\rangle|^2$.

This is where the **measurement problem** arises. Why are there two laws of
evolution? What counts as a measurement? What does $|\psi\rangle$ represent?
Let's follow a single experiment through to the end to see how the questions fit together.

### How can a theory that predicts probabilities be deterministic?

Prepare a two-level system, a *qubit*, in $|0\rangle$. The other basis state is
$|1\rangle$. The Hamiltonian $H$ determines how the system evolves. For a
time-independent Hamiltonian, Schrödinger's equation and its solution are

$$i\hbar\frac{d}{dt}|\psi(t)\rangle=H|\psi(t)\rangle,\qquad
|\psi(t)\rangle=U(t)|\psi(0)\rangle,\qquad U(t)=e^{-iHt/\hbar}.$$

Take the example from [Chapter 6](06-indivisible-qubit.md). We choose units
with $\hbar=1$ and a Hamiltonian $H=\sigma_x$ that swaps the two basis vectors.
Applying it twice gives the identity, so the even powers in the exponential
give the cosine and the odd powers give the sine. We obtain

$$|\psi(t)\rangle=\cos t\,|0\rangle-i\sin t\,|1\rangle.$$

If we measure in this basis, the Born rule gives $P(1)=\sin^2 t$. Halfway
through, at $t=\pi/4$, both outcomes are equally likely. At $t=\pi/2$, if we
let the qubit evolve undisturbed, we get $1$ with certainty.

What do the four properties of this evolution mean?

- **Deterministic.** Given the initial state and $H$, there is a unique state
  at $t=\pi/4$, the superposition $(|0\rangle-i|1\rangle)/\sqrt{2}$. We can
  predict that state exactly even though we cannot predict the outcome of a
  measurement in this basis.
- **Continuous.** Change the time slightly and the vector changes slightly.
  In our example the sine and cosine pass through all intermediate values.
  The possible measurement outcomes remain discrete.
- **Reversible.** If you know the final state and how long it evolved under
  $H$, you can recover the initial state by applying $U(-t)$. The mathematical
  inverse can be difficult to implement in the laboratory.
- **Unitary.** Imagine rotating two arrows together. Their lengths and the
  angle between them stay the same. In Hilbert space the entire inner product
  is preserved, including its imaginary part. Writing $U^\dagger$ for the
  conjugate transpose of $U$, we have

$$U^\dagger U=UU^\dagger=I,\qquad
\langle U\phi|U\psi\rangle=\langle\phi|U^\dagger U|\psi\rangle
=\langle\phi|\psi\rangle.$$

Setting $\phi=\psi$ shows that the norm is preserved. This is why probabilities
still add up to one even as individual probabilities change. We also see that
$U^{-1}=U^\dagger$, so unitarity implies reversibility. The converse fails.
Doubling the length of each vector is invertible but changes the norm.
Continuity, in turn, describes how $U(t)$ varies with time.
[Chapter 5](05-born-representation.md) develops these ideas.

### What changes if we measure halfway through?

Repeat the experiment, this time measuring at $t=\pi/4$. For an ideal
measurement in our basis, the second rule of evolution tells us to assign
the corresponding state to the qubit once we know the outcome. This is
**collapse**.

$$\frac{|0\rangle-i|1\rangle}{\sqrt{2}}\longrightarrow
\begin{cases}
|0\rangle & \text{with probability }1/2,\\
|1\rangle & \text{with probability }1/2.
\end{cases}$$

The outcome is random and we idealize the update as a sudden jump. If you
got $0$, can you reconstruct the previous state? Both $|0\rangle$ and the
superposition above could have produced that outcome. Projection followed
by normalization loses information and in general cannot be inverted.
It therefore cannot be a unitary evolution of the qubit.

Now let the qubit evolve for another interval $\pi/4$ under the same $H$.
If you got $0$, the probability of ending in $1$ is $\sin^2(\pi/4)=1/2$.
If you got $1$, the probability of staying in $1$ is $\cos^2(\pi/4)=1/2$.
Even if you discard the intermediate record, the final probability is

$$P(1)=\tfrac12\cdot\tfrac12+\tfrac12\cdot\tfrac12=\tfrac12.$$

**Without the intermediate measurement we always got $1$. With it we get $1$
half the time.** Where did the other half go? Without a measurement the two
amplitudes for returning to $0$ cancel because
$(1/\sqrt{2})^2+(-i/\sqrt{2})^2=0$. When the apparatus leaves distinguishable
records, we add the probabilities of those alternatives. The difference
between adding amplitudes and adding probabilities will be central to Chapter 6.
In [Chapter 18](18-quantum-computing.md) we repeat the test with two gates
of a quantum computer.

### What counts as a measurement?

A detector can store an outcome in an empty laboratory. To see what this
requires, include the detector in the quantum system, as
[von Neumann (1932, Ch. VI)](https://doi.org/10.1515/9781400889921) did.
Let $|A\rangle$ be its ready state and $|A_0\rangle$, $|A_1\rangle$ two
distinguishable pointer positions. Writing two vectors side by side describes
the joint state of the qubit and apparatus. A reliable detector must satisfy

$$|0\rangle|A\rangle\longrightarrow |0\rangle|A_0\rangle,\qquad
|1\rangle|A\rangle\longrightarrow |1\rangle|A_1\rangle.$$

If the combined system is closed, its evolution is unitary and in particular
linear. Applying it to a sum means applying it to each term with its coefficient.
In our experiment this forces

$$\frac{|0\rangle-i|1\rangle}{\sqrt{2}}|A\rangle
\longrightarrow
\frac{|0\rangle|A_0\rangle-i|1\rangle|A_1\rangle}{\sqrt{2}}.$$

The final state is **entangled**. The pointer and qubit agree in each term,
yet the equation retains both terms. Add a camera and each term acquires
the corresponding photograph. How do we get from that sum to the single
photograph we find when we check a run?

**Decoherence** explains why interference between macroscopic records is so
hard to observe. Light scattered by the pointer, for instance, carries
information about its position into the environment. The more distinguishable
those traces are, the less interference we can observe in the system and
apparatus. This explains why in practice we can treat the records as classical
alternatives. The calculation alone does not select one of them
([Zurek, 2003](https://arxiv.org/abs/quant-ph/0105127),
[Myrvold, §4](https://plato.stanford.edu/entries/qt-issues/)).

### What does the quantum state represent?

If $|\psi\rangle$ completely describes the physical reality of an individual
system, the jump seems to call for a physical mechanism. If it expresses what
an agent expects to observe, it is natural for it to change with new information.
Even on that reading we still have to explain why installing a detector changes
the statistics when nobody checks the record.

Return to the pointer. Different proposals give different roles to the state
and the outcome ([Myrvold, §§3–4](https://plato.stanford.edu/entries/qt-issues/)).

- **Copenhagen.** In Bohr's account we describe the setup and the record in
  classical terms. The setup specifies which quantity we can attribute to
  the system in that experiment.
- **Many worlds.** In Everett's account the global state retains both terms.
  In each branch the observer records a definite outcome.
- **Bohmian mechanics.** In addition to the wave function there is an actual
  configuration of particles. The positions of the particles making up the
  pointer determine its reading.
- **Objective collapse.** Models such as that of Ghirardi, Rimini and Weber
  modify the dynamics so that superpositions of macroscopically distinct
  positions spontaneously collapse. In principle we can look for departures
  from unitary evolution.
- **QBism.** The state expresses an agent's personal expectations about the
  consequences of their actions. The agent updates them on experiencing an
  outcome ([Fuchs, Mermin and Schack, 2014](https://arxiv.org/abs/1311.5253)).

In [Chapters 9](09-measurement-and-born-rule.md) and
[10](10-collapse-and-decoherence.md) we will return to the pointer with
another question. If the apparatus always has a definite configuration,
how do we recover quantum probabilities, including the difference between
measuring the qubit and leaving it alone?

## Barandes' proposal

Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778),
[Barandes, 2025](https://arxiv.org/abs/2507.21192)) proposes to turn the usual order
around. In our words:

> A quantum system **is** a system that, at each instant, is in a definite configuration
> (one of the possible $i \in \mathcal{C}$), and that jumps between configurations at
> random following *ordinary* probabilistic laws.

What is not ordinary is the kind of law. In a Markov process, the probability of going
from $j$ at time $0$ to $i$ at time $t$ can be decomposed through any intermediate time
$t'$:

$$\Gamma(t \leftarrow 0) = \Gamma(t \leftarrow t')\,\Gamma(t' \leftarrow 0).$$

Barandes works with processes in which this decomposition does **not** exist in general.
He calls these processes **indivisible**. The laws only say how to condition on the
initial time, not step by step.

Barandes' central result, the **stochastic-quantum correspondence**
([Barandes, 2023a](https://arxiv.org/abs/2302.10778),
[Barandes, 2023b](https://arxiv.org/abs/2309.03085)), says the following:

- Every unitary family with $U(0)=\mathbb 1$ defines a generalized stochastic
  process by $\Gamma_{ij}(t)=|U_{ij}(t)|^2$. It can be indivisible.
  If $U(t)=\mathbb 1$ for all $t$, every time is a division event.
- In finite dimensions every generalized stochastic process admits a
  unitary realization on a possibly larger space, as we will see in
  [chapter 8](08-stochastic-quantum-theorem.md).

The correspondence reproduces transition probabilities from the initial
preparation. Predicting records at several times requires specifying how
we obtain them, as we will see in [chapter 13](13-what-a-process-remembers.md).

Barandes gives the stochastic formulation the following interpretation.

- The wave function is no longer a physical object and becomes a calculational tool.
- There is no collapse as a physical process: measuring is updating ordinary
  probabilities.
- Interference, entanglement and non-commuting observables **emerge on their own** from
  indivisibility.

## What formalization adds

This section is the motivation of this project, not of Barandes.

The correspondence is a precise mathematical claim, and so it can be verified. There are
three reasons to do it in Lean:

1. **Rigor.** In the foundations of physics it is easy to slip in assumptions without
   noticing. Lean forces every hypothesis to be written down.
2. **Collaboration.** We can check someone else's proof on our own machines
   and review together whether the statement captures the physical question.
3. **Extension.** To take the theory further (continuous spaces, fields, relativity), a
   solid base is needed. Each new result builds on the earlier ones, which are already
   verified.

## What this theory is not (yet)

It pays to be honest. Barandes himself presents his formulation as empirically equivalent
to quantum mechanics: as formulated, indivisible stochastic mechanics **makes the same
predictions** as quantum mechanics. So "replacing" quantum mechanics today means replacing
its *ontology*, that is, what exists according to the theory, not its predictions. If
there is new physics, it will show up when exploring the edges: which processes are
physically admissible, what happens with multi-time statistics, how the theory fits with
relativity. That is what Part IV is about.

## Reading

- J. A. Barandes, *The Stochastic-Quantum Correspondence*,
  [arXiv:2302.10778](https://arxiv.org/abs/2302.10778); Philosophy of Physics 3(1): 8
  (2025). The core text.
- J. A. Barandes, *Quantum Systems as Indivisible Stochastic Processes*,
  [arXiv:2507.21192](https://arxiv.org/abs/2507.21192); Stud. Hist. Phil. Sci. 119,
  102213 (2026). A shorter, more conceptual version.
- J. A. Barandes, *The Stochastic-Quantum Theorem*,
  [arXiv:2309.03085](https://arxiv.org/abs/2309.03085). The theorem in detail.
