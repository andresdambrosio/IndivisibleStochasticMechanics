# 18. Quantum computing: two gates that cancel

> Code: `IndivisibleStochasticMechanics/Quantum/Circuit.lean`,
> `Quantum/CircuitReadout.lean`, `Examples/DoubleHadamard.lean`,
> `Examples/CircuitGates.lean` and `Examples/BellCircuit.lean`

I give you a bit, $0$ or $1$. You prepare a qubit in that state and apply
the same gate twice. Read the qubit at the end and you recover the bit with
certainty. Read it halfway through as well and the final answer is right only
half the time. How can the second gate recover a difference that seemed to
disappear?

## Two ways to run the experiment

Use the Hadamard gate from [Chapter 11](11-composite-systems.md)
([Nielsen and Chuang, ch. 1 and 4](https://doi.org/10.1017/CBO9780511976667)).
Here $H$ denotes a gate. In [Chapter 6](06-indivisible-qubit.md) we used
the same letter for the Hamiltonian.

$$H=\frac{1}{\sqrt{2}}\begin{pmatrix}1&1\\1&-1\end{pmatrix},
\qquad H^2=I.$$

The first gate produces $(|0\rangle+|1\rangle)/\sqrt{2}$ on input $0$
and $(|0\rangle-|1\rangle)/\sqrt{2}$ on input $1$. Measuring in the
configuration basis gives the same probabilities in both cases. The relative
sign differs. The second Hadamard turns that difference into a reading.

Follow the two amplitudes leading from $0$ to $1$. Without an intermediate
record they add before we compute the probability,

$$P(1\mid 0)=|H_{10}H_{00}+H_{11}H_{10}|^2
=\left|\tfrac12-\tfrac12\right|^2=0.$$

If an apparatus records the intermediate bit in two distinguishable states,
ignoring the pointer leaves two probabilities to add. This is the rule we
proved in [Chapter 10](10-collapse-and-decoherence.md).

$$P_{\mathrm{meas}}(1\mid 0)=|\tfrac12|^2+|-\tfrac12|^2=\tfrac12.$$

| Protocol | Final probability of 0 on input 0 | Final probability of 0 on input 1 |
|---|---:|---:|
| Two Hadamards without a record | 1 | 0 |
| Ideal intermediate record, reading discarded | 1/2 | 1/2 |
| Sample a bit using each gate's probabilities | 1/2 | 1/2 |

In [Chapter 1](01-motivation.md) the undisturbed evolution swapped the inputs.
Here it returns them intact. In both cases the intermediate probabilities
alone lost a distinction that reappears at the end.

## Could another stochastic rule work?

Write $B(U)_{ij}=|U_{ij}|^2$. Applying [Barandes' correspondence](https://arxiv.org/abs/2302.10778)
to the accumulated gates gives three matrices,

$$\Gamma_0=I,\qquad \Gamma_1=B(H)=J=\frac12
\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad \Gamma_2=B(HH)=I.$$

Proving $J^2=J$ rules out gatewise sampling. To rule out **every** rule on
the intermediate bit, look at the columns. In $\Delta J$ they coincide for
any matrix $\Delta$. In $I$ they differ. Hence no rule common to both inputs
can satisfy $\Delta J=I$. If you were allowed to remember the initial bit,
you could just return it. That simulator would have extra memory.

## From a circuit to a process

In Lean a list stores the gates in execution order. After $k$ steps the first
gate acts on the right of the product,

$$U_0=I,\qquad U_k=G_k\cdots G_1,\qquad \Gamma_k=B(U_k).$$

To use the real-valued clock of [Chapter 4](04-indivisible-processes.md)
we hold each product until the next integer and the last one forever.
This convention describes the cuts between gates. The dynamics inside
a gate lies outside this model. `Circuit.division_iff` proves it suffices
to check factorizations at later integer cuts. Each cut can use its own matrix.

## How far off is the best simulation?

Apply a Hadamard to each of $n$ qubits in parallel. Repeat the layer.
There are $N=2^n$ possible inputs. By the product rule of Chapter 11 every
column is uniform after the first layer. The second layer restores the
complete input.

Compute the [division defect](10-collapse-and-decoherence.md) at the cut
between the layers. Any processing of the intermediate register gives the
same distribution $q$ for all inputs. On input $j$ the correct output is
concentrated at $j$. The total variation distance is the probability of error,

$$d_{\mathrm{TV}}(\delta_j,q)=\tfrac12\left(1-q_j+\sum_{i\ne j}q_i\right)=1-q_j.$$

Some coordinate of $q$ is at most $1/N$. The worst error is therefore at
least $1-1/N$. Keeping the uniform distribution attains that bound. Between
the layers the identity suffices, and after the second layer nothing changes.
This also settles the supremum over all later times,

$$\boxed{\delta(1)=1-\frac{1}{2^n}}.$$

For one qubit the defect is $1/2$. For ten it is already $1023/1024$. Yet a
simulator that knows this circuit can return the input without computing any
amplitudes. **A defect close to one is compatible with easy classical
simulation.** The complexity of simulating general circuits remains a separate
question. For comparison, [Aaronson and Gottesman](https://arxiv.org/abs/quant-ph/0406196)
study efficient simulation for a whole family of stabilizer circuits.

## Making a phase visible

Between the Hadamards insert a gate that changes the phase of $|1\rangle$.

$$P_\theta=\operatorname{diag}(1,e^{i\theta}),\qquad B(P_\theta)=I.$$

For input $0$ the two outcomes just before the second Hadamard remain
equally likely at every angle. Follow the amplitudes through the last gate.

$$\frac{|0\rangle+e^{i\theta}|1\rangle}{\sqrt2}
\xrightarrow{H}
\frac{1+e^{i\theta}}{2}|0\rangle+
\frac{1-e^{i\theta}}{2}|1\rangle.$$

$$P(0\mid 0)=\left|\frac{1+e^{i\theta}}2\right|^2
=\frac{1+\cos\theta}{2}.$$

If an apparatus records the bit in the computational basis just before the
last $H$, each alternative gives $0$ with probability $1/2$. Discard the
record and the result is independent of the angle.

| Angle | Return without a record | Return with a record |
|---|---:|---:|
| $0$ | 1 | 1/2 |
| $\pi/2$ | 1/2 | 1/2 |
| $\pi$ | 0 | 1/2 |

In particular, $P_\pi=Z$ and $HZH=X$. The phase turns a circuit that returns
the input into one that flips it. The three individual gate probability
matrices are identical across the two experiments.

## What if you read only part of the register?

To place a gate on one qubit, split its label off from the rest of the
string. The gate acts on that bit and leaves the others untouched. The same
construction works for two distinct positions, even far apart.

Start with visible input $j$ and auxiliary qubits set to $0$. Call the first
block, including preparation, $U$ and the second $W$. To find the probability
of reading $i$, sum over auxiliary outputs $e$.

$$P(i\mid j)=\sum_e |(WU)_{(i,e),(j,0)}|^2.$$

When does multiplying the probability matrices of the two blocks give the
same answer? For this input and output, exactly when the interference from
[Chapter 6](06-indivisible-qubit.md) sums to zero,

$$\sum_e \big[B(WU)-B(W)B(U)\big]_{(i,e),(j,0)}=0.$$

The product uses **full** registers at the cut. Discarding auxiliary bits
before applying $W$ could lose information that $W$ uses. The sum can vanish
even when individual terms are nonzero.

## Reading a Bell pair one bit at a time

Return to [Chapter 11](11-composite-systems.md). Apply $H$ to the first
bit, then CNOT, which flips the second bit when the first is $1$.

$$|00\rangle \xrightarrow{H\otimes I}
\frac{|00\rangle+|10\rangle}{\sqrt2}
\xrightarrow{\mathrm{CNOT}}
\frac{|00\rangle+|11\rangle}{\sqrt2}.$$

For a $Z$ readout, read both bits directly. For an $X$ readout, first apply
$H$ to each bit. A check mark means an apparatus recorded both bits in $Z$
immediately after CNOT and we discarded the result.

| Final basis | Intermediate record | 00 | 01 | 10 | 11 |
|---|---|---:|---:|---:|---:|
| Z | — | 1/2 | 0 | 0 | 1/2 |
| Z | ✓ | 1/2 | 0 | 0 | 1/2 |
| X | — | 1/2 | 0 | 0 | 1/2 |
| X | ✓ | 1/4 | 1/4 | 1/4 | 1/4 |

In the $X$ basis, what changes if you read only the first bit? To get
$0$, add the $00$ and $01$ columns. Without a record you gain $1/4$ in the
first and lose $1/4$ in the second. The answer stays at $1/2$. To detect
the effect of the record, compare the bits. They always agree without a
record and agree half the time with one.

## What Lean verifies

- `ISM.Circuit.prefixMatrix_append` and `process_nat` give the product order
  and probabilities of each prefix of a finite unitary circuit.
- In `ISM.DoubleHadamard`, `coherent`, `gatewise`, `no_factor` and `not_division`
  establish the difference between the two calculations. `measured` proves
  that any ideal apparatus in this basis makes the cut a division event
  and leaves the final qubit distribution uniform.
- `ISM.Circuit.flat_return_defect` covers any first gate giving uniform
  probabilities followed by its inverse in nonzero finite dimension.
  `ISM.DoubleHadamard.layers_defect` applies it to the two layers. The
  application to the defect and the Lean proofs are the work of this chapter.
- `ISM.CircuitGates.phase_readout` and `phase_recorded` cover every angle.
- `ISM.Circuit.readout_exact_iff` gives the partial readout criterion.
- `ISM.BellCircuit.output`, `recorded`, `first_bit` and `first_bit_recorded`
  give the joint and marginal laws.

## Exercises

1. Repeat the two-amplitude calculation for input $1$ and output $0$.
2. For two qubits choose $q=(1/2,1/4,1/4,0)$. Which input gives the largest
   error? What do you gain by replacing $q$ with the uniform distribution?
3. For $\theta=\pi/3$ and input $0$, find the probability of output $1$
   with and without a record. Can this readout distinguish $\theta$ from $-\theta$?
