# 18. Quantum computing from qubits to Shor

> Code: `IndivisibleStochasticMechanics/Quantum/Circuit.lean`,
> `Quantum/CircuitReadout.lean`, `Examples/DoubleHadamard.lean`,
> `Examples/CircuitGates.lean`, `Examples/BellCircuit.lean`,
> `Quantum/AdaptiveCircuit.lean`, `Examples/DeutschJozsa.lean`,
> `Examples/Grover.lean`, `Examples/Period.lean`,
> `Examples/FourierCircuit.lean`, `Examples/ModularCircuit.lean`,
> `Examples/FourierPeaks.lean`, `Examples/OrderFinding.lean`,
> `Examples/ShorReduction.lean`, `Examples/Shor.lean` and `Examples/Simulation.lean`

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

## When a readout controls the next gate

Prepare $|+\rangle$, measure in the computational basis and apply $X$ only
if you read $1$. The final bit is always $0$. Keep the record and you can
distinguish two histories of probability $1/2$ each. Erase it and you have
one certain output. What happens if you erase it *before* deciding whether
to apply $X$?

We use the Kraus operators of [Nielsen and Chuang, ch. 2 and 8](https://doi.org/10.1017/CBO9780511976667).
At each node choose a family with $\sum_a K_a^\dagger K_a=I$. Outcome $a$
selects the next node. A unitary gate has just one branch. For the complete
record $r$, multiply the operators along that branch, first operation on the right.

$$P(r,i\mid j)=|(K_r)_{ij}|^2,\qquad
P(i\mid j)=\sum_r P(r,i\mid j).$$

In `Quantum/AdaptiveCircuit`, `Plan.evolve_eq` proves by induction that
updating the unnormalized density matrix at every node gives
$K_r\rho K_r^\dagger$. This retains the branch weight even when it vanishes.
`Plan.complete` proves normalization and `Plan.joint` gives the first equality.
If several indices encode the same visible outcome, add their probabilities.
The formula applies to physically produced records.

## Deutsch–Jozsa in one query

You are promised that $f$ is constant or takes the value $1$ on exactly half
of its $N=2^n$ inputs, with $n\ge1$. Use the phase oracle
$O_f|x\rangle=(-1)^{f(x)}|x\rangle$. Prepare the zero string, apply a layer
of Hadamards, query once and undo the layer. Following
[Cleve and colleagues](https://arxiv.org/abs/quant-ph/9708016), the amplitude
of returning to the input is

$$\frac1N\sum_x(-1)^{f(x)}.$$

For a constant function this is $1$ or $-1$. For a balanced function it
vanishes. `Examples/DeutschJozsa` proves that the corresponding probabilities
in $\Gamma_3$ are $1$ and $0$. We count one phase oracle call. With classical
value queries, $N/2$ identical replies still allow both promises. One more
distinct input settles the deterministic worst case. Allow error and the
probability that a balanced function looks constant in $q$ independent uniform
samples is $2^{1-q}$ for $q\ge1$.

## Grover by hand

We want a marked string among $N$ strings, of which $M$ are marked,
$0<M<N$. In [Grover's algorithm](https://arxiv.org/abs/quant-ph/9605043),
one query flips the signs of the marked amplitudes. Then reflect every
amplitude about the mean, $w_i\mapsto 2\bar w-w_i$.

Try four strings with just $10$ marked.

| Step | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| Uniform preparation | 1/2 | 1/2 | 1/2 | 1/2 |
| Oracle | 1/2 | 1/2 | −1/2 | 1/2 |
| Reflection | 0 | 0 | 1 | 0 |

After the oracle the mean is $1/4$. For $10$ the final amplitude is
$2(1/4)-(-1/2)=1$. Record the full string immediately after the oracle and
each alternative has weight $1/4$. Ignore that record and any subsequent
unitary preserves the uniform distribution because each row of $B(U)$ sums
to one. Success drops from $1$ to $1/4$.

In general, measure amplitudes in units of $1/\sqrt N$ and write $a,b$ for
the marked and unmarked values. Set $p=M/N=\sin^2\theta$, with
$0<\theta<\pi/2$. The mean after the query is $\mu=-pa+(1-p)b$.
One round maps $(a,b)$ to $(2\mu+a,2\mu-b)$. Substituting
$(a,b)=(\sin\alpha/\sin\theta,\cos\alpha/\cos\theta)$ shows that a round
adds $2\theta$ to $\alpha$. Start at $\alpha=\theta$. Summing squares over
the $M$ marked outputs gives

$$P_k=p\,a_k^2=\sin^2((2k+1)\theta).$$

`Examples/Grover` proves the reduction from the full vector and this law
in `marked`. Choose $k=\lfloor\pi/(4\theta)\rfloor$. The final angle is
within $\theta$ of the first maximum, so success is at least $1-p$.
For one target $\sin\theta=1/\sqrt N\le\theta$, giving at most
$(\pi/4)\sqrt N$ queries. This excludes the cost of building the oracle.

## From Fourier peaks to a factor

In [Shor's period search](https://arxiv.org/abs/quant-ph/9508027), suppose
reading the second register leaves $m$ equally weighted inputs $a+jr$ in
the first, all in $0,\ldots,N-1$. For a primitive root $\zeta$ of order $N$,
the probability of index $k$ is

$$P(k)=\frac1{Nm}\left|\zeta^{ak}\sum_{j=0}^{m-1}(\zeta^{rk})^j\right|^2.$$

If $N=rm$, the geometric sum vanishes except at multiples of $m$, where
$P(k)=1/r$. For example, $N=16$ and $r=4$ give $0,4,8,12$. Reading $8$
gives $8/16=1/2$, losing the denominator $4$. Even exact peaks may require
repeated trials.

`Examples/Period` verifies the recursive even–odd Fourier sum and exact
peaks. For other sizes, `aligned` guarantees $P(k)\ge m/(4N)$ if each
summand has real part at least $1/2$. For a modulus $D$, `factor` checks
the classical step. If $x^2\equiv1\pmod D$ and $x\not\equiv\pm1\pmod D$,
then $\gcd(D,x-1)$ is a proper divisor greater than one. For instance, for
$D=15$, $2$ has order $4$ and $x=2^{4/2}=4$ yields the factor $3$.

What if the period does not divide $N$? Write $\zeta^{rk}=e^{i\delta}$.
If $m|\delta|\le\pi$, `near_bin` gives $P(k)\ge4m/(\pi^2N)$ by bounding
the magnitude of the geometric sum with the sine. For a reduced fraction
$q$ with denominator $d$, if $N>d^2$ and $|k/N-q|\le1/(2N)$, Legendre's
theorem places $q$ among the convergents of $k/N$. The theorem `recover`
uses Mathlib's proof to recover $d$. We have $d=r$ only when the original
numerator is coprime to $r$.

## Shor when the peaks fall between bins

Try $D=21$ and base $a=2$. The powers modulo $21$ run through
$1,2,4,8,16,11,1,\ldots$ The **order** is $r=6$, the smallest positive
exponent that brings us back to one. With ten qubits in the exponent register,
$N=1024$ and the
first peak after zero lies at $1024/6=170.66\ldots$ What can you do with
an integer reading such as $171$?

The first convergents of $171/1024$ are $0$, $1/5$ and $1/6$. Try the
denominators. The remainder of $2^5$ is $11$ and that of $2^6$ is $1$.
With $r=6$ you get $\gcd(21,2^3-1)=7$. The theorem `twenty_one` checks
this particular readout. We still need to see how often we get useful
readings and how to choose the base without knowing the factors.

### The Fourier circuit and wire order

We follow [Shor, section 4](https://arxiv.org/pdf/quant-ph/9508027#page=13)
and [Cleve, Ekert, Macchiavello and Mosca, sections 4 to 6](https://arxiv.org/pdf/quant-ph/9708016#page=8).
From here on $d$ is the bit length of $D$, $n=2d$ and $N=2^n>D^2$.
Wire zero carries the least significant bit. With a positive sign the
quantum Fourier transform (QFT) has entries

$$F_{kj}=\frac{1}{\sqrt N}\exp(2\pi i jk/N).$$

To build it, write the input as $j=b+2u$ and the output as
$k=v+(N/2)c$, where $b,c$ are bits. With $\zeta_N=e^{2\pi i/N}$ we get

$$\zeta_N^{jk}=(-1)^{bc}\,\zeta_N^{bv}\,\zeta_{N/2}^{uv}.$$

First apply the smaller transform to the high input bits. Each bit of
$v$ contributes a phase controlled by that bit and $b$. Finally a
Hadamard supplies the sign $(-1)^{bc}$ and the factor $1/\sqrt2$.
The bit $c$ emerges on the low wire but carries weight $N/2$. This is
why we reverse wire order after the recursion. The theorem `qft_eq`
checks every entry of the resulting matrix.

### Why clean the scratch register?

The classical update in `modPow_eq`, $y\mapsto y^2a^b$, can lose information.
In [Shor's modular exponentiation circuit](https://arxiv.org/pdf/quant-ph/9508027#page=8)
we precompute the constants $c_i=a^{2^i}\bmod D$ by repeated squaring.
If exponent bit $i$ is set, multiply by $c_i$. Each constant has an
inverse because $\gcd(a,D)=1$. For one such constant we use

$$(y,0)\longmapsto(y,cy)\longmapsto(cy,y)
\longmapsto(cy,y-c^{-1}cy)=(cy,0)\pmod D.$$

The first operation adds $cy$ to the second register. Implement it by
adding $c\,2^j$ for each set bit of $y$. The last operation uses the
same mechanism with $-c^{-1}$. Addition and swap are permutations even
when the scratch register starts at another value. Returning it to zero
keeps it from retaining extra information about the exponent.

### When to add amplitudes

Start with the uniform superposition and residues $(1,0)$. After modular
exponentiation and the QFT the joint amplitude of bin $k$ and residue $y$ is

$$A_y(k)=\frac1N\sum_{\substack{0\le j<N\\ a^j\equiv y\pmod D}}
e^{2\pi i jk/N},\qquad P(k)=\sum_y|A_y(k)|^2.$$

The theorem `prob_eq` derives this law from `Circuit.readout`. Exponents
giving the same residue interfere. Distinct residues contribute as
distinguishable alternatives. If you measure **all registers in the
computational basis** just before the QFT and discard the record, each
QFT column gives $1/N$ and the output is uniform. For $N\ge4D$ the
coherent readout satisfies $P(0)>1/N$. The theorems `recorded` and
`peak_above_uniform` distinguish the two experiments with a single
statistic. Zero is useful for this comparison even though it cannot
reveal the order on its own.

In ISM terms, multiplying the stochastic matrices of the two stages
predicts the experiment with an intermediate record. For the coherent
experiment, compose the unitaries first and then take squared magnitudes.
Measuring only the residue and forgetting the outcome also preserves
$P(k)$ because it distinguishes values of $y$ while leaving interference
between exponents with the same $y$ intact.

### A guarantee for every period

Fix $0\le s<r$ and take the nearest integer $k$ to $Ns/r$, rounding
ties up. To estimate the mass of this bin, multiply each $A_{a^h}(k)$
by $e^{-2\pi i hs/r}$ for $0\le h<r$. Since $a^j=a^h$ modulo $D$
exactly when $j\equiv h\pmod r$,

$$\sum_{h=0}^{r-1} e^{-2\pi i hs/r} A_{a^h}(k)
=\frac1N\sum_{j=0}^{N-1}e^{ij\delta},
\qquad \delta=2\pi(k/N-s/r).$$

Cauchy–Schwarz bounds the squared magnitude on the left by $rP(k)$.
On the right, $N|\delta|\le\pi$, so the sine bound gives a magnitude
of at least $2/\pi$. Hence

$$P(k)\ge\frac{4}{\pi^2r}.$$

These $r$ indices are distinct because $N>r$. In the $\varphi(r)$
cases where $\gcd(s,r)=1$, Legendre's theorem recovers the full
denominator. Every two Euclidean steps at least halve the remaining
denominator. The first $2n+2$ convergents computed in rational arithmetic
suffice. Keep the smallest positive denominator $u\le D$ passing
$a^u\equiv1\pmod D$. If $r$ is on the list, no smaller candidate passes.

Euler's formula gives $r/\varphi(r)=\prod_{p\mid r}p/(p-1)$ over
distinct primes. The $j$th prime in this ordered list is at least $j+1$.
Thus the product is bounded by the telescoping product of $(j+1)/j$.
There are at most $d$ primes since $r\le D\le 2^d$. We conclude

$$\Pr(\widehat r=r)\ge \frac{4\varphi(r)}{\pi^2r}
\ge\frac{4}{\pi^2(d+1)}.$$

### From a correct order to a proper divisor

For a composite integer $D>2$, first try the divisor $2$ and integer
roots of indices $2$ through $d$. Always check $1<g<D$ and $g\mid D$.
This covers even numbers and prime powers. If no factor has turned up,
$D$ is odd and splits into two coprime factors greater than two.

Why do at least half of the invertible bases work? Let $2t$ be the
exponent of the unit group, the smallest common positive exponent
taking every base to one. It is even because the group contains $-1$.
By minimality some base raised to $t$ differs from one. By the Chinese
remainder theorem we can keep a component where it differs and put
one in the other. This gives $b$ with $b^t\ne\pm1$. If $a^t=\pm1$,
then $(ba)^t\ne\pm1$. Multiplication by $b$ is a permutation.

For a base with $a^t\ne\pm1$, the order $r$ divides $2t$ but does not
divide $t$. Thus $r$ is even, $r/2$ divides $t$ and $a^{r/2}$ cannot
be $\pm1$ either. Its square is one and the gcd step works. The
algorithm never needs to know $t$, $b$ or the splitting of $D$.
They are tools for the proof.

Draw $d$ uniform bits. For simplicity, count out-of-range values and
nonunits as failures. Even so, the chance of drawing a unit is
$\varphi(D)/2^d\ge 1/[2(d+1)]$. Multiplying by $1/2$ and the order
recovery bound gives

$$p_{\rm trial}\ge \frac1{\pi^2(d+1)^2}.$$

After $16(d+1)^2L$ independent trials the chance of failing to find
a proper divisor is at most $e^{-L}$. For instance, $L=5$ guarantees
less than one percent failure. This is a conservative bound.

### Which costs are we counting?

| Operation | Count per circuit run |
|---|---:|
| Preparation Hadamards | $2d$ |
| Initialize the residue and multiply under control | $1+2d(2d+1)$ |
| Fourier Hadamards and phases, plus one wire reversal | $d(2d+1)+1$ |
| Quantum total | $6d^2+5d+2$ |

A controlled modular addition, a controlled swap and the final wire
permutation each count as one operation. Rotations are exact. The
classical budget includes random bits, power tables, Euclidean steps,
exponent tests and gcds. An integer root or modular inversion counts
as one arithmetic operation. We can afford to recompute each convergent
from scratch. The budget per trial is at most $32(d+1)^2$. Including
classical preprocessing, `total_cost` gives the upper bound

$$2d+3+512L(d+1)^4.$$

The target is **one proper divisor**. Recursive prime decomposition,
synthesis of arithmetic operations into elementary gates and noise
tolerance lie outside this count. The bound also says nothing about
the classical cost of computing the circuit's stochastic matrix.

The algorithm is due to [Shor](https://arxiv.org/abs/quant-ph/9508027).
The formalization, the pairing argument for bases, the conservative
bounds and the comparison with an intermediate record are the
derivations in this chapter.

## How precise is a simulation?

For the qubit of [Chapter 6](06-indivisible-qubit.md), repeating $U(t)$
$r$ times gives exactly $U(rt)$. For $H=\sum_{\ell=1}^L H_\ell$ the terms
may fail to commute. Following the product formula of
[Lloyd](https://doi.org/10.1126/science.273.5278.1073), take $r>0$ steps
of duration $t=T/r$ and use $V(t)=\prod_\ell e^{-itH_\ell}$.
Write $S=\sum_\ell\|H_\ell\|$ in operator norm.

In `Examples/Simulation` we obtain an explicit bound. If $2|T|S\le r$,

$$\operatorname{colTV}(B(U(T)),B(V(t)^r))
\le \frac{5L(|T|S)^2}{r}.$$

The exponential remainder is quadratic in the step size. On repetition,
unitarity lets us add errors. Finally, Cauchy–Schwarz bounds each column's
total variation distance by the operator norm error. For tolerance
$\varepsilon>0$, also require $r\varepsilon\ge5L(|T|S)^2$. The theorem
`precision` proves this guarantee. We count $rL$ exact exponentials. If
each term acts on at most $q$ qubits, each exponential has the same reach.
Decomposing it into elementary gates requires a separate count.

The Lean proofs and the conservative bound with constant $5$ are the
project's derivation.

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
- In `ISM.Shor`, `qft_eq`, `clean` and `prob_eq` connect the gates to
  the readout law. `peak` and `find_order` cover arbitrary periods.
  `checked` verifies the returned divisor, `shor` bounds failure
  probability and `total_cost` bounds the operation budget.

## Exercises

1. Repeat the two-amplitude calculation for input $1$ and output $0$.
2. For two qubits choose $q=(1/2,1/4,1/4,0)$. Which input gives the largest
   error? What do you gain by replacing $q$ with the uniform distribution?
3. For $\theta=\pi/3$ and input $0$, find the probability of output $1$
   with and without a record. Can this readout distinguish $\theta$ from $-\theta$?
4. In Deutsch–Jozsa, compute the amplitude if three of four inputs give $1$.
   Which hypothesis fails?
5. Repeat Grover with two targets among four strings. Does the first round help?
6. For $N=16$ and $r=4$, which readouts recover the full denominator?
7. Take $L=2$, $S=3$, $T=1$ and $\varepsilon=0.1$. How many steps and
   exponentials does the bound require? What changes for commuting terms?
8. For $D=21$ and $a=2$, try readings $853$ and $512$ out of $1024$.
   Which recovers the full order? What happens with the other one?
9. Compare the bound on $P(0)$ for that circuit with $1/1024$. Why does
   measuring only the residue preserve the amplitude sum within each class?
