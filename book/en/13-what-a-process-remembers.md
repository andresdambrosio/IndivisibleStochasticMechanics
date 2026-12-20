# 13. Predictive memory, controls, echo and Fourier

> Code: `IndivisibleStochasticMechanics/Examples/FieldReversal.lean`,
> `IndivisibleStochasticMechanics/Stochastic/Experiment.lean`,
> `IndivisibleStochasticMechanics/Examples/TimedProbe.lean`,
> `IndivisibleStochasticMechanics/Examples/FourControls.lean`,
> `IndivisibleStochasticMechanics/Examples/PredictiveQubit.lean`,
> `IndivisibleStochasticMechanics/Examples/PredictiveComparison.lean`,
> `IndivisibleStochasticMechanics/Stochastic/Peripheral.lean`,
> `IndivisibleStochasticMechanics/Examples/MarkovMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/MarkovPrecision.lean`,
> `IndivisibleStochasticMechanics/Examples/FourierMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/Memory.lean`,
> `IndivisibleStochasticMechanics/Examples/QubitMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/TriangleMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/BohrMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/GenericMemory.lean` and
> `IndivisibleStochasticMechanics/Examples/TiltedQubitMemory.lean`

## The physical idea

A Markov chain needs no memory: the configuration now, together with the law from now on,
fixes the statistics of the future. Chapter 4 said that an indivisible process does not
work like that. For an indivisible process there is at least one cut
$t_1$ where $\Gamma(t_1)$ does not suffice to restart the process
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)). This chapter
asks the quantitative question behind that statement:

> At an intermediate time $t_1$, **what extra information**, beyond the transition
> probabilities $\Gamma$, does the future need?

The answer comes in five steps, each sharper than the last:

1. **Some memory is needed.** Even all of $\Gamma$ up to $t_1$, together with the complete
   dynamics after $t_1$, does not fix $\Gamma$ afterwards.
2. **If the future can be any evolution**, the memory needed is exactly the quantum states
   conditioned on each initial configuration.
3. **If the future is a fixed Hamiltonian**, less is needed: only what the future can
   "see", which we characterize.
4. **Examples and the general rule**: the qubit, the triangle of chapter 12, and any
   Hamiltonian through its Bohr frequencies.
5. **A generic Hamiltonian needs everything.** The savings of step 3 are exceptions: for a
   generic $H$ the future sees the full conditioned states.

## Tools we will use

Three standard facts of quantum mechanics, recalled here.

**Conditioned states.** In chapter 7 the density matrix was built from the Born
representation and an initial distribution, $\rho = \Theta\,\mathrm{diag}(p)\,\Theta^\dagger$.
If the system started *for sure* in configuration $j$, $p$ is the basis vector $e_j$, and
$$\rho_j = \Theta\, e_j e_j^\dagger\, \Theta^\dagger = |\Theta e_j\rangle\langle\Theta e_j| .$$
It is the pure state whose vector is the $j$-th column of $\Theta$. Its diagonal is column
$j$ of $\Gamma$.

**Expectation values.** For an observable $X$ (a Hermitian matrix) and a state $\rho$, the
expectation value is $\langle X\rangle_\rho = \mathrm{tr}(X\rho)$. The configuration
projectors $P_i = e_i e_i^\dagger$ give back probabilities: $\mathrm{tr}(P_i\rho) = \rho_{ii}$.

**Heisenberg picture.** Evolving the state, $\rho \mapsto U\rho U^\dagger$, or evolving the
observable, $X \mapsto U^\dagger X U$, gives the same expectations, by the cyclicity of the
trace: $\mathrm{tr}(X\,U\rho U^\dagger) = \mathrm{tr}(U^\dagger X U\,\rho)$.

For a qubit we also use the **Bloch picture**: every state is
$\rho = \tfrac12(\mathbb 1 + x\sigma_x + y\sigma_y + z\sigma_z)$, and the three numbers
$x = \langle\sigma_x\rangle$, $y = \langle\sigma_y\rangle$, $z = \langle\sigma_z\rangle$
describe it completely. With configurations the eigenstates of $\sigma_z$, the
probabilities of the configurations are $(1 \pm z)/2$.

## Some memory is needed: no autonomous law

The qubit gives a sharper version of indivisibility. Run the qubit of chapter 6 twice. In
the first run the field is $\sigma_x$ all along, so $U(t) = e^{-it\sigma_x}$. In the second
the field is $-\sigma_x$ until $\pi/4$ and $\sigma_x$ afterwards:

$$
U'(t) = \begin{cases} e^{+it\sigma_x}, & t \le \pi/4,\\
e^{-i(t-\pi/4)\sigma_x}\, e^{+i\pi\sigma_x/4}, & t \ge \pi/4. \end{cases}
$$

- **Up to $\pi/4$ the runs look identical.** $e^{+it\sigma_x} = \sigma_z\, e^{-it\sigma_x}\,
  \sigma_z$, and multiplying by the diagonal $\sigma_z$ on either side only changes signs of
  entries, so $|U'(t)|^2 = |U(t)|^2$. At $\pi/4$ both are the uniform matrix.
- **After $\pi/4$ they evolve with the same unitary** $W(t) = e^{-i(t-\pi/4)\sigma_x}$:
  $U(t) = W(t)\,U(\pi/4)$ and $U'(t) = W(t)\,U'(\pi/4)$.
- **At $\pi/2$ they disagree completely.** $U(\pi/2) = -i\sigma_x$, so the first run has
  swapped the two configurations with certainty; $U'(\pi/2) = \mathbb{1}$, so the second
  has returned to its initial configuration with certainty.

The Markov guess $|W(\pi/2)|^2\,\Gamma(\pi/4)$ is the uniform matrix, which matches
neither. Where does the difference live? In $U'(\pi/4) = \sigma_z\,U(\pi/4)\,\sigma_z$, the
$\sigma_z$ on the right rephases the initial configurations, and nothing later can see it.
The $\sigma_z$ on the left is a relative sign *between the configurations at* $\pi/4$, and
$W$ turns it into interference (chapter 6). So $\Gamma(t_1)$ is missing the relative phases
*within* each column of $\Theta(t_1)$.

Stated without any particular process: there is no function $F$ with
$|BA|^2 = F(B, |A|^2)$ for all $2\times 2$ unitaries $A$, $B$. Here $A$ plays the role of
the evolution up to $t_1$, $B$ the evolution after it, and $|\cdot|^2$ is taken entry by
entry. Take $A = U(\pi/4)$, $A' = U(-\pi/4)$ and $B = U(\pi/4)$: then $|A|^2 = |A'|^2$, but
$|BA|^2$ is the swap and $|BA'|^2$ is the identity. The same holds on any configuration
space with at least two elements. The example is elementary; as far as we know, this
statement and its use as an argument for memory beyond $\Gamma$ are ours.

## If the future can be anything

So how much memory is enough? If the future dynamics may be *any* unitary $B$, the answer
is exact. For unitaries $A$ and $A'$,

$$
|BA|^2 = |BA'|^2 \ \text{ for every unitary } B
\iff A' = A\,D \ \text{ with } D \text{ diagonal}, \ |D_{jj}| = 1.
$$

*Proof.* "⇐": $|BAD|^2 = |BA|^2$, because $D$ only multiplies each column by a phase.
"⇒": use a single test, $B = A^\dagger$. Then $|A^\dagger A|^2 = |\mathbb{1}|^2$, so
$M = A^\dagger A'$ is a unitary with $|M|^2 = \mathbb{1}$ entrywise. A unitary like that is
diagonal with entries of modulus one (exercise 2), and $A' = AM$. $\blacksquare$

In terms of states: multiplying column $j$ of $\Theta(t_1)$ by a phase does not change the
conditioned state $\rho_j(t_1)$, and conversely two vectors with the same projector differ
only by a phase. So the theorem says that **the memory needed, and enough, is exactly the
family $\rho_1(t_1), \dots, \rho_n(t_1)$**.

How many phases do we need? $\Gamma(t_1)$ fixes the moduli. If a column
has $k$ nonzero entries, choose one as a reference. The remaining $k-1$
relative phases suffice to reconstruct $\rho_j$. With full support this
gives $n-1$. For a basis vector the diagonal alone suffices.

Orthogonality relates the columns. In a two-dimensional unitary, for
instance, $\rho_2=\mathbb 1-\rho_1$. Adding the counts across columns
can overestimate the memory needed for the whole family.

The mathematics is standard: a pure state is fixed up to a phase by its Born probabilities
in all bases, which is what quantum state tomography relies on. Reading it as the minimal
memory of an indivisible process is ours. It answers the question only when the future is
arbitrary. For one *fixed* Hamiltonian less may be enough, as we see next.

## With a fixed future, less is needed

Fix the future instead: the field $\sigma_x$, $U(t) = e^{-it\sigma_x}$. Write a column of
$\Theta(t_1)$ as $(a_0, a_1)$. Expanding,

$$
|(U(t)a)_0|^2 = \cos^2 t\,|a_0|^2 + \sin^2 t\,|a_1|^2 + 2\cos t\sin t\,\mathrm{Im}(\bar a_0 a_1),
$$

and the same with the opposite sign of the last term for $|(U(t)a)_1|^2$. So the whole
future depends on the column only through $|a_0|^2$, $|a_1|^2$ (which $\Gamma(t_1)$ gives)
and $\mathrm{Im}(\bar a_0 a_1) = \tfrac12\langle\sigma_y\rangle_{\rho_j}$.

In the Bloch picture: $\Gamma$ sees $\langle\sigma_z\rangle$, the field rotates the Bloch
vector around the $x$ axis, turning $\sigma_y$ into $\sigma_z$ and back, and
$\langle\sigma_x\rangle$ commutes with the field, so it is conserved and never shows up in
any $\Gamma(t)$. The memory is $\langle\sigma_y\rangle$ of each $\rho_j$; the sign of
$\langle\sigma_x\rangle$ is not needed. For example, the real rotation by $\pi/4$ and the
same matrix with its second row negated give the same $\Gamma(t)$ for every $t$ under
$\sigma_x$, yet they are not related by column phases, so some other evolution tells them
apart. The computation is elementary; reading it as the memory for a fixed dynamics is
ours.

## The general rule: what the future can see

The same holds for any fixed future. Let $S$ be the set of evolutions that may act after
$t_1$ (for a Hamiltonian, $S = \{U(t)\}$). Each later transition probability is an
expectation in the conditioned state,

$$
|(U\Theta)_{ij}|^2 = \mathrm{tr}\big(U^\dagger P_i U\,\rho_j\big),
$$

that is, the expectation of the configuration projector $P_i$ evolved in the Heisenberg
picture. Call $\mathcal O_S$ the span of all the $U^\dagger P_i U$, for $U \in S$ and every
$i$: the **observables the future can see**. By linearity, two representations have the
same future under $S$ if and only if each pair $\rho_j$, $\rho'_j$ gives the same
expectation to every observable in $\mathcal O_S$. That is the whole memory: the "shadow"
of each $\rho_j$ on $\mathcal O_S$. Whatever lies outside it, the future never sees.

One source of invisible directions is easy to spot: an observable $X$ that commutes with
every $U \in S$ and has zero diagonal. Then

$$
\mathrm{tr}\big(U^\dagger P_i U\,X\big) = \mathrm{tr}\big(P_i\,UXU^\dagger\big) =
\mathrm{tr}(P_i X) = X_{ii} = 0,
$$

so $X$ is orthogonal to all of $\mathcal O_S$ in the trace inner product
$\langle Y, X\rangle = \mathrm{tr}(Y^\dagger X)$. Adding $X$ to $\rho_j$ changes nothing the
future can measure. For the qubit, $X = \sigma_x$: it commutes with the field and has zero
diagonal, which is the general reason why $\langle\sigma_x\rangle$ was not needed above.
The characterization is linearity of the Born rule in the Heisenberg picture; stating it as
the minimal memory of an indivisible process, and the criterion for invisible directions,
are ours.

## The memory of the triangle

How large is $\mathcal O_S$ for the triangle of chapter 12? Write $E$ for the all-ones
$3\times 3$ matrix, so $H = E - \mathbb 1$. Since $E^2 = 3E$, every power of $H$ is a
combination of $\mathbb 1$ and $E$, and so is the evolution:

$$
U(t) = e^{it}\,\mathbb 1 + \beta(t)\,E, \qquad \beta(t) = \tfrac13\big(e^{-2it} - e^{it}\big).
$$

Then $(U X U^\dagger)_{ii}$ involves only four numbers built from $X$: the diagonal entry
$X_{ii}$, the row sum $r_i = \sum_k X_{ik}$, the column sum $c_i = \sum_k X_{ki}$ and the
total $s = \sum_{kl} X_{kl}$. With $z = e^{3it}$,

$$
(U X U^\dagger)_{ii} = X_{ii} + \tfrac{z-1}{3}\,r_i + \tfrac{\bar z-1}{3}\,c_i
+ \tfrac{2-z-\bar z}{9}\,s .
$$

$X$ is invisible when this vanishes for every $t$ and $i$. The times $t = 0$, $\pi/3$ and
$\pi/6$ ($z = 1, -1, i$) give $X_{ii} = 0$ and $r_i = c_i = s/3$: zero diagonal, and all
row and column sums equal. On three configurations those are exactly the combinations
$pC + qC^{\mathsf T}$ of the **cyclic shift** $C$ ($C_{ij} = 1$ when $j = i + 1 \bmod 3$,
and $0$ otherwise) and its inverse $C^{\mathsf T}$.

**Theorem (the memory of the triangle).** Two Born representations have the same future
under the triangle's dynamics if and only if, for each initial configuration $j$, their
conditioned states differ by $pC + qC^{\mathsf T}$ for some complex $p$, $q$.

In Hermitian terms the future never sees two observables: the energy
$H = C + C^{\mathsf T}$ and the **circulation** $i(C - C^{\mathsf T})$, which tells the two
ways around the triangle apart. Both commute with $H$ and have zero diagonal, as the
criterion above predicts; the computation shows there is nothing else. Counting: each
$\rho_j$ has $6$ real off-diagonal numbers (three complex coherences); the future needs $4$
of them and never sees $2$. For the qubit the count was $1$ and $1$, and the invisible
direction was again the energy, $\sigma_x$. The computation is elementary; the reading as
the minimal memory of an indivisible process is ours.

## Any Hamiltonian: Bohr frequencies

Is "conserved with zero diagonal" always the whole invisible part? No, and the reason is
clearest in the energy basis. Write $H = V\Lambda V^\dagger$ with eigenvalues $\lambda_a$
and eigenvectors the columns of $V$. In the energy basis
$U(t) = V\,\mathrm{diag}(e^{-it\lambda_a})\,V^\dagger$, so the entry $(a,b)$ of an
observable picks up the phase $e^{-it(\lambda_a - \lambda_b)}$ in the Heisenberg picture.
Grouping the pairs $(a, b)$ by the difference $\omega = \lambda_a - \lambda_b$,

$$
U(t)\,X\,U(t)^\dagger = \sum_\omega e^{-i\omega t}\,X_\omega .
$$

The differences $\omega$ are the **Bohr frequencies** of $H$: the frequencies of the light
an atom emits or absorbs when it jumps between energy levels. The **Bohr component**
$X_\omega$ keeps the matrix elements of $X$ between eigenvectors whose energies differ by
exactly $\omega$ (in the eigenbasis, $(V^\dagger X_\omega V)_{ab} = (V^\dagger X V)_{ab}$
when $\lambda_a - \lambda_b = \omega$, and $0$ otherwise).

The functions $e^{-i\omega t}$ for distinct $\omega$ are linearly independent: a finite
combination $\sum_\omega c_\omega e^{-i\omega t}$ that vanishes for every $t$ has all
$c_\omega = 0$ (this is Dedekind's lemma on characters). So the diagonal of
$U(t) X U(t)^\dagger$ vanishes for every $t$ if and only if each $X_\omega$ has zero
diagonal:

**Theorem (what the future of $H$ sees).** $X$ is invisible to the whole future of $H$ if
and only if every Bohr component $X_\omega$ has zero diagonal.

The $\omega = 0$ component is the conserved part of $X$, which gives back the criterion of
the previous sections. But the other frequencies can contribute. If $H$ is diagonal in the
configurations, $U(t)$ is diagonal, $\Gamma(t) = \mathbb 1$ forever, and *every* coherence
is invisible, conserved or not: for $H = \mathrm{diag}(0, 1)$, $\sigma_x$ is invisible but
does not commute with $H$. The decomposition is how the Heisenberg picture is computed in
the energy basis; using it to characterize the memory of an indivisible process is ours.
When do the two notions coincide? That is the next section.

## A generic Hamiltonian sees everything

The examples so far all hide something: $\sigma_x$ hides $\langle\sigma_x\rangle$, the
triangle hides its energy and its circulation, a diagonal $H$ hides every coherence. Are
these typical, or accidents? To answer, write $M = V^\dagger X V$ for $X$ in the energy
basis and read the Bohr theorem one frequency at a time. Its diagonal entry $i$ is

$$
(X_\omega)_{ii} = \sum_{\lambda_a - \lambda_b = \omega} V_{ia}\, M_{ab}\, \overline{V_{ib}} .
$$

Suppose three things about $H$:

1. **Nondegenerate Bohr frequencies:** different pairs $a \neq b$ give different
   differences $\lambda_a - \lambda_b$. (In particular the spectrum is nondegenerate.)
2. **Overlapping eigenvectors:** for every $a \neq b$ there is a configuration $i$ on which
   both eigenvectors are nonzero, $V_{ia} \neq 0 \neq V_{ib}$.
3. **Invertible $|V|^2$:** the real matrix $\big(|V_{ia}|^2\big)_{ia}$ (the probabilities of
   finding configuration $i$ in energy eigenstate $a$) has nonzero determinant.

Take $\omega = \lambda_a - \lambda_b$ with $a \neq b$. By condition 1 the sum has a single
term, so invisibility gives $V_{ia} M_{ab} \overline{V_{ib}} = 0$ for every $i$, and
condition 2 gives $M_{ab} = 0$. Only the diagonal of $M$ is left, and it sits entirely in
the $\omega = 0$ component: the condition there reads
$\sum_a |V_{ia}|^2 M_{aa} = 0$ for every $i$, that is, $|V|^2$ applied to the vector
$(M_{aa})_a$ gives zero. Condition 3 gives $M_{aa} = 0$. So $M = 0$ and $X = 0$:

**Theorem (a generic future needs the full memory).** Under conditions 1–3, nothing is
invisible to the future of $H$. Two Born representations have the same future under $H$ if
and only if they have the same future under every unitary, that is, if and only if they
differ by column phases. The full family of projectors $\rho_j$ determines the
equivalence class, just as for an arbitrary future.

With conditions 1 and 2 alone, the same argument shows that $M$ is diagonal: $X$ commutes
with $H$. So, for these Hamiltonians, *invisible* means exactly *conserved with zero
diagonal*, and the criterion of the earlier sections is the whole story.

The examples fail in instructive ways. A diagonal $H$ fails condition 2 (its eigenvectors
are the configurations themselves, which never overlap). The qubit with field $\sigma_x$
satisfies 1 and 2, so its invisible part is exactly the conserved $\sigma_x$; it fails only
condition 3, since its eigenvectors $(1, \pm 1)/\sqrt2$ make $|V|^2$ the matrix with all
entries $\tfrac12$. The triangle has a degenerate spectrum ($2, -1, -1$) and fails
condition 1. But tilt the qubit's field: for
$H = h_0\mathbb 1 + h_x \sigma_x + h_y\sigma_y + h_z\sigma_z$ with a transverse part
($h_x - i h_y \neq 0$) and a longitudinal part ($h_z \neq 0$), all three conditions hold.
The eigenvector equation shows that neither entry of an eigenvector vanishes (otherwise the
transverse part would be zero) and that the two entries never have the same modulus
(otherwise $h_z$ would be zero). So a qubit in a tilted field needs the full memory, and the
transverse field of the earlier sections is the exception.

Whether the time series of fixed measurements under a fixed dynamics determines the state
is the old question of *observability*, or *stroboscopic tomography*, which goes back to
Jamiołkowski (1983) (see [Czerwiński, 2016](https://arxiv.org/abs/1506.03441) for a short
account). [Rall and Wolf (2025)](https://arxiv.org/abs/2501.10118) show that one binary
measurement under unitary evolution is not enough beyond the qubit. There is no
contradiction: here the future reveals all $n$ configuration projectors, not one. The three
conditions, the proof through Bohr components and the reading as the memory of an
indivisible process are, as far as we know, ours. Showing that conditions 1–3 hold for all
$H$ outside a set of measure zero is left open.

## In Lean

The two runs of the qubit, and the statement that no law $F$ exists, first for $2\times 2$
matrices and then on any configuration space with at least two elements (`Nontrivial n`):

```lean
theorem Qubit.reversedProcess_spec :
    (∀ t ≤ Real.pi / 4, reversedProcess.Γ t = process.Γ t) ∧
    (∀ t ≥ Real.pi / 4, U t = U (t - Real.pi / 4) * U (Real.pi / 4) ∧
      reversedU t = U (t - Real.pi / 4) * reversedU (Real.pi / 4)) ∧
    reversedProcess.Γ (Real.pi / 2) ≠ process.Γ (Real.pi / 2)

theorem not_exists_law [Nontrivial n] :
    ¬ ∃ F : Matrix n n ℂ → Matrix n n ℝ → Matrix n n ℝ,
      ∀ A ∈ unitaryGroup n ℂ, ∀ B ∈ unitaryGroup n ℂ,
        (of fun i j => ‖(B * A) i j‖ ^ 2) = F B (of fun i j => ‖A i j‖ ^ 2)
```

The memory for an arbitrary future, first as column phases and then as conditioned states.
`bornDensity A (Pi.single j 1)` is the $\rho_j$ of chapter 7, with $p = e_j$:

```lean
theorem forall_normSq_mul_eq_iff (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d

theorem forall_normSq_mul_eq_iff_bornDensity (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∀ j, bornDensity A (Pi.single j 1) = bornDensity A' (Pi.single j 1)
```

The qubit under a fixed field: same $\Gamma$ now, and the same imaginary part of
$\bar a_0 a_1$ in each column.

```lean
theorem Qubit.forall_normSq_U_mul_eq_iff (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ t i j, ‖(U t * A) i j‖ ^ 2 = ‖(U t * A') i j‖ ^ 2) ↔
      (∀ i j, ‖A i j‖ ^ 2 = ‖A' i j‖ ^ 2) ∧
        ∀ j, (star (A 0 j) * A 1 j).im = (star (A' 0 j) * A' 1 j).im
```

The general rule: `futureObservables S` is $\mathcal O_S$, and the trace pairing is the
expectation value. Then the invisibility criterion:

```lean
theorem forall_normSq_mul_eq_iff_futureObservables (S : Set (Matrix n n ℂ))
    (A A' : Matrix n n ℂ) :
    (∀ U ∈ S, ∀ i j, ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2) ↔
      ∀ j, ∀ X ∈ futureObservables S,
        (X * bornDensity A (Pi.single j 1)).trace =
          (X * bornDensity A' (Pi.single j 1)).trace

theorem trace_mul_eq_zero_of_commute (hS : S ⊆ unitaryGroup n ℂ)
    (hX : ∀ U ∈ S, Commute U X) (hd : ∀ i, X i i = 0) :
    ∀ Y ∈ futureObservables S, (Y * X).trace = 0
```

The triangle (`shift` is $C$) and the Bohr criterion for any Hermitian $H$:

```lean
theorem Triangle.forall_normSq_mul_eq_iff (A A' : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ j, ∃ p q : ℂ, bornDensity A' (Pi.single j 1) - bornDensity A (Pi.single j 1) =
        p • shift + q • shiftᵀ

theorem forall_trace_mul_eq_zero_iff_bohrComponent (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∀ ω i, bohrComponent hH ω X i i = 0
```

A generic Hamiltonian (conditions 1–3, stated on Mathlib's eigenvector matrix
`hH.eigenvectorUnitary`) needs the full memory, and the tilted qubit is generic:

```lean
theorem forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    (hover : ∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix n n ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix n n ℂ) i b ≠ 0)
    (hdet : (Matrix.of fun i a => ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i a‖ ^ 2 :
      Matrix n n ℝ).det ≠ 0)
    (hA : A ∈ unitaryGroup n ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2

theorem TiltedQubit.forall_normSq_hamiltonianEvolution_mul_eq_iff (hH : H.IsHermitian)
    (h01 : H 0 1 ≠ 0) (hd : H 0 0 ≠ H 1 1) (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∃ d : Fin 2 → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d
```

With conditions 1 and 2 only, `forall_trace_mul_eq_zero_iff_commute_of_generic` says that
`X` is invisible iff `Commute H X ∧ ∀ i, X i i = 0`.

## Do two probabilities suffice?

Prepare the qubit in zero. In one series of trials give it a quarter turn
about $x$. In another, turn it the same amount in the opposite direction.
Read the bit now and both series give zero half the time. How can you tell
which turn was applied? Give the qubit a positive quarter turn before
reading. In one series you complete a half turn. In the other you return
to the starting point.

| First turn | Probability of zero now | After the reference turn |
|---|---:|---:|
| Positive | $1/2$ | $0$ |
| Negative | $1/2$ | $1$ |
| Either, with a discarded measurement before the reference turn | $1/2$ | $1/2$ |

The columns represent **separate trials** with the same preparation.
Measuring now changes what you can learn later.

### What information must we keep?

Following [Littman, Sutton and Singh](https://papers.neurips.cc/paper/1983-predictive-representations-of-state.pdf),
describe a preparation by predictions of future tests. Each test consists
of a finite sequence of controls and a final readout. The empty sequence
means reading now.

Two preparations are equivalent if they give the same law in every test.
When you apply a common control and then a test, the entire sequence was
already one of the original tests. Thus the control preserves equivalence
(`Experiment.same_run`). We can update the class of equivalent preparations
directly (`reduced_run`). Every exact predictor must distinguish different
classes (`necessary`). We still need a concrete way to represent them.

### A rule you can compute by hand

Call the two column probabilities $p$ and $q$. Keep $z=2p-1$ and
$y=2q-1$. Assume the disk $z^2+y^2\leq1$ and, for each turn with
$c^2+s^2=1$, the update

$$z'=cz+sy,\qquad y'=-sz+cy.$$

The disk is preserved because $z'^2+y'^2=(c^2+s^2)(z^2+y^2)$.
Read zero with probability $(1+z')/2$. The reference quarter turn
uses $c=0$, $s=1$ and moves $y$ to the first coordinate.

For example, from $(z,y)=(1,0)$ apply $(c,s)=(3/5,4/5)$. This gives
$(3/5,-4/5)$, hence $p=4/5$ and $q=1/10$. The inverse rotation
recovers the original preparation (`rational_turn`).

What if you insert a measurement?

- **Measuring and forgetting** leaves $(z,0)$. For any subsequent sequence,
  the readout is the mixture of both branches with weights $p$ and $1-p$
  (`forget_law`).
- **Selecting** outcome zero leaves $(1,0)$ if $p>0$. Outcome one leaves
  $(-1,0)$ if $1-p>0$. An impossible outcome defines no conditional
  preparation (`select_eq`, `conditional`).
- **Resetting** to zero prepares $(1,0)$ even if $p=0$.

### Why two tests suffice and one fails

The two probabilities recover the disk point. From there the rules above
predict the readout for any allowed sequence (`Predictive.same_iff`).

Now choose **one** fixed sequence. If it begins with a discarded measurement
or a reset, the two preparations in the table become identical. If it begins
with a rotation, take a pair the remaining sequence cannot distinguish and
apply the inverse rotation to both. For the empty sequence the first column
of the table suffices. This proves by induction that every single test
misses some pair (`one_test`). We count experimental settings with binary
readout. Estimating each probability may take many trials.

### Where quantum theory reappears

The predictor uses only real arithmetic. A separate file compares it with
[Bloch coordinates](https://doi.org/10.1017/CBO9780511976667).
With $r$ the component along $x$, the reference matrix is

$$\rho=\frac12\begin{pmatrix}1+z&r-iy\\r+iy&1-z\end{pmatrix}.$$

The field in chapter 6 gives $c=\cos(2t)$ and $s=\sin(2t)$. The component
$r$ never enters the readout for these controls. The theorem `column_run`
checks agreement for any initial unitary column and any allowed sequence.
The theorem `same_field_iff` shows that adding resets and discarded
measurements cannot distinguish preparations the fixed field already
confused. Arbitrary unitary controls can separate a previously
indistinguishable pair (`enlarged`).

The choice of tests, the sufficiency proof and its limit for this model
are part of our formalization. The disk and rotation rule are assumptions.
Deriving them from stochastic principles remains open.

## How many Markov states are needed?

Prepare zero and repeat the turn $(c,s)=(3/5,4/5)$. In each trial choose
the number of turns in advance and read only once at the end. Write $p_k$
for the probability of zero after $k$ turns. The update rule gives

| Turns $k$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $p_k$ | $1$ | $4/5$ | $9/25$ | $4/125$ | $49/625$ |

Could a mechanism with a few hidden states produce exactly this curve?
Try an initial distribution $a$, a column-stochastic matrix $M$ and
a probability $b_i$ of reading zero in each hidden state $i$. All three
are fixed. The prediction after $k$ steps is $b^\top M^k a$.

**Theorem.** To match the first $K$ exact probabilities, from $k=0$ to
$K-1$, the minimum number of states for $K\ge1$ satisfies

$$K-1\le m_{\min}(K)\le K.$$

The table above needs at least four states. Five suffice. A hundred
probabilities require at least 99 states. No fixed finite chain matches
the entire curve. We count exact probability values. A hundred individual
detector outcomes do not provide a hundred exact probabilities.

### Why so few data points can rule out a chain

We follow the spectral method of [Wolf and Pérez-García](https://arxiv.org/abs/0901.2542).
The proof for this turn and finite horizon is developed in
`Stochastic/Peripheral` and `Examples/MarkovMemory`.

1. **Recover the turn.** Center the signal with $z_k=2p_k-1$. The rotation
   gives $z_{k+2}=(6/5)z_{k+1}-z_k$. For the proof use $\lambda=(3+4i)/5$.
   In our convention $\lambda^k=z_k-i y_k$, so
   $$\lambda^k=(1+3i/4)z_k-(5i/4)z_{k+1}.$$
   The predictor can still use real arithmetic alone.
2. **Use the dimension.** In the chain, centering replaces $b_i$ with
   $2b_i-1$. Knowing $m+2$ consecutive values starting at zero recovers
   the powers of $\lambda$ through degree $m$. Let
   $\chi(X)=\sum_{j=0}^m d_j X^j$ be the characteristic polynomial of $M$.
   By Cayley–Hamilton, $\chi(M)=0$. Applying it to $a$ and $Ma$ makes
   both sums $\sum_j d_j z_j$ and $\sum_j d_j z_{j+1}$ vanish.
   The formula above gives $\chi(\lambda)=0$ (`root_of_samples`).
3. **Use positivity.** Take a left eigenvector $v$ for that root and a
   component $v_j$ of maximum modulus. Each $\lambda^k v_j$ is an average
   of the components of $v$ weighted by column $j$ of $M^k$. Since
   $|\lambda|=1$, the average stays on the boundary of the disk. Some
   component must equal it. There are at most $m$ components, so two of
   the first $m+1$ values repeat. As $v_j\ne0$, $\lambda$ is a root of
   unity (`stochastic_period`).
4. **Derive a contradiction.** If $\lambda$ were a root of unity, both
   it and its conjugate would be algebraic integers. Their sum $6/5$
   would be a rational algebraic integer and would have to be an integer
   (`aperiodic`). Thus $m$ states cannot match $m+2$ values (`markov_bound`).

For the upper bound use a cyclic clock with $K$ positions. Start at zero,
advance one position per step and assign probability $p_j$ to position $j$
(`clock`). This requires loading the entire table. The guarantee ends after
the first cycle.

### States, bits and errors

With known preparation and rotation we have no parameters to calibrate.
Start with $(A_0,B_0)=(1,0)$ and update two integers

$$(A_{k+1},B_{k+1})=(3A_k+4B_k,-4A_k+3B_k).$$

Then $(z_k,y_k)=(A_k,B_k)/5^k$. Each magnitude and the denominator
fit in $3k+1$ bits, plus signs. The reduced fraction for $p_k$ has
denominator exactly $5^k$, requiring at least $2k+1$ bits
(`storage`, `denominator`, `fraction`). This count concerns the explicit
fraction. You could store the rule and the time and recompute it. The
hidden-state bound does not imply a linear bit cost for a state index.

If you calibrate both initial probabilities within absolute error $\eta$
each and every centered coordinate update incurs at most $u$ absolute
error, then the readout error through step $K$ is at most $2\eta+Ku$
(`precision_budget`). This lets you choose arithmetic precision given
a tolerance. How many trials are needed to estimate probabilities at a
given confidence is a separate question.

For each fixed $m$, even allowing approximation, some $\varepsilon_m>0$
forces every $m$-state chain with $0\le b_i\le1$ to miss at least one of
the first $m+2$ probabilities by at least $\varepsilon_m$. The achievable
curves form a compact set and the target lies outside it (`positive_gap`).
The proof gives no numerical $\varepsilon_m$ or uniform bound across sizes.
For a related question about noisy sequential records see
[Fanizza, Lumbreras and Winter](https://arxiv.org/abs/2209.11225).

## One bit before Fourier

Suppose you know the joint distribution of every register just before the
last Fourier transform. You also know all remaining gates. Can you predict
whether the outcome will be even?

Consider [Shor’s circuit](https://arxiv.org/abs/quant-ph/9508027) from
[chapter 18](18-quantum-computing.md). The algorithm starts at zero. To
test what the circuit remembers, this project varies a single bit **before**
the Hadamard layer. With $N=256$ exponents, modulus 15 and base 2, the inputs
are 0 and 128. Both auxiliary registers start at zero.

| Input | Configuration before Fourier | Outcomes with positive probability |
|---|---|---|
| 0 | $(j,2^j\bmod 15,0)$ with uniform $j$ | 0, 64, 128, 192 |
| 128 | $(j,2^j\bmod 15,0)$ with uniform $j$ | Every odd number from 1 to 255 |

To estimate the middle column you would use fresh copies. Measuring these
registers in the same trial and discarding the result destroys interference
(`Shor.recorded`). Here we let the circuit run uninterrupted.

### The calculation for any compatible register

Let $N=2^{n+1}$ and let $r$ be the order of the base $a$ modulo $D$,
with $r\mid N/2$. Preparation $b\in\{0,1\}$ enters as $bN/2$.
The Hadamard layer gives amplitudes of modulus $1/\sqrt N$ and multiplies
the upper half by $(-1)^b$. Modular arithmetic permutes configurations.
Hence the full laws agree at this point (`cut_column`, `same_cut`).

Exponents $j$ and $j+N/2$ have the same work label. For outcome $k$,
the transform contributes a relative phase $e^{2\pi i k/2}=(-1)^k$.
Adding the pair gives a factor $1+(-1)^{b+k}$. **The parity of one final
readout identifies the preparation.**

To check for further zeros, pick a residue with first exponent $h<r$.
With $m=N/(2r)$ and $z=e^{2\pi i k/N}$ its amplitude is

$$
\frac{z^h}{N}\left(1+(-1)^{b+k}\right)\sum_{i=0}^{m-1}(z^r)^i.
$$

For odd $k$, $(z^r)^m=-1$ and the geometric sum cannot vanish.
For even $k$ it vanishes unless $z^r=1$, equivalently $N\mid rk$.
In our example $r=4$. Lean verifies both supports in full
(`paired`, `support_zero`, `support_high`, `fifteen`).

### The best prediction without the bit

Write $P_0,P_1$ for the final laws. Their disjoint supports give total
variation distance $d(P_0,P_1)=1$, where $d(P,Q)=\tfrac12\sum_k|P(k)-Q(k)|$.
Any common rule given only the intermediate distribution returns the same
prediction $Q$ for both. By the triangle inequality,

$$
1\le d(P_0,Q)+d(P_1,Q)\le 2\max_b d(P_b,Q).
$$

The optimal worst-case error is exactly $1/2$. A kernel that ignores the
configuration and returns $(P_0+P_1)/2$ attains it (`half_error`, `attain_half`).
This is an instance of [Le Cam’s comparison of experiments](https://doi.org/10.1214/aoms/1177700372).
With a single input we could always return its stored answer.

For these two inputs and this continuation, a deterministic label works
if and only if it takes different values on the two inputs (`bit_iff`).
One bit selects between the known laws (`one_bit`). Computing or storing
those laws still costs resources. Can we build a rule that updates the
relevant information step by step? In [chapter 19](19-integer-walk.md)
we try one on a simpler system.

## Four controls

Take the [two histories of chapter 17](17-gravity.md) and allow the sign
to persist with any probability $q$. Can a single calibration predict the
[whole table](roadmap.md#one-experiment-four-controls)? This project's test
combines [Hahn's echo](https://doi.org/10.1103/PhysRev.80.580) with the
comparison of interventions in [Pollock et al.](https://arxiv.org/abs/1801.09811).
We assume a classical source unaffected by the probe.

Here we prepare $+X$, rotate about $Z$ and read $X$. We extend the earlier
fixed-axis model by conditioning on the source. Given first sign $i=\pm1$,
the probe's $X,Y$ means are $(c,i s)$ with $c=\cos\alpha$, $s=\sin\alpha$.
Idling preserves them. Swapping levels negates $Y$. Discarding a $Z$
measurement gives $(0,0)$ and preparing $+X$ again gives $(1,0)$.
Call the resulting pair $(x_i,y_i)$.

For second sign $j$, sum the two contributions
$P(i,j)(1,x_i,y_i)$ to get $(w_j,X_j,Y_j)$. Equal signs have weight
$q/2$ per path and opposite signs $(1-q)/2$. No division is needed.
The second rotation gives $c X_j-j s Y_j$ along $X$. Thus only two
moments enter the final step at unit mass.

$$
A=X_++X_-,\quad B=Y_+-Y_-,\qquad P(+X)=\frac{1+cA-sB}{2}.
$$

Under free evolution $A=c$ and $B=(2q-1)s$. The echo flips $B$.
At $q=0$ and $q=1$ the incoming sign is fair and the probe alone has
means $(c,0)$ in both cases. Yet at $\alpha=\pi/4$ the free returns
are $1$ and $1/2$. A predictor given only these marginals must fail
on one history law. With known $q$ one can recompute $B$. The example
does not establish a minimum number of stored coordinates.

**Calibration and cost.** Estimate $q$ from the fraction of matching
sign pairs and $p$ from returns after a single kick on fresh probes.
Use $c=2p-1$ and choose $\alpha=\arccos c$ since the four laws depend
only on $c$ and $1-c^2$. The four paths take constant work per action.
In `ISM.FourControls`, `laws` and `distinguish` give the table and the
loss of identifiability at $s=0$. The theorem `stability` bounds the
absolute prediction error by $|\Delta q|+|\Delta\alpha|$ in radians.

For sampling, avoid inverting the cosine near its endpoints.
Since $|\Delta(c^2)|\le 4|\Delta p|$, all four predictions have error
at most $|\Delta q|+4|\Delta p|$. With $n$ independent trials per
frequency, the variance of each frequency is at most $1/(4n)$.
By Chebyshev's inequality and a union bound, both calibrations and four
measured returns are simultaneously within $t>0$ of their means except
with probability at most $6/(4nt^2)$. Hence each predicted return and
its observed frequency differ by at most $6t$ on that event of agreement.

Run [`python3 scripts/four_controls.py`](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/four_controls.py) at the repository root. It uses
ideal synthetic calibrations and checks 144 cases against complex
amplitudes, summing the two measurement outcomes incoherently.
The sampling argument and this numerical comparison are outside Lean.

## Echo between two ticks

Why can the echo fail in a constant field? For a persistent sign the
$X$ pulse leaves a relative phase $\pm(N_2-N_1)\theta$. Equal mean
intervals can differ on any given trial.

Here $p$ denotes the probability of recording a tick per block.
Prepare $+X$. Inspect the [four-site clock](20-pulse-geometry.md#a-four-site-clock)
at every step. Each block of two steps adds phase $\pm\theta$ to the probe.
The first recorded tick triggers the control and the second triggers the
$X$ readout. With recording efficiency $\eta$ after projection, blocks
tick independently with $p=\eta/2$. At zero efficiency the control never
fires. For $p>0$ the wait includes the successful block.

$$
\Pr(N=n)=p(1-p)^{n-1},\quad n\ge1,\qquad \mathbb E N=1/p.
$$

The initial sign is fair. It can change only at the control, with probability
$1-q$, independently of waits and action. The clock is a separate device.
To test direct disturbance we additionally assume an independent chance
$1-d$ of a discarded $Z$ measurement on the probe just before acting.
Monitoring the clock alone corresponds to $d=1$.

**Three schedules.** Compare two independent waits with two fixed durations
of $1/p$ blocks when this is an integer. Then save the first wait and
replay it by counting external steps. Both intervals retain their geometric
law but now $N_2=N_1$. The second readout is externally scheduled in this case.

At $p=1/4$, $\theta=\pi/2$ and $q=d=1$, each interval averages eight steps.
The table gives the probability of returning to $+X$.

| Schedule | Free | Echo | Discard | Reset |
|---|---:|---:|---:|---:|
| Fixed | 100% | 100% | 50% | 100% |
| Two waits | 49.44% | 52% | 50% | 44% |
| Replay | 42.86% | 100% | 50% | 44% |

{{#include ../timed-probe-lab.html}}

Raise the extra measurement probability to 20%. Echo return drops to
51.6% for two waits and 90% for replay. With a persistent sign, replay
calibrates $d=2P_{\rm echo}-1$. Estimate $p$ from ticks per block, $\theta$
from known pulse durations and $q$ from paired signs.

**Calculation.** For a positive sign sum the geometric series with $u=e^{i\theta}$.

$$
Z(u)=C+iS=\mathbb E[u^N]=\frac{pu}{1-(1-p)u},\qquad
|Z|^2=\frac{p^2}{p^2+2(1-p)(1-\cos\theta)}.
$$

The unequal-angle law is affine in each cosine and sine pair separately.
Independence lets us replace each pair by $(C,S)$. In table order the
four contrasts $2P-1$ are

$$
d[C^2-(2q-1)S^2],\quad d[C^2+(2q-1)S^2],\quad 0,\quad C.
$$

For fixed duration $n$ substitute $u^n$ for $Z$. For replay the mean
cosines of the sum and difference change from $C^2-S^2,C^2+S^2$ to
$\Re Z(u^2),1$. Weight these by $q,1-q$ for free evolution and reverse
the weights for echo. Multiply both contrasts by $d$.

For independent waits $P_{\rm echo}-P_{\rm free}=d(2q-1)S^2$.
With known calibration this difference identifies $q$ exactly when
$dS\ne0$. For $q=1$ the two losses separate.

$$
1-P_{\rm echo}=\frac{1-|Z|^2}{2}+\frac{(1-d)|Z|^2}{2}.
$$

The first term is positive for $p<1$ and $\cos\theta<1$. In the example,
$Z=(-3+4i)/25$ gives only 4% echo contrast at $d=1$. Replay cancels the
phase on every trial. The falling average does not establish irreversible
decoherence. The external grid and tick-synchronized sign update remain assumptions.

[Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/TimedProbe.lean) links the wait to the counter, sums two independent waits
and proves the loss split, identification and persistent-sign replay.
The general replay mixture was derived above. The [script](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/timed_probe.py)
checks 2,160 predictions against complex amplitudes by grouping waits
by phase without cutting off the tail.

## Exercises

1. (Paper) Check that $e^{+it\sigma_x} = \sigma_z\, e^{-it\sigma_x}\,\sigma_z$, and that
   $|DMD'|^2 = |M|^2$ entrywise for any diagonal unitaries $D$, $D'$. Then check that
   $|W D M|^2$ and $|W M|^2$ can differ, but $|W M D'|^2 = |W M|^2$ always.
2. (Paper) Show that a unitary $M$ with $|M_{ij}|^2 = \delta_{ij}$ is diagonal. Then count:
   how many real numbers does $\Gamma(t_1)$ leave undetermined for $n = 3$?
3. (Paper) Derive the expansion of $|(U(t)a)_0|^2$ for the qubit, and write
   $\mathrm{Im}(\bar a_0 a_1)$ in terms of $\langle\sigma_y\rangle$.
4. (Paper) For the qubit under $\sigma_x$, compute $U(t)^\dagger \sigma_z U(t)$ and check that
   $\mathcal O_S$ is spanned by $\mathbb 1$, $\sigma_z$ and $\sigma_y$. Which observable is
   missing?
5. (Paper) Check that $C$ commutes with $E$, that $C^2 = C^{\mathsf T}$, and that
   $i(C - C^{\mathsf T})$ is Hermitian. In the state $\psi = (1, \zeta, \zeta^2)/\sqrt3$ with
   $\zeta = e^{2\pi i/3}$, compute $\Gamma$ at every time and the circulation: what does
   the future of $\psi$ and of $\bar\psi$ have in common?
6. (Paper) Find the Bohr frequencies and components of $\sigma_x$ for $H = \mathrm{diag}(0,1)$,
   and check the theorem: both components have zero diagonal.
7. (Paper) For $H = \sigma_z + \sigma_x$, find the eigenvalues and eigenvectors, and check
   conditions 1–3: compute $|V|^2$ and its determinant. Then do the same for $H = \sigma_x$
   and see which condition fails.
8. (Paper) In the proof of the generic theorem, why is the $\omega = 0$ component the only
   one that sees the diagonal of $M$? Show that for $n = 2$ condition 1 is the same as a
   nondegenerate spectrum, but not for $n = 3$: find eigenvalues $\lambda_1, \lambda_2,
   \lambda_3$ that are distinct but whose Bohr frequencies are degenerate.
9. From $(1,0)$ apply the turn $(3/5,4/5)$ and its inverse. Repeat with a
   discarded measurement between them. What is the probability of zero?
10. For two preparations with $z=y=0$ and $r=1$ or $r=-1$, find a gate
    separating them. Why is it outside the predictor's controls?
11. Compute $p_4$ with the integer rule. When does the five-state clock first
    miss? What changes if the readout can depend on time?
12. For $K=100$ and $\eta=10^{-4}$, how much error per coordinate and turn
    can you allow to guarantee a readout error of at most $10^{-3}$?
13. Repeat the Fourier calculation with $N=8$, base 2 and modulus 7. Why
    does bin zero have positive probability for both inputs?
