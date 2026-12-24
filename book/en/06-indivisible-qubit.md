# 6. The indivisible qubit: interference seen from the stochastic side

> Code: `IndivisibleStochasticMechanics/Examples/Qubit.lean`

This is the project's first result "with physics": a concrete quantum system whose
stochastic process we **prove** to be indivisible.

The thesis that interference and indivisibility are two faces of the same phenomenon is
Barandes' ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)). The concrete example,
with this Hamiltonian and these times, was put together for this course, and the formal
proof in Lean is ours.

## The system

Two configurations, $\mathcal{C} = \{0, 1\}$, with Hamiltonian $H = \sigma_x$. The
evolution is

$$U(t) = e^{-it\sigma_x} = \cos t\,\mathbb{1} - i\sin t\,\sigma_x = \begin{pmatrix}\cos t & -i\sin t\\ -i\sin t & \cos t\end{pmatrix},$$

and the Born rule gives

$$\Gamma(t) = \begin{pmatrix}\cos^2 t & \sin^2 t\\ \sin^2 t & \cos^2 t\end{pmatrix}.$$

These are the dynamics of **Rabi oscillations**
([Rabi, 1937](https://doi.org/10.1103/PhysRev.51.652)): the system goes from $0$ to $1$
and back.

## Three key times

| $t$ | $\Gamma(t)$ | Interpretation |
|---|---|---|
| $0$ | $\begin{pmatrix}1&0\\0&1\end{pmatrix}$ | nothing has happened |
| $\pi/4$ | $\begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix}$ | complete mixing: the current configuration says nothing about the initial one |
| $\pi/2$ | $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ | deterministic swap: $0 \to 1$ and $1 \to 0$ with certainty |

## The argument

**Theorem.** $t' = \pi/4$ is not a division event. Hence the process is indivisible.

*Proof.* Suppose it were. Then there would be a matrix $\Delta$ with
$\Gamma(\pi/2) = \Delta\,\Gamma(\pi/4)$. But the two columns of $\Gamma(\pi/4)$ are equal,
both $(1/2,1/2)^T$. The columns of $\Delta\,\Gamma(\pi/4)$ are $\Delta$ applied to the
columns of $\Gamma(\pi/4)$, so they are also equal to each other. And the columns of
$\Gamma(\pi/2)$ are $(0,1)^T$ and $(1,0)^T$, which are different. Contradiction.
$\blacksquare$

There is a notable detail: **$\Delta$ does not even need to be stochastic**. No linear law
can "unmix" a distribution that has already forgotten the initial condition.

## What it means physically

At $\pi/4$ the system is in $0$ or in $1$ with probability $1/2$, *whatever* the initial
configuration. If the process were Markovian, the configuration at $\pi/4$ would be all
that matters for the future, and the system would have lost forever the memory of where
it started. Yet at $\pi/2$ it "remembers" perfectly: the outcome depends with certainty on
the initial configuration.

In quantum language, that is **interference**: amplitudes recombine coherently. In
stochastic language, it is **indivisibility**: the laws condition on time $0$, not on
time $\pi/4$. They are two descriptions of the same phenomenon, and that is Barandes'
thesis in a concrete case.

## In Lean

The unitary evolution:

```lean
noncomputable def U (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), -I * Real.sin t; -I * Real.sin t, Real.cos t]
```

`!![a, b; c, d]` is Mathlib's notation for explicitly written matrices. We prove that it
is unitary (`U_mem_unitaryGroup`) and that `U 0 = 1` (`U_zero`). We also prove that this
explicit matrix really is the exponential of the previous chapter,
`U t = hamiltonianEvolution σx t` (`U_eq_hamiltonianEvolution`). The proof diagonalizes
$\sigma_x = P\,\mathrm{diag}(1,-1)\,P^{-1}$ with $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$,
so that $e^{-it\sigma_x} = P\,\mathrm{diag}(e^{-it}, e^{it})\,P^{-1}$, and then uses
$e^{\pm it} = \cos t \pm i \sin t$. With that, the previous
chapter gives us the process for free:

```lean
noncomputable def process : GenStochasticProcess (Fin 2) :=
  GenStochasticProcess.ofUnitary U U_mem_unitaryGroup U_zero
```

We compute $\Gamma(t)$ explicitly (`process_Γ`), and then comes the central theorem:

```lean
theorem not_isDivisionEvent_pi_div_four : ¬ process.IsDivisionEvent (Real.pi / 4) := by
  rintro ⟨-, Δ, hΔ⟩
  have h := (hΔ (Real.pi / 2) (by linarith [Real.pi_pos])).2
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [process_Γ, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  linarith
```

Line by line:
1. `rintro ⟨-, Δ, hΔ⟩`: "suppose it is a division event, with witness $\Delta$".
2. `have h := ...`: we apply the hypothesis at $t = \pi/2$, after checking that
   $\pi/2 \geq \pi/4$.
3. `h00`, `h01`: we look at the $(0,0)$ and $(0,1)$ entries of the matrix equality.
4. `simp`: substitutes the concrete values. The entries become
   - $(0,0)$: $0 = \tfrac12\Delta_{00} + \tfrac12\Delta_{01}$
   - $(0,1)$: $1 = \tfrac12\Delta_{00} + \tfrac12\Delta_{01}$
5. `linarith`: from these, $0 = 1$, which is absurd.

It is exactly the "equal columns" argument on paper, restricted to the first row.
Finally:

```lean
theorem process_isIndivisible : process.IsIndivisible := fun h =>
  not_isDivisionEvent_pi_div_four (h _ (by positivity))
```

"If it were divisible, $\pi/4$ would be a division event, and we just saw that it is
not."

## All the division events

The argument for $\pi/4$ used that the columns of $\Gamma(\pi/4)$ are equal. Other times
need a different argument, and it gives the complete answer.

**Theorem.** $t' \geq 0$ is a division event of the qubit if and only if $t'$ is a
multiple of $\pi/2$: $t' \in \{0, \pi/2, \pi, 3\pi/2, \dots\}$.

*Proof.* If $t' = k\pi/2$, then $\Gamma(t')$ is the identity ($k$ even) or the swap
($k$ odd). Either way $\Gamma(t')^2 = \mathbb{1}$, so $\Delta(t \leftarrow t') = \Gamma(t)\,\Gamma(t')$
works: it is a product of stochastic matrices, hence stochastic, and
$\Delta\,\Gamma(t') = \Gamma(t)\,\Gamma(t')^2 = \Gamma(t)$.

If $t'$ is not a multiple of $\pi/2$, then $c = \cos^2 t'$ and $s = \sin^2 t'$ are both
strictly positive. Take a later time $t \geq t'$ where the system has swapped,
$\Gamma(t) = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ (any $t = m\pi + \pi/2$ with $m$ large
enough). The first row of $\Gamma(t) = \Delta\,\Gamma(t')$ reads

$$0 = \Delta_{00}\,c + \Delta_{01}\,s, \qquad 1 = \Delta_{00}\,s + \Delta_{01}\,c.$$

$\Delta$ is stochastic, so its entries are nonnegative. In the first equation a sum of
nonnegative terms is $0$, and $c, s > 0$, so $\Delta_{00} = \Delta_{01} = 0$. The second
equation then says $1 = 0$. $\blacksquare$

Here, unlike at $\pi/4$, stochasticity of $\Delta$ is essential. Whenever
$\cos 2t' \neq 0$, which is the determinant of $\Gamma(t')$, the inverse exists and
$\Delta = \Gamma(t)\,\Gamma(t')^{-1}$ solves the equation. It just has negative entries: it
is a valid *linear* law, but not a *stochastic* one.

The picture is clear. The process "restarts" exactly at the times when $\Gamma$ is a
permutation, that is, when the configuration at $t'$ determines the initial one. Between
those times it is indivisible. The general idea that division events are where the
process can be restarted is Barandes' ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)).
The divisibility of two-configuration dynamics has been characterized in general, with a
geometric picture in the space of $2\times 2$ stochastic matrices, by [Pimenta, 2025](https://arxiv.org/abs/2505.08785); our theorem
is a special case, worked out directly for this course. The Lean proof is ours.

In Lean:

```lean
theorem isDivisionEvent_iff_exists_nat (t' : ℝ) :
    process.IsDivisionEvent t' ↔ ∃ k : ℕ, t' = k * (Real.pi / 2)

theorem isDivisionEvent_pi_div_two : process.IsDivisionEvent (Real.pi / 2)

theorem not_isDivisionEvent_of_mem_Ioo {t' : ℝ} (ht : t' ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ process.IsDivisionEvent t'
```

The core is `isDivisionEvent_iff`, which states the condition as $\sin 2t' = 0$
(recall $\sin 2t' = 2 \sin t' \cos t'$). The proof follows the paper argument: the later
time is `m * π + π / 2` with `m = ⌈t' / π⌉₊` (the ceiling, a natural number), and
`nonneg_of_mem_colStochastic` gives the nonnegative entries of $\Delta$.

## Interference, quantified

> Code: `IndivisibleStochasticMechanics/Quantum/Interference.lean`

Why does the process fail to divide at $\pi/4$? Split the evolution at $t'$: write
$U(t) = W\,U(t')$ with $W = U(t)\,U(t')^\dagger$. The Born rule gives

$$\Gamma_{ij}(t) = \Big|\sum_k W_{ik}\,U_{kj}(t')\Big|^2
= \sum_k |W_{ik}|^2\,\Gamma_{kj}(t') \;+\; I_{ij}(t,t'),$$

where the **interference term** $I_{ij}$ collects the cross terms $k \neq l$,
$\sum_{k\neq l} \mathrm{Re}\big(\overline{W_{ik}U_{kj}}\,W_{il}U_{lj}\big)$. The first term is
what a Markov chain would do: go to $k$ at $t'$, then jump with the unistochastic
probabilities $|W|^2$. The second is the correction. If it vanishes for every $t \geq t'$,
then $\Delta(t) = |W|^2$ works and $t'$ is a division event.

For the qubit from $\pi/4$ to $\pi/2$, $W = U(\pi/4)$ and every $|W_{ik}|^2 = 1/2$. The
"classical" term gives a staying probability of $1/2$, but the system has certainly
swapped, $\Gamma_{00}(\pi/2) = 0$. The interference term is exactly $-1/2$
(`ISM.Qubit.interference_pi_div_four`). The decomposition itself is elementary algebra; it
makes concrete, in Barandes' framework
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)), the link between interference and
indivisibility.

```lean
theorem GenStochasticProcess.ofUnitary_Γ_eq_add_interference ... (t t' : ℝ) (i j : n) :
    (ofUnitary U hU h0).Γ t i j =
      ((Matrix.of fun i k => ‖(U t * (U t')ᴴ) i k‖ ^ 2) * (ofUnitary U hU h0).Γ t') i j +
        interference (U t * (U t')ᴴ) (U t') i j
```

## Every Hamiltonian, not just this one

> Code: `IndivisibleStochasticMechanics/Quantum/HamiltonianDivision.lean`

Exercise 4 below has a general answer. For **any** Hermitian $H$ and the process
$\Gamma(t) = |e^{-itH}|^2$:

**Theorem.** $t' \geq 0$ is a division event if and only if $\Gamma(t')$ is a permutation
matrix (every entry is $0$ or $1$).

**Corollary.** A Hamiltonian process is divisible only if $\Gamma(t) = \mathbb{1}$ for all
$t \geq 0$. Every other Hamiltonian process is indivisible.

*Idea of the proof.* If $\Gamma(t')$ is a permutation $X$, then $\Delta(t) = \Gamma(t)X^T$
works. Conversely, three ingredients:

1. **Recurrence.** The unitary group is compact, so the sequence $U(k)$, $k \in \mathbb{N}$,
   has a convergent subsequence $U(\varphi(m))$. Then $U(\varphi(2m) - \varphi(m)) =
   U(\varphi(2m))U(\varphi(m))^\dagger \to \mathbb{1}$: the evolution returns arbitrarily
   close to the identity at arbitrarily late times $T$.
2. **Compactness of the stochastic matrices.** At those times $\Gamma(T) = \Delta(T)\,\Gamma(t')$
   and $\Gamma(T) \to \mathbb{1}$. A subsequence of $\Delta(T)$ converges to a stochastic
   $\Delta^*$ with $\Delta^*\,\Gamma(t') = \mathbb{1}$.
3. **Barandes' lemma** ([Barandes, 2025](https://arxiv.org/abs/2507.21192), §2.2,
   footnote 7): a stochastic matrix with a nonnegative inverse has only $0$ and $1$
   entries. $\blacksquare$

The corollary follows by continuity: each entry of $\Gamma(t)$ is continuous, starts at
$0$ or $1$, and could only change by passing through $1/2$, which the theorem forbids.

Barandes argues that intermediate times of unistochastic evolutions are not division
events ([Barandes, 2025](https://arxiv.org/abs/2507.21192)), and
[Benatti, Chruściński and Nichele, 2024](https://arxiv.org/abs/2405.05794) show that the
classical reduction of a unitary dynamics loses P-divisibility. The precise statement
above, for our definition of division event, and its proof are, as far as we know,
original to this project. For the triangle of chapter 12 it gives the division events at
once: the multiples of $2\pi/3$ (`ISM.Triangle.isDivisionEvent_iff`).

```lean
theorem GenStochasticProcess.ofHamiltonian_isDivisionEvent_iff {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (t' : ℝ) :
    (ofHamiltonian H hH).IsDivisionEvent t' ↔
      0 ≤ t' ∧ ∀ i j, (ofHamiltonian H hH).Γ t' i j = 0 ∨ (ofHamiltonian H hH).Γ t' i j = 1

theorem GenStochasticProcess.ofHamiltonian_isIndivisible_iff {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (ofHamiltonian H hH).IsIndivisible ↔ ∃ t, 0 ≤ t ∧ (ofHamiltonian H hH).Γ t ≠ 1
```

## Divisible at first?

> Code: `IndivisibleStochasticMechanics/Stochastic/FiniteHorizon.lean`,
> `IndivisibleStochasticMechanics/Quantum/InitialDivision.lean`,
> `IndivisibleStochasticMechanics/Examples/InitialDivision.lean`

The proof above waits for the system to return close to its starting point, which can
take extremely long. What if we only watch for a while? Say that $t'$ **divides up to the
horizon $T$** if the stochastic factor exists for every $t \in [t', T]$, and that the
process is **divisible on $[0, T]$** if every time in the window divides up to $T$. A time
is a division event exactly when it divides up to every horizon
(`isDivisionEvent_iff_forall_until`).

**The qubit.** The contrast between the two columns of $\Gamma(t)$ is $\cos 2t$, and a
stochastic matrix cannot increase it. A factor from $s$ to $t$ exists if and only if
$|\cos 2t| \leq |\cos 2s|$ (`Qubit.exists_factor_iff`). For $0 < t' < \pi/2$ this gives the
exact horizon $\max(t', \pi/2 - t')$, and therefore:

**Theorem.** The qubit is divisible on $[0, T]$ if and only if $T \leq \pi/4$.

Up to $\pi/4$ a Markov process with time-dependent rates gives the same probabilities from
$t = 0$. Indivisibility appears when lost contrast comes back. In substance this is in
[Pimenta, 2025](https://arxiv.org/abs/2505.08785) (§V.3, eqs. 59–60), who computes the
factor and observes that the process is divisible while its matrix moves towards the
centre. The finite-horizon statement and the Lean proof are ours.

**All links open.** For small times $\Gamma_{ij}(t) \approx |H_{ij}|^2 t^2$ when $i \neq j$,
so the instantaneous rate from $j$ to $i$ is about $2|H_{ij}|^2\,t > 0$. Nonnegative rates
characterize divisibility ([Benatti, Chruściński and Nichele, 2024](https://arxiv.org/abs/2405.05794)).

**Theorem.** If $H_{ij} \neq 0$ for all $i \neq j$, the process is divisible on some
$[0, T]$ with $T > 0$.

**A missing link.** If $H_{ij} = 0$, the system can only go from $j$ to $i$ through
intermediate sites, and the leading rate at time $s$ is $s^3 B_{ij}$, with

$$B_{ij} = \Big|\sum_k H_{ik}H_{kj}\Big|^2 - 2\sum_k |H_{ik}|^2\,|H_{kj}|^2.$$

The first term is the interference of the two-step paths. The second is what consecutive
Markov jumps through the same sites would already contribute.

**Theorem.** If $B_{ij} < 0$ for one missing link, the process is not divisible on any
$[0, T]$ with $T > 0$. If $B_{ij} > 0$ for every missing link, it is divisible on some such
window.

The theorem does not decide $B_{ij} = 0$. With a single intermediate site
$B_{ij} = -|H_{ik}H_{kj}|^2 < 0$, so a chain of three or more sites with links only between
neighbours is indivisible from the start. By the Cauchy–Schwarz inequality, $m$
intermediate sites give $B_{ij} \leq (m-2)\sum_k |H_{ik}|^2|H_{kj}|^2$ (on paper, not
formalized): at least three paths are needed for a positive balance. In the complete graph
with one missing link and all other links equal to $1$, $B = m^2 - 2m$ with $m = N - 2$:

| Sites $N$ | $B$ | At first |
|---|---|---|
| 3 | $-1$ | indivisible (`ThreePath.not_isDivisibleUntil`, with links $1/\sqrt2$) |
| 4 | $0$ | not decided by the theorem |
| 5 | $3$ | divisible (`almostComplete_five`) |

The two theorems for general $H$ are, as far as we know, original to this project. Our
literature search was short, so tell us if you know an earlier source. They depend on the
configuration basis and concern only the probabilities from $t = 0$, not what happens if
someone measures in between.

```lean
theorem exists_isDivisibleUntil_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hq : ∀ i j, i ≠ j → H i j = 0 → 0 < twoStepBalance H i j) :
    ∃ T, 0 < T ∧ (ofHamiltonian H hH).IsDivisibleUntil T

theorem not_isDivisibleUntil_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian) {i j : n}
    (hij : i ≠ j) (h0 : H i j = 0) (hq : twoStepBalance H i j < 0) {T : ℝ} (hT : 0 < T) :
    ¬ (ofHamiltonian H hH).IsDivisibleUntil T
```

*Idea of the proof.* Off the diagonal, the entries of $\Gamma(t)\,\Gamma(s)^{-1}$ start at
$0$ when $t = s$, and their derivative is $\sum_k \Gamma'_{ik}(t)\,(\Gamma(s)^{-1})_{kj}$.
For a missing link this is $t^3\big(A + (s/t)^2 C\big)$, where
$A \to |\sum_k H_{ik}H_{kj}|^2$ and $C \to -2\sum_k |H_{ik}|^2|H_{kj}|^2$. Since
$0 \leq (s/t)^2 \leq 1$, the sum is nonnegative when both $A$ and $A + C$ are positive. At
$t = s$ it has the sign of $B_{ij}$. $\blacksquare$

In [Chapter 18](18-quantum-computing.md) the same equal-column argument
applies to two gates that cancel. There we compute the minimum error of any
stochastic rule on the intermediate register.

## Exercises

1. (Paper) Give a second proof that no $t' \in (0, \pi/2)$ other than $\pi/4$ is a
   division event. Write
   $\Gamma(t) = \tfrac12\begin{pmatrix}1+\lambda & 1-\lambda\\ 1-\lambda & 1+\lambda\end{pmatrix}$
   with $\lambda = \cos 2t$, compute $\Gamma(t)\,\Gamma(t')^{-1}$, and use exercise 2 of
   chapter 4.
2. (Paper) Compute $\Delta = \Gamma(\pi/2)\,\Gamma(\pi/6)^{-1}$ explicitly and find its
   negative entries.
3. (Lean) Prove that $\Gamma$ has period $\pi$: `process.Γ (t + Real.pi) = process.Γ t`.
   Hint: `process_Γ`, `Real.cos_add_pi`, `Real.sin_add_pi`.
4. (To think about) At $\pi/2$ the system "restarts". Is it a coincidence that this
   happens exactly when $U(\pi/2)$ is, up to phases, a permutation? (No: see the section
   "Every Hamiltonian, not just this one" above.)
5. (Paper) Compute the interference term $I_{01}(\pi/2, \pi/4)$ and check that the two
   terms add up to $\Gamma_{01}(\pi/2) = 1$.
6. (Paper) Four sites form a ring, with equal links between neighbours only. Compute
   $B_{ij}$ for a pair of opposite sites. What does the theorem say? What changes if one
   link has the opposite sign?
