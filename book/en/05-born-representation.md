# 5. The Born representation and unitary evolution

> Code: `Stochastic/Unistochastic.lean`, `Quantum/UnitaryProcess.lean`, `Quantum/Hamiltonian.lean`,
> `Quantum/SchrodingerEquation.lean`

## The physical idea

How do we connect a stochastic process with quantum mechanics? Through the Born rule. If
the system starts in configuration $j$, its quantum state is the basis vector
$|j\rangle$. After a time $t$ it is $U(t)|j\rangle$, and the probability of finding it in
$i$ is

$$\Gamma_{ij}(t) = |\langle i|U(t)|j\rangle|^2 = |U_{ij}(t)|^2.$$

The formula is the Born rule ([Born, 1926](https://doi.org/10.1007/BF01397477)).
Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) turns the usual reading
around. This formula does not describe "what happens upon measurement", but **the
transition probabilities of the underlying stochastic process**.

## The mathematics

**Definition (Born representation, following
[Barandes, 2023b](https://arxiv.org/abs/2309.03085)).** A complex matrix $\Theta$ is a
Born representation of $\Gamma$ if $\Gamma_{ij} = |\Theta_{ij}|^2$ for all $i,j$.

Every stochastic matrix has one: $\Theta_{ij} = \sqrt{\Gamma_{ij}}$ (Lean:
`ISM.isBornRep_sqrt`). So the existence of *some* Born representation is not the point.
What carries information is that $\Theta$ can be chosen with extra structure, such as
being unitary.

**Definition.** $\Gamma$ is **unistochastic** if it has a *unitary* Born representation.
It is a classic notion of linear algebra (see, for example,
[Życzkowski, Słomczyński, Kuś and Sommers, 2003](https://arxiv.org/abs/nlin/0112036)).

**Lemma.** If $U$ is unitary, its columns are unit vectors: $\sum_i |U_{ij}|^2 = 1$.

*Proof.* $U^\dagger U = \mathbb{1}$. The $(j,j)$ entry is
$\sum_i \overline{U_{ij}}\,U_{ij} = \sum_i |U_{ij}|^2 = 1$. $\blacksquare$

**Corollary.** Every unistochastic matrix is stochastic. The entries are squared moduli,
so they are $\geq 0$, and the lemma says the columns sum to 1.

**Theorem (from quantum to stochastic).** If $U(t)$ is unitary for every $t$ and
$U(0)=\mathbb{1}$, then $\Gamma_{ij}(t) = |U_{ij}(t)|^2$ defines a generalized stochastic
process.

*Proof.* By the corollary, each $\Gamma(t)$ is stochastic. Moreover
$\Gamma_{ij}(0) = |\delta_{ij}|^2 = \delta_{ij}$. $\blacksquare$

**Warning.** Not every stochastic matrix is unistochastic. The classic example is the
$3\times 3$ matrix
$$\tfrac{1}{2}\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix},$$
which is not. It is a well-known example from the literature on unistochastic matrices,
and exercise 1 asks you to prove it. Lean proves it for the same matrix with its rows
reordered (`ISM.not_isUnistochastic_nonUnistochastic`). That is why Barandes' theorem in the reverse
direction needs, in general, a **larger** configuration space. We will see it in
chapter 8.

## In Lean

```lean
def IsBornRep (Γ : Matrix n n ℝ) (Θ : Matrix n n ℂ) : Prop :=
  ∀ i j, Γ i j = ‖Θ i j‖ ^ 2

def IsUnistochastic (Γ : Matrix n n ℝ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup n ℂ, IsBornRep Γ U
```

`‖z‖` is the modulus of a complex number. The column lemma:

```lean
theorem unitary_col_normSq_sum {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (j : n) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def,
    Complex.conj_mul'] at h
  exact_mod_cast h
```

Step by step:
1. `mem_unitaryGroup_iff'` turns "$U$ is unitary" into $U^\dagger U = \mathbb{1}$, and
   `congrFun` twice keeps the $(j,j)$ entry.
2. `simp only [...]` expands that entry: the matrix product is a sum,
   $\overline{z}z = |z|^2$ and $\mathbb{1}_{jj} = 1$.
3. What remains is $\sum_i |U_{ij}|^2 = 1$ as an equality *in $\mathbb{C}$*.
   `exact_mod_cast` brings it down to $\mathbb{R}$.

We did this proof in the project. At first it was a `sorry`, left as a *good first
issue*.

The main theorem of the chapter is a **definition** with proofs inside:

```lean
noncomputable def ofUnitary (U : ℝ → Matrix n n ℂ) (hU : ∀ t, U t ∈ Matrix.unitaryGroup n ℂ)
    (h0 : U 0 = 1) : GenStochasticProcess n where
  Γ t := Matrix.of fun i j => ‖U t i j‖ ^ 2
  stochastic t _ := (isUnistochastic_normSq (hU t)).mem_colStochastic
  init := by
    ext i j
    by_cases h : i = j <;> simp [h0, Matrix.one_apply, h]
```

That Lean accepts `ofUnitary` *is* the proof of the theorem: to build a
`GenStochasticProcess` you must prove `stochastic` and `init`. `noncomputable` means that
the modulus of a complex number cannot be "computed" exactly on a computer, which is
irrelevant for proofs.

## Where $U(t)$ comes from: the Hamiltonian

`ofUnitary` accepts *any* unitary family with $U(0) = \mathbb{1}$. In textbook quantum
mechanics the family comes from a Hamiltonian: a Hermitian matrix $H$ ($H^\dagger = H$),
with

$$U(t) = e^{-itH} = \sum_{k \geq 0} \frac{(-itH)^k}{k!} \qquad (\hbar = 1),$$

the solution of the Schrödinger equation $i\,\dot U = H U$ with $U(0) = \mathbb{1}$ (see,
for instance, [Nielsen and Chuang, 2000](https://doi.org/10.1017/CBO9780511976667),
§2.2.2). Three facts make it a valid input for `ofUnitary`:

1. $U(0) = e^0 = \mathbb{1}$.
2. **Group law:** $U(s+t) = U(s)\,U(t)$, because $sH$ and $tH$ commute.
3. **Unitarity:** $U(t)^\dagger = e^{+itH^\dagger} = e^{itH} = U(-t)$, so
   $U(t)^\dagger U(t) = U(-t+t) = \mathbb{1}$.

In Lean (`Quantum/Hamiltonian.lean`) the exponential is Mathlib's `NormedSpace.exp`:

```lean
noncomputable def hamiltonianEvolution (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  exp ((-(t : ℂ) * I) • H)

theorem hamiltonianEvolution_add (H : Matrix n n ℂ) (s t : ℝ) :
    hamiltonianEvolution H (s + t) = hamiltonianEvolution H s * hamiltonianEvolution H t

theorem hamiltonianEvolution_mem_unitaryGroup {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (t : ℝ) : hamiltonianEvolution H t ∈ unitaryGroup n ℂ

noncomputable def GenStochasticProcess.ofHamiltonian (H : Matrix n n ℂ)
    (hH : H.IsHermitian) : GenStochasticProcess n
```

The unitarity proof is exactly the three steps above: `Matrix.exp_conjTranspose` moves the
$\dagger$ inside the exponential, `hH.eq` replaces $H^\dagger$ by $H$, and
`Matrix.exp_add_of_commute` gives the group law. Every finite-dimensional Hamiltonian
therefore yields a generalized stochastic process.

Even when $U$ obeys the group law, $\Gamma(s+t)=\Gamma(s)\Gamma(t)$
can fail. To prove indivisibility we must rule out **every** stochastic
factor at some cut. [Chapter 6](06-indivisible-qubit.md) does this for the qubit.

Try this example from the course. For $0\le r\le1$, set

$$G(r)=\frac12\begin{pmatrix}1+r&1-r\\1-r&1+r\end{pmatrix}.$$

Since $G(r)G(u)=G(ru)$, the process $\Gamma(t)=G(e^{-t^2})$ is divisible.
For $t\ge s\ge0$, the factor $G(e^{-(t^2-s^2)})$ takes $\Gamma(s)$ to
$\Gamma(t)$. Yet $\Gamma(2)=G(e^{-4})$ and $\Gamma(1)^2=G(e^{-2})$.
The factor can depend on both times.

## And conversely: why a Hamiltonian?

Chapter 8 constructs a unitary family on a space that may include an
environment. Summing over the environment recovers the original probabilities.
When does a unitary family $\Theta(t)$ come from a fixed Hamiltonian?
If $\Theta$ is
**continuous** and satisfies $\Theta(s+t) = \Theta(s)\,\Theta(t)$, then
$\Theta(t) = e^{-itH}$ for a Hermitian $H$, and $i\dot\Theta = H\Theta$ is the Schrödinger
equation.

*Proof (finite dimensions).* For small $\delta > 0$ the average $\frac1\delta\int_0^\delta
\Theta$ is close to $\Theta(0) = \mathbb 1$, so $M = \int_0^\delta \Theta$ is invertible. The
group law gives $\Theta(t)\,M = \int_0^\delta \Theta(t+s)\,ds = \int_t^{t+\delta}\Theta$, and
the right side is differentiable in $t$. So $\Theta$ is differentiable, with
$\dot\Theta(t) = (\Theta(t+\delta) - \Theta(t))M^{-1} = \Theta(t)\,A$, where
$A = (\Theta(\delta) - \mathbb 1)M^{-1}$. Then $\Theta(t)e^{-tA}$ has derivative
$\Theta A e^{-tA} - \Theta A e^{-tA} = 0$, so it is constant, equal to $\mathbb 1$:
$\Theta(t) = e^{tA}$. Unitarity gives $e^{tA^\dagger} = \Theta(t)^\dagger = \Theta(-t) =
e^{-tA}$ for every $t$; differentiating at $t = 0$, $A^\dagger = -A$. So $H = iA$ is
Hermitian and $\Theta(t) = e^{-itH}$. $\blacksquare$

That continuous one-parameter groups of matrices are exponentials is classical
(J. von Neumann, Math. Z. 30, 3 (1929)); in infinite dimensions it is Stone's theorem
(chapter 15). Read in this framework, it answers the question "what selects $\Gamma(t)$?":
time homogeneity of the Born representation, not a law for $\Gamma$ itself (chapter 13 shows
that $\Gamma$ obeys no autonomous law). Why nature should be time homogeneous in this sense
is a foundational question we leave open. This reading and the formalization are ours.

```lean
theorem exists_isHermitian_eq_hamiltonianEvolution {Θ : ℝ → Matrix n n ℂ}
    (hc : Continuous Θ) (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t)
    (hU : ∀ t, Θ t ∈ unitaryGroup n ℂ) :
    ∃ H : Matrix n n ℂ, H.IsHermitian ∧ ∀ t, Θ t = hamiltonianEvolution H t
```

## Exercises

1. (Paper) Prove that the $3\times 3$ matrix in the warning is not unistochastic. Hint:
   since $U_{21} = 0$ and $U_{32} = 0$, the inner product of columns 1 and 2 of $U$ has a
   single nonvanishing term, and it cannot be zero.
2. (Paper) If $\Theta$ is a Born representation of $\Gamma$ and $D$ is a diagonal matrix
   of phases ($|D_{ii}|=1$), are $D\Theta$ and $\Theta D$ also Born representations? This
   is the **gauge freedom** of the representation.
3. (Lean) Prove that every stochastic matrix has *some* Born representation. Hint:
   $\Theta_{ij} = \sqrt{\Gamma_{ij}}$. The library's proof is `ISM.isBornRep_sqrt`; try it
   before you look.
4. (Lean) Show that a diagonal Hamiltonian gives a trivial process: if $H$ is diagonal
   and Hermitian, then `(GenStochasticProcess.ofHamiltonian H hH).Γ t = 1` for every $t$.
   Hint: `Matrix.exp_diagonal`. Physically, the configurations are energy eigenstates,
   which only pick up phases.
