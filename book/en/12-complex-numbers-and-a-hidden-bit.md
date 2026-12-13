# 12. Complex numbers and a hidden bit

> Code: `IndivisibleStochasticMechanics/Quantum/RealDilation.lean`,
> `IndivisibleStochasticMechanics/Examples/Qubit.lean`,
> `IndivisibleStochasticMechanics/Examples/Triangle.lean`,
> `IndivisibleStochasticMechanics/Quantum/Identifiability.lean`,
> `IndivisibleStochasticMechanics/Quantum/IdentifiabilityLevels.lean` and
> `IndivisibleStochasticMechanics/Examples/RulerQutrit.lean`

## The physical idea

In every chapter so far the Born representation $\Theta(t)$ has been a **complex** matrix.
In indivisible stochastic mechanics, though, the physical content is the transition
probabilities $\Gamma_{ij}(t)$, which are real numbers. So do we really need complex
numbers?

For a single time we do not. The dilation of chapter 8 has real columns $\sqrt{\Gamma_{ij}}$,
so every stochastic matrix is the marginal of a *real* orthogonal matrix. The question is
about whole families. A Hamiltonian process $\Gamma(t) = |e^{-itH}|^2$ comes from a
**one-parameter group**: a family $U(t)$ with $U(0) = \mathbb 1$ and $U(s+t) = U(s)\,U(t)$
(chapter 5). We want a real description that keeps that structure.

The classic answer is that you can trade $\mathbb{C}$ for **one extra bit**. Stueckelberg
showed that quantum theory can be written on a *real* Hilbert space of twice the
dimension, provided it carries an operator $J$ with $J^2 = -1$
(E. C. G. Stueckelberg, Helv. Phys. Acta 33, 727 (1960); see also
[Myrheim, 1999](https://arxiv.org/abs/quant-ph/9905037)). Barandes uses the same
construction for indivisible processes
([Barandes, 2025, §4.2](https://arxiv.org/abs/2507.21192)), and argues that this $J$ *is*
$\mathbb{C}$ in disguise ([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)).

The chapter has four steps:

1. **Realification**, the dictionary that writes a complex matrix as a real one of twice
   the size.
2. **The hidden bit**: every Hamiltonian process is the marginal of a real orthogonal group,
   and the extra structure it needs is exactly $\mathbb C$.
3. **When no bit is needed**: for some Hamiltonians, the qubit of chapter 6 among them, a
   real rotation of the configurations themselves is enough.
4. **When the bit is necessary**: for others, even *real* ones such as a triangle of three
   configurations, it is not.

## Two words we will need

Chapter 5 called a stochastic matrix **unistochastic** if $\Gamma_{ij} = |U_{ij}|^2$ for a
unitary $U$. The real version is:

**Definition (orthostochastic).** $\Gamma$ is orthostochastic if $\Gamma_{ij} = O_{ij}^2$ for
a real **orthogonal** matrix $O$ ($O^{\mathsf T} O = \mathbb 1$).

Every orthogonal matrix is unitary, so every orthostochastic matrix is unistochastic. The
question of this chapter is when the converse holds, not for one matrix but for a whole
family $\Gamma(t)$.

## Realification

Write a complex matrix as $U = A + iB$ with $A$, $B$ real. Its **realification** is the
real matrix
$$\mathrm{realify}(U) = \begin{pmatrix} A & -B \\ B & A \end{pmatrix}$$
on the configurations $n \times \{\text{re}, \text{im}\}$. In Lean the extra label is a
`Bool`: `false` for the real part and `true` for the imaginary part. The extra bit records
whether an amplitude is stored as a real or as an imaginary part.

Where does the formula come from? A complex vector $v = x + iy$ is stored as the pair
$(x, y)$. Then $Uv = (Ax - By) + i(Bx + Ay)$, which is the block matrix above acting on
$(x, y)$. So realification turns $Uv$ into ordinary real matrix multiplication. It respects
sums and products, and it sends $U^\dagger = A^{\mathsf T} - iB^{\mathsf T}$ to the
transpose:
$$\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V), \qquad
\mathrm{realify}(U^\dagger) = \mathrm{realify}(U)^{\mathsf T}.$$
Two consequences follow:

- a unitary matrix becomes a real **orthogonal** matrix;
- since realification is continuous, it commutes with the exponential:
  $\mathrm{realify}(e^{X}) = e^{\mathrm{realify}(X)}$.

Moreover, $|U_{ij}|^2 = A_{ij}^2 + B_{ij}^2$ is exactly the sum, over the hidden bit, of
the squared entries of $\mathrm{realify}(U)$ in column $(j, b)$, **whatever $b$ is**. For
$b = \text{re}$ that column is $(A_{\cdot j}, B_{\cdot j})$; for $b = \text{im}$ it is
$(-B_{\cdot j}, A_{\cdot j})$.

## Trading ℂ for a hidden bit

Put these facts together for $U(t) = e^{-itH}$. The real generator
$$\mathcal{A} = \mathrm{realify}(-iH)$$
is antisymmetric ($\mathcal{A}^{\mathsf T} = -\mathcal{A}$) when $H$ is Hermitian, and
$\mathrm{realify}(e^{-itH}) = e^{t\mathcal{A}}$.

**Theorem (hidden bit).** For every Hermitian $H$, the matrices $e^{t\mathcal{A}}$ form a
real orthogonal one-parameter group on $n\times\mathrm{Bool}$, and
$$\Gamma_{ij}(t) = \sum_{a} \big(e^{t\mathcal{A}}\big)_{(i,a),(j,b)}^2$$
for either initial value $b$ of the bit.

In the language of chapter 8, the bit is an **environment of size two** and the dilating
matrix is real. There is one important difference from that chapter: there the unitary
$U(t)$ was chosen independently at each time, while here $e^{t\mathcal{A}}$ is a genuine
group, $e^{(s+t)\mathcal{A}} = e^{s\mathcal{A}} e^{t\mathcal{A}}$.

## The bit is not free structure

The realified matrices are not arbitrary real matrices. Every one of them commutes with
$$J = \mathrm{realify}(i\cdot \mathbb 1), \qquad J^2 = -\mathbb 1, \qquad J^{\mathsf T} = -J,$$
which on each block is the rotation by a quarter turn
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$: it is "multiplication by $i$" written in
real components. We prove the converse too: **a real matrix on $n\times\mathrm{Bool}$
commutes with $J$ if and only if it is the realification of a complex matrix.** The real
description with a hidden bit is therefore the complex description written out in
components. That is Barandes' point
([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)): an operator $J$ with
$J^2 = -\mathbb 1$ that commutes with all the dynamics is $\mathbb{C}$, under another name.

## When no hidden bit is needed

Sometimes the bit is not needed. To say when, recall the **gauge freedom** of exercise 2 of
chapter 5: multiplying the configurations by phases does not change any $|U_{ij}|^2$. On a
Hamiltonian, the phases $d_i$ ($|d_i| = 1$) act as $H_{ij} \mapsto \bar d_i H_{ij} d_j$, and
$e^{-itH}$ changes to $D^\dagger e^{-itH} D$ with $D = \operatorname{diag}(d)$, which has the
same squared moduli.

Suppose that $H$ is **gauge-equivalent to a purely imaginary matrix**: there are phases
$d_i$ and a real matrix $S$ with
$$H_{ij} = \bar d_i\,(i S_{ij})\,d_j .$$
Then $-itH = D^\dagger (tS) D$, so $e^{-itH} = D^\dagger e^{tS} D$, and the phases drop out
of the squared moduli:

**Theorem (no hidden bit).** Under that hypothesis, $\Gamma_{ij}(t) = (e^{tS})_{ij}^2$,
and $e^{tS}$ is a real orthogonal one-parameter group on the configurations themselves.
Hermiticity forces $S^{\mathsf T} = -S$.

In particular every $\Gamma(t)$ is orthostochastic, and the orthogonal matrices form a
group.

**The qubit.** For $H = \sigma_x$ take $d = (1, i)$. Then
$D\sigma_x D^\dagger = \sigma_y = iS$ with
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0\end{pmatrix}$, and $e^{tS}$ is the plane rotation
$$e^{tS} = \begin{pmatrix} \cos t & -\sin t \\ \sin t & \cos t \end{pmatrix}.$$
Its squared entries are the $\cos^2 t$ and $\sin^2 t$ of chapter 6. So the indivisible
qubit is the shadow of an ordinary **real rotation** of the plane, with no complex number
and no hidden bit. The indivisibility is still there: a rotation by $\pi/4$ followed by
another rotation by $\pi/4$ is a rotation by $\pi/2$, but the squared entries do not
compose that way.

**Credit and limits.** The theorem is elementary. That the phases on the edges of a
Hamiltonian are partly a gauge freedom, and that only the phases around closed loops are
invariant, is standard in the theory of chiral quantum walks
([Zimborás et al., 2013](https://arxiv.org/abs/1208.4049)). As far as we know, the reading
"no hidden bit is needed for these Hamiltonians" in the setting of indivisible processes
is ours. The condition is only **sufficient**. Characterizing exactly which Hamiltonian
processes are realized by a real orthogonal group with no extra dimension, and whether
every real realization must commute with some $J$, are open questions in
[`ROADMAP.md`](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md).

## When the bit is necessary: the triangle

The bit cannot always be removed, not even for a **real** Hamiltonian. Take three
configurations, each connected to the other two:
$$H = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}.$$
It helps to think of $H$ as a **graph**: the configurations are vertices, and there is an
edge between $i$ and $j$ when $H_{ij} \ne 0$. Here the graph is a triangle. The evolution
$e^{-itH}$ with $H$ the adjacency matrix of a graph is called a *continuous-time quantum
walk* on that graph.

$H$ has eigenvalue $2$ on $(1,1,1)$ and $-1$ on the plane orthogonal to it, and
diagonalizing it gives

**Theorem (the triangle).**
$$\Gamma_{ii}(t) = \frac{5 + 4\cos 3t}{9}, \qquad
\Gamma_{ij}(t) = \frac{2 - 2\cos 3t}{9}\quad (i\neq j).$$

At $t = 2\pi/9$ we have $\cos 3t = -\tfrac12$, so **every** entry equals $\tfrac13$: at
that instant the system has completely forgotten where it started. Quantum walks on the
complete graph $K_3$ are known to mix uniformly like this
([Ahmadi et al., 2003](https://arxiv.org/abs/quant-ph/0209106)).

Now suppose a real orthogonal $3\times 3$ matrix $O$ had $O_{ij}^2 = \tfrac13$ for all
$i, j$. Its first two rows are orthogonal, so
$O_{00}O_{10} + O_{01}O_{11} + O_{02}O_{12} = 0$. But each term is $\pm\tfrac13$, and a sum
of three numbers $\pm\tfrac13$ is never zero. So the uniform matrix is **not
orthostochastic**. This is the classic example of a unistochastic matrix that is not
orthostochastic ([Bengtsson et al., 2005](https://arxiv.org/abs/math/0402325)). It amounts
to the fact that there is no real *Hadamard matrix* of order 3, that is, no $3\times 3$
matrix with entries $\pm 1$ and orthogonal rows.

**Theorem (the triangle needs the bit).** No family of real orthogonal matrices on the
three configurations, whether a one-parameter group or not, has $\Gamma(t)$ as its matrix
of squared entries. In particular $H$, although real, is not gauge-equivalent to a purely
imaginary matrix.

The second statement is proved from the stochastic side: a gauge-imaginary $H$ would make
every $\Gamma(t)$ orthostochastic. You can also see it directly. The product
$H_{01}H_{12}H_{20} = 1$ around the triangle does not change under gauge transformations
(each $d_i$ appears once with a bar and once without), while for $iS$ it equals
$-i\,S_{01}S_{12}S_{20}$, which is purely imaginary. A graph is *bipartite* when its
vertices split into two groups with every edge going from one group to the other;
bipartite graphs, such as the qubit's single edge, have no loops of odd length, which is
why the qubit escapes.

So **a real Hamiltonian does not mean a real dynamics**. What matters for removing the
bit is not whether $H$ is real but whether it is gauge-equivalent to a purely imaginary
matrix. The hidden-bit construction still realizes the triangle, on $3\times\mathrm{Bool}$,
which has dimension 6. Whether dimension 4 or 5 would be enough is open. Each ingredient
of this section is known; as far as we know, putting them together as a proof that
indivisible processes sometimes need extra real structure is ours.


## What $\Gamma(t)$ says about $H$

The gauge freedom raises a converse question. The physical content of a Hamiltonian process
is the family $\Gamma(t)_{ij} = |U(t)_{ij}|^2$. How much of $H$ does that family fix? Three
operations never change it:

* a **gauge** $H \mapsto DHD^\dagger$, with $D$ a diagonal matrix of phases;
* an **energy shift** $H \mapsto H + c\,\mathbb 1$, which multiplies $U(t)$ by the global
  phase $e^{-ict}$;
* **reversing time and energy**, $H \mapsto -\bar H$: since $e^{it\bar H}$ is the entrywise
  complex conjugate of $e^{-itH}$, the moduli do not change. (Plain conjugation
  $H\mapsto \bar H$ is not a symmetry: it runs $\Gamma$ backwards, $\Gamma(t)\mapsto\Gamma(-t)$.)

Are these all? To see what $\Gamma(t)$ remembers, diagonalize $H = V\Lambda V^\dagger$,
with eigenvalues $\lambda_a$ and orthonormal eigenvectors the columns of $V$, so that
$U(t) = V\,\mathrm{diag}(e^{-it\lambda_a})\,V^\dagger$, and expand:

$$
|U(t)_{ij}|^2 = \sum_{a,b} w^{ab}_i\,\overline{w^{ab}_j}\; e^{-it(\lambda_a - \lambda_b)},
\qquad w^{ab}_i = V_{ia}\overline{V_{ib}} .
$$

The differences $\lambda_a - \lambda_b$ are the **Bohr frequencies** of $H$. The functions
$e^{-i\omega t}$ for distinct $\omega$ are linearly independent: a finite combination that
vanishes at every $t$ has all coefficients zero (Dedekind's lemma on characters; chapter 13
uses it again). So $\Gamma(t)$ fixes the total coefficient of each frequency. If the Bohr
frequencies are **nondegenerate** (different pairs $a\neq b$ give different differences), the frequency $\lambda_a - \lambda_b$ comes from the
single pair $(a, b)$, and $\Gamma$ fixes the matrix $w^{ab}(w^{ab})^\dagger$, that is, the
vector $w^{ab}$ up to one phase. Suppose now that no entry of $V$ vanishes and that there
are at least three configurations. Comparing $|w^{ab}_i|^2 = |V_{ia}|^2|V_{ib}|^2$ for three
different eigenvectors gives the moduli $|V_{ia}|$. Comparing the phases of $w^{ab}_i$ for
different $i$ then gives $V$ up to a phase on each row and a phase on each column. A phase
on each column is a phase on each eigenvector, which does not change $H$. A phase on each
row is exactly a gauge. So:

**Theorem (what $\Gamma$ fixes).** Let $H$ have nondegenerate Bohr frequencies and
eigenvectors with no zero entry, on at least three configurations. If $H'$ has the energy
levels of $H$ shifted by $c$, then $H'$ has the same $\Gamma(t)$ as $H$ at every time if and
only if $H' = DHD^\dagger + c\,\mathbb 1$. If $H'$ has the levels of $H$ reflected
($\lambda' = c - \lambda$), then the condition is $H' = c\,\mathbb 1 - D\bar H D^\dagger$.

The hypothesis on the levels is there to tell which pair of eigenvectors each frequency
belongs to. Can we drop it? The frequencies themselves can be read off $\Gamma(t)$. Look at a
diagonal entry: the coefficient of $\lambda_a - \lambda_b$ in $\Gamma_{ii}(t)$ is
$|w^{ab}_i|^2 = |V_{ia}|^2|V_{ib}|^2$, which is not zero when $V$ has no zero entry. So every
Bohr frequency of $H$ is a Bohr frequency of any $H'$ with the same $\Gamma$. Counting
finishes the job. $H$ has $n(n-1)$ distinct nonzero frequencies, one for each ordered pair
$a \neq b$, and $H'$ has at most $n(n-1)$ ordered pairs. So the nonzero frequencies of $H'$ are
exactly those of $H$, and the levels of $H'$ are distinct.

What remains is a question about numbers: do the differences of a set of levels fix the set,
up to a shift and a reflection? This is the *turnpike problem* of recovering points on a line
from their distances, and the answer is "not always". The rulers $\{0, 1, 4, 10, 12, 17\}$ and
$\{0, 1, 8, 11, 13, 17\}$ have the same fifteen differences, all distinct. A set whose
differences are all distinct is a **Golomb ruler**. S. Piccard claimed in 1939 that two Golomb
rulers with the same differences are always congruent. G. S. Bloom found the pair above as a
counterexample (J. Combin. Theory A 22, 378 (1977)), and A. Bekir and S. W. Golomb showed
that it is the only one
([IEEE Trans. Inf. Theory 53, 2864 (2007)](https://doi.org/10.1109/TIT.2007.899468)).

We prove an elementary special case, which is enough for a generic $H$. Call three ordered
pairs a **triangle** if they go around $a \to b \to c \to a$; their differences always add up
to zero, $(\lambda_a - \lambda_b) + (\lambda_b - \lambda_c) + (\lambda_c - \lambda_a) = 0$.
Suppose that the differences are distinct and that three of them add up to zero *only* around
a triangle. Fix a level $a_0$ of $H'$. Each difference $\lambda'_b - \lambda'_{a_0}$ is a
difference $\lambda_x - \lambda_y$ of $H$, and the three differences
$\lambda'_b - \lambda'_{a_0}$, $\lambda'_{a_0} - \lambda'_c$, $\lambda'_c - \lambda'_b$ add up
to zero. So their pairs in $H$ form a triangle. This forces the pairs for $b$ and for $c$ to
share their first level or their second. With three or more levels, they then all share the
first (the levels of $H'$ are those of $H$ reflected) or all share the second (shifted).
Bloom's rulers fail the triangle condition: $1 + 1 - 2 = 0$, with $1 = 1 - 0$ and
$2 = 12 - 10$, uses a pair twice and goes around no triangle. The
condition holds whenever the levels form a $B_3$ set (all sums of three levels distinct up to
order), so it fails only on finitely many hyperplanes.

**Theorem ($\Gamma$ fixes $H$, levels included).** Let $H$ have eigenvectors with no zero
entry, on at least three configurations, and levels whose differences are distinct and add up
to zero in threes only around triangles. Then a Hermitian $H'$ has the same $\Gamma(t)$ as $H$
at every time if and only if $H' = DHD^\dagger + c\,\mathbb 1$ or
$H' = c\,\mathbb 1 - D\bar H D^\dagger$.

For example, the levels $0, 1, 4$ (the Golomb ruler with three marks) with the eigenvectors of
the reflection $\mathbb 1 - \tfrac23 J$, where $J$ is the all-ones matrix, satisfy every
hypothesis. Whether $\Gamma(t)$ also tells Bloom's two rulers apart, through the eigenvector
coefficients $w^{ab}$, is open. So is the full Piccard–Bekir–Golomb theorem in Lean.

This also answers part of the question of when the hidden bit can be removed. For $S$ real
antisymmetric, $iS$ is Hermitian and $\Gamma_{iS}(t) = |e^{tS}|^2$. So if a generic $H$
gives $\Gamma(t) = |e^{tS}|^2$ at every time, and its levels are those of $iS$ up to a shift
(or a reflection, which is the same, since the spectrum of $iS$ is symmetric), then
$H = D^\dagger (iS)D + c\,\mathbb 1$: $H$ is gauge-imaginary up to a constant.

That gauge phases drop out of transition probabilities is standard in the theory of chiral
quantum walks ([Zimborás et al., 2013](https://arxiv.org/abs/1208.4049)), and recovering a
Hamiltonian from measured dynamics is a classic inverse problem
([Le Bris et al., 2007](https://doi.org/10.1051/cocv:2007013); [Burgarth and Yuasa, 2012](https://arxiv.org/abs/1104.0583)). As
far as we know, the statement for the transition probabilities of an indivisible process,
its conditions and its proof are ours. The step from frequencies to levels is an elementary
case of Piccard's theorem, cited above; its proof here is ours.

The next chapter asks the complementary question: not how much *real* structure a process
needs, but how much it must *remember* beyond $\Gamma$.

## In Lean

Realification is a ring homomorphism (`→+*`), which packages "respects sums and products":

```lean
def realify : Matrix n n ℂ →+* Matrix (n × Bool) (n × Bool) ℝ

theorem realify_mem_orthogonalGroup (hU : U ∈ unitaryGroup n ℂ) :
    realify U ∈ orthogonalGroup (n × Bool) ℝ
```

The key step for the exponential is Mathlib's `NormedSpace.map_exp`: any continuous ring
homomorphism commutes with the exponential. Matrices have no canonical norm in Mathlib, so
we pick the operator norm locally (`open scoped Norms.Operator`) for that single step. With
it, the hidden-bit theorem and the converse about $J$ (`complexStructure` in the code) read:

```lean
theorem ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator (hH : H.IsHermitian)
    (t : ℝ) (i j : n) (b : Bool) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j =
      ∑ a, exp (t • realGenerator H) (i, a) (j, b) ^ 2

theorem commute_complexStructure_iff (M : Matrix (n × Bool) (n × Bool) ℝ) :
    Commute M complexStructure ↔ ∃ U : Matrix n n ℂ, realify U = M
```

The gauge criterion takes the phases `d` and the real matrix `S` as hypotheses, and the
qubit is its first instance (`rotGen` is the matrix $S$ above):

```lean
theorem ofHamiltonian_Γ_eq_sq_exp_of_gauge (hH : H.IsHermitian)
    (hd : ∀ i, ‖d i‖ = 1) (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j)
    (t : ℝ) (i j : n) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j = exp (t • S) i j ^ 2

theorem Qubit.process_Γ_eq_sq_exp (t : ℝ) (i j : Fin 2) :
    process.Γ t i j = NormedSpace.exp (t • rotGen) i j ^ 2
```

For the triangle: the uniform mixing, the fact that the uniform matrix is not
orthostochastic, and the conclusion. Note that the last statement quantifies over *every*
family `O t`, not only groups:

```lean
theorem Triangle.process_Γ_two_pi_div_nine :
    process.Γ (2 * Real.pi / 9) = Matrix.of fun _ _ => (1 / 3 : ℝ)

theorem not_isOrthostochastic_uniform_three :
    ¬ IsOrthostochastic (Matrix.of fun (_ _ : Fin 3) => (1 / 3 : ℝ))

theorem Triangle.not_exists_orthogonal_realization :
    ¬ ∃ O : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ t, O t ∈ orthogonalGroup (Fin 3) ℝ) ∧
      ∀ t i j, process.Γ t i j = O t i j ^ 2
```

What $\Gamma(t)$ fixes, for any decomposition $H = V\,\mathrm{diag}(\lambda)\,V^\dagger$ with
$V$ unitary (Mathlib's is `eq_eigenvectorUnitary_mul_diagonal_mul_star`); the mirrored case
is `forall_normSq_hamiltonianEvolution_eq_iff_of_reflect`:

```lean
theorem forall_normSq_hamiltonianEvolution_eq_iff
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hV' : V' ∈ unitaryGroup n ℂ) (hH' : H' = V' * diagonal (fun a => (l' a : ℂ)) * star V')
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (hsupp : ∀ i a, V i a ≠ 0) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀)
    (hs : ∀ a, l' (s a) = l a + c) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1
```

Without the levels, for $H'$ any Hermitian matrix (`htri` is the triangle condition):

```lean
theorem forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hH' : H'.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (htri : ∀ a b c d e f, a ≠ b → c ≠ d → e ≠ f →
      l a - l b + (l c - l d) + (l e - l f) = 0 →
        (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a))
    (hsupp : ∀ i a, V i a ≠ 0) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∃ c : ℝ,
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1 ∨
        H' = (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d)
```

For the levels $0, 1, 4$ the two conditions are checked by `decide` on the integers, over the
$3^4$ and $3^6$ choices of indices (`RulerQutrit.levels_gap`, `RulerQutrit.levels_triangle`).

## Exercises

1. (Paper) Check that $\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V)$ for
   $1\times 1$ matrices, that is, for complex numbers.
2. (Paper) Compute $\mathcal{A} = \mathrm{realify}(-i\sigma_x)$ and check that it is
   antisymmetric and commutes with $J$.
3. (Paper) Show that a real diagonal $H$ gives $\Gamma(t) = \mathbb 1$. Which real
   orthogonal group realizes it?
4. (Paper) Check that $\Gamma(t)$ of the triangle is doubly stochastic, and that it returns
   to the identity at $t = 2\pi/3$.
5. (To think about) Does a square of four configurations ($H_{ij} = 1$ for neighbours on
   the cycle $0\to1\to2\to3\to0$) need the hidden bit? Hint: is the square bipartite?
6. (Paper) Show that the loop product $H_{01}H_{12}H_{20}$ is gauge invariant, and that for
   a $2\times 2$ Hermitian $H$ the phase of $H_{01}$ can always be gauged to $i$.
7. (Paper) For a $2\times 2$ Hermitian $H$, compute $\Gamma_{00}(t)$ (Rabi's formula) and
   check that it fixes $|H_{01}|$ and $|H_{00} - H_{11}|$. Which three symmetries account
   for everything else?
8. (Paper) Check that $\{0,1,4,10,12,17\}$ and $\{0,1,8,11,13,17\}$ have the same
   differences, and that neither is a shift or a reflection of the other.
9. (Paper) Besides $1 + 1 - 2$, find another triple of differences of
   $\{0,1,4,10,12,17\}$ that adds up to zero without going around a triangle. Why does that
   never happen for $\{0, 1, 4\}$?
