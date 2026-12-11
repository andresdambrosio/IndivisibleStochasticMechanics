# 12. Complex numbers and a hidden bit

> Code: `IndivisibleStochasticMechanics/Quantum/RealDilation.lean`,
> `IndivisibleStochasticMechanics/Examples/Qubit.lean`,
> `IndivisibleStochasticMechanics/Examples/Triangle.lean`,
> `IndivisibleStochasticMechanics/Examples/FieldReversal.lean`,
> `IndivisibleStochasticMechanics/Quantum/Memory.lean`,
> `IndivisibleStochasticMechanics/Quantum/BohrMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/QubitMemory.lean` and
> `IndivisibleStochasticMechanics/Examples/TriangleMemory.lean`

## The physical idea

In every chapter so far the Born representation $\Theta(t)$ has been a **complex** matrix.
In indivisible stochastic mechanics, though, the physical content is the transition
probabilities $\Gamma_{ij}(t)$, which are real numbers. So do we really need complex
numbers?

For a single time we do not. The dilation of chapter 8 has real columns $\sqrt{\Gamma_{ij}}$,
so every stochastic matrix is the marginal of a *real* orthogonal matrix. The question is
about whole families. A Hamiltonian process $\Gamma(t) = |e^{-itH}|^2$ comes from a
one-parameter group, and we want the real description to keep that structure.

The classic answer is that you can trade $\mathbb{C}$ for **one extra bit**. Stueckelberg
showed that quantum theory can be written on a *real* Hilbert space of twice the
dimension, provided it carries an operator $J$ with $J^2 = -1$
(E. C. G. Stueckelberg, Helv. Phys. Acta 33, 727 (1960); see also
[Myrheim, 1999](https://arxiv.org/abs/quant-ph/9905037)). Barandes uses the same
construction for indivisible processes
([Barandes, 2025, §4.2](https://arxiv.org/abs/2507.21192)), and argues that this $J$ *is*
$\mathbb{C}$ in disguise ([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)). In this
chapter we formalize that construction for Hamiltonian processes. We then prove that for
some Hamiltonians, the qubit of chapter 6 among them, no hidden bit is needed at all,
and that for others, even real ones such as a triangle of three configurations, it is.

## Realification

Write a complex matrix as $U = A + iB$ with $A$, $B$ real. Its **realification** is the
real matrix
$$\mathrm{realify}(U) = \begin{pmatrix} A & -B \\ B & A \end{pmatrix}$$
on the configurations $n \times \{\text{re}, \text{im}\}$. In Lean the extra label is a
`Bool`: `false` for the real part and `true` for the imaginary part. The extra bit records
whether an amplitude is stored as a real or as an imaginary part.

Realification turns $U v$ into ordinary real matrix multiplication on
$(\operatorname{Re} v, \operatorname{Im} v)$. So it respects sums and products, and it
sends $U^\dagger$ to the transpose:
$$\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V), \qquad
\mathrm{realify}(U^\dagger) = \mathrm{realify}(U)^{\mathsf T}.$$
Two consequences follow:

- a unitary matrix becomes a real **orthogonal** matrix;
- since realification is continuous, it commutes with the exponential:
  $\mathrm{realify}(e^{X}) = e^{\mathrm{realify}(X)}$.

Moreover, $|U_{ij}|^2 = A_{ij}^2 + B_{ij}^2$ is exactly the sum, over the hidden bit, of
the squared entries of $\mathrm{realify}(U)$ in column $(j, b)$, **whatever $b$ is**.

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
$$J = \mathrm{realify}(i\cdot 1), \qquad J^2 = -1, \qquad J^{\mathsf T} = -J,$$
which on each block is the rotation by a quarter turn
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. We prove the converse too: **a real
matrix on $n\times\mathrm{Bool}$ commutes with $J$ if and only if it is the realification
of a complex matrix.** The real description with a hidden bit is therefore the complex
description written out in components. That is Barandes' point
([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)): an operator $J$ with
$J^2 = -1$ that commutes with all the dynamics is $\mathbb{C}$, under another name.

## When no hidden bit is needed

Sometimes the bit is not needed. Suppose that $H$ is **gauge-equivalent to a purely
imaginary matrix**: there are phases $d_i$ ($|d_i| = 1$) and a real matrix $S$ with
$$H_{ij} = \bar d_i\,(i S_{ij})\,d_j .$$
Then $-itH = D^\dagger (tS) D$ with $D = \operatorname{diag}(d)$, so
$e^{-itH} = D^\dagger e^{tS} D$, and the phases drop out of the squared moduli:

**Theorem (no hidden bit).** Under that hypothesis, $\Gamma_{ij}(t) = (e^{tS})_{ij}^2$,
and $e^{tS}$ is a real orthogonal one-parameter group on the configurations themselves.
Hermiticity forces $S^{\mathsf T} = -S$.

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
orthostochastic ([Bengtsson et al., 2005](https://arxiv.org/abs/math/0402325)), and it
amounts to the fact that there is no real Hadamard matrix of order 3.

**Theorem (the triangle needs the bit).** No family of real orthogonal matrices on the
three configurations, whether a one-parameter group or not, has $\Gamma(t)$ as its matrix
of squared entries. In particular $H$, although real, is not gauge-equivalent to a purely
imaginary matrix.

The second statement is proved from the stochastic side: a gauge-imaginary $H$ would make
every $\Gamma(t)$ orthostochastic. You can also see it directly. The product
$H_{01}H_{12}H_{20} = 1$ around the triangle does not change under gauge transformations,
while for $iS$ it equals $-i\,S_{01}S_{12}S_{20}$, which is purely imaginary. Bipartite
graphs such as the qubit's single edge have no odd loops, which is why the qubit escapes.

So **a real Hamiltonian does not mean a real dynamics**. What matters for removing the
bit is not whether $H$ is real but whether it is gauge-equivalent to a purely imaginary
matrix. The hidden-bit construction still realizes the triangle, on $3\times\mathrm{Bool}$,
which has dimension 6. Whether dimension 4 or 5 would be enough is open. Each ingredient
of this section is known; as far as we know, putting them together as a proof that
indivisible processes sometimes need extra real structure is ours.

## What $\Gamma$ forgets: no autonomous law

Before asking how much real structure we need, it is worth proving that we need *some*
structure beyond $\Gamma$. Barandes' indivisibility says that $\Gamma(t_1)$ cannot be used
to restart the process at $t_1$ ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)). The
qubit gives a sharper version: even $\Gamma$ on the whole interval $[0, t_1]$, together
with the *complete* dynamics after $t_1$, does not fix $\Gamma$ afterwards.

Run the qubit of chapter 6 twice. In the first run the field is $\sigma_x$ all along, so
$U(t) = e^{-it\sigma_x}$. In the second the field is $-\sigma_x$ until $\pi/4$ and
$\sigma_x$ afterwards:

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
$W$ turns it into interference. So $\Gamma(t_1)$ is missing the relative phases
*within* each column of $\Theta(t_1)$.

Stated without any particular process: there is no function $F$ with
$|BA|^2 = F(B, |A|^2)$ for all $2\times 2$ unitaries $A$, $B$. Take $A = U(\pi/4)$,
$A' = U(-\pi/4)$ and $B = U(\pi/4)$: then $|A|^2 = |A'|^2$, but $|BA|^2$ is the swap and
$|BA'|^2$ is the identity. The example is elementary; as far as we know, this statement
and its use as an argument for memory beyond $\Gamma$ are ours. How *little* memory would
suffice is open (see the roadmap, Stage V).

### What it must remember

So how much memory is enough? If the future dynamics may be *any* unitary $B$, the answer
is exact. For unitaries $A$ and $A'$,

$$
|BA|^2 = |BA'|^2 \ \text{ for every unitary } B
\iff A' = A\,D \ \text{ with } D \text{ diagonal}, \ |D_{jj}| = 1.
$$

The proof uses a single test: $B = A^\dagger$. Then $|A^\dagger A|^2 = |\mathbb{1}|^2$, so
$M = A^\dagger A'$ has $|M|^2 = \mathbb{1}$ entrywise. A matrix like that is diagonal with
entries of modulus one, and $A' = A M$.

In terms of states: the $j$-th column of $\Theta(t_1)$ is the state at $t_1$ of a system
that started in configuration $j$, and its projector is Barandes' density matrix
$\rho_j = \Theta\, e_j e_j^\dagger\, \Theta^\dagger$ for that sharp initial configuration.
The theorem says that the memory needed, and enough, is exactly the family
$\rho_1(t_1), \dots, \rho_n(t_1)$. Counting real numbers, each $\rho_j$ is a pure state
($2(n-1)$ numbers) and $\Gamma(t_1)$ already gives its diagonal ($n-1$ numbers). So the
memory beyond $\Gamma$ is exactly **$n-1$ relative phases per initial configuration**: one
phase per entry of $\Theta$, minus one per column, which is never seen.

The mathematics is standard: a pure state is fixed up to a phase by its Born probabilities
in all bases, which is what quantum state tomography relies on. Reading it as the minimal
memory of an indivisible process is ours. It answers the question only when the future is
arbitrary. For one *fixed* Hamiltonian less may be enough, and how much less is open.

### With a fixed future, less is needed

Fix the future instead: the field $\sigma_x$, $U(t) = e^{-it\sigma_x}$. Write a column of
$\Theta(t_1)$ as $(a_0, a_1)$. Expanding,

$$
|(U(t)a)_0|^2 = \cos^2 t\,|a_0|^2 + \sin^2 t\,|a_1|^2 + 2\cos t\sin t\,\mathrm{Im}(\bar a_0 a_1),
$$

and the same with the opposite sign of the last term for $|(U(t)a)_1|^2$. So the whole
future depends on the column only through $|a_0|^2$, $|a_1|^2$ (which $\Gamma(t_1)$ gives)
and $\mathrm{Im}(\bar a_0 a_1) = \tfrac12\langle\sigma_y\rangle_{\rho_j}$. In the Bloch
picture: $\Gamma$ sees $\langle\sigma_z\rangle$, the field turns $\sigma_y$ into $\sigma_z$ and
back, and $\langle\sigma_x\rangle$ commutes with the field, so it is conserved and never
shows up in any $\Gamma(t)$. The memory is $\langle\sigma_y\rangle$ of each $\rho_j$; the sign
of $\langle\sigma_x\rangle$ is not needed. For example, the real rotation by $\pi/4$ and the
same matrix with its second row negated give the same $\Gamma(t)$ for every $t$ under
$\sigma_x$, yet they are not related by column phases, so some other evolution tells them
apart. The computation is elementary; reading it as the memory for a fixed dynamics is
ours.

### The general rule: what the future can see

The same holds for any fixed future. Let $S$ be the set of evolutions that may act after
$t_1$ (for a Hamiltonian, $S = \{U(t)\}$). Each later transition probability is an
expectation in the conditioned state,

$$
|(U\Theta)_{ij}|^2 = \mathrm{tr}\big(U^\dagger P_i U\,\rho_j\big),
\qquad P_i = e_i e_i^\dagger,
$$

that is, the expectation of the configuration projector $P_i$ evolved in the Heisenberg
picture. By linearity, two representations have the same future under $S$ if and only if
each pair $\rho_j$, $\rho'_j$ agrees on every observable in the span $\mathcal O_S$ of the
$U^\dagger P_i U$. That is the whole memory: the "shadow" of each $\rho_j$ on $\mathcal O_S$.
Whatever lies outside it, the future never sees.

One source of invisible directions is easy to spot: an observable $X$ that commutes with
every $U \in S$ and has zero diagonal. Then

$$
\mathrm{tr}\big(U^\dagger P_i U\,X\big) = \mathrm{tr}\big(P_i\,UXU^\dagger\big) =
\mathrm{tr}(P_i X) = X_{ii} = 0,
$$

so $X$ is orthogonal to all of $\mathcal O_S$. For the qubit, $X = \sigma_x$: it commutes with
the field and has zero diagonal, which is the general reason why $\langle\sigma_x\rangle$ was
not needed above. The characterization is linearity of the Born rule in the Heisenberg
picture; stating it as the minimal memory of an indivisible process, and the criterion for
invisible directions, are ours.

### The memory of the triangle

How large is $\mathcal O_S$ for the triangle? Write $J$ for the all-ones matrix, so
$H = J - 1$. Since $J^2 = 3J$, the evolution is

$$
U(t) = e^{it}\,1 + \beta(t)\,J, \qquad \beta(t) = \tfrac13\big(e^{-2it} - e^{it}\big).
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
$pC + qC^{\mathsf T}$ of the cyclic shift $C$ ($C_{ij} = 1$ when $j = i + 1 \bmod 3$) and
its inverse.

**Theorem (the memory of the triangle).** Two Born representations have the same future
under the triangle's dynamics if and only if, for each initial configuration $j$, their
conditioned states differ by $pC + qC^{\mathsf T}$.

In Hermitian terms the future never sees two observables: the energy
$H = C + C^{\mathsf T}$ and the **circulation** $i(C - C^{\mathsf T})$, which tells the two
ways around the triangle apart. Both commute with $H$ and have zero diagonal, as the
criterion above predicts; the computation shows there is nothing else. Counting: each
$\rho_j$ has $6$ real off-diagonal numbers (three complex coherences); the future needs $4$
of them and never sees $2$. For the qubit the count was $1$ and $1$, and the invisible
direction was again the energy, $\sigma_x$. The computation is elementary; the reading as
the minimal memory of an indivisible process is ours.

### Any Hamiltonian: Bohr frequencies

Is "conserved with zero diagonal" always the whole invisible part? No, and the reason is
clearest in the energy basis. Write $H = V\Lambda V^\dagger$ with eigenvalues $\lambda_a$.
Then

$$
U(t)\,X\,U(t)^\dagger = \sum_\omega e^{-i\omega t}\,X_\omega ,
$$

where the **Bohr component** $X_\omega$ keeps the matrix elements of $X$ between
eigenvectors whose energies differ by $\omega = \lambda_a - \lambda_b$ (in the eigenbasis,
$(V^\dagger X_\omega V)_{ab} = (V^\dagger X V)_{ab}$ when $\lambda_a - \lambda_b = \omega$, and
$0$ otherwise). The functions $e^{-i\omega t}$ for distinct $\omega$ are linearly
independent (Dedekind's lemma on characters), so:

**Theorem (what the future of $H$ sees).** $X$ is invisible to the whole future of $H$ if
and only if every Bohr component $X_\omega$ has zero diagonal.

The $\omega = 0$ component is the conserved part of $X$, which gives back the criterion
above. But the other frequencies can contribute. If $H$ is diagonal in the configurations,
$U(t)$ is diagonal, $\Gamma(t) = 1$ forever, and *every* coherence is invisible, conserved or
not: for $H = \mathrm{diag}(0, 1)$, $\sigma_x$ is invisible but does not commute with $H$.
The decomposition is how the Heisenberg picture is computed in the energy basis; using it to
characterize the memory of an indivisible process is ours. When the two notions coincide
(the triangle is one case) is open; nondegenerate Bohr frequencies whose eigenvectors overlap
on some configuration look like the natural condition.

## In Lean

```lean
def realify : Matrix n n ℂ →+* Matrix (n × Bool) (n × Bool) ℝ

theorem realify_mem_orthogonalGroup (hU : U ∈ unitaryGroup n ℂ) :
    realify U ∈ orthogonalGroup (n × Bool) ℝ

theorem commute_complexStructure_iff (M : Matrix (n × Bool) (n × Bool) ℝ) :
    Commute M complexStructure ↔ ∃ U : Matrix n n ℂ, realify U = M

theorem ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator (hH : H.IsHermitian)
    (t : ℝ) (i j : n) (b : Bool) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j =
      ∑ a, exp (t • realGenerator H) (i, a) (j, b) ^ 2

theorem ofHamiltonian_Γ_eq_sq_exp_of_gauge (hH : H.IsHermitian)
    (hd : ∀ i, ‖d i‖ = 1) (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j)
    (t : ℝ) (i j : n) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j = exp (t • S) i j ^ 2

theorem Qubit.process_Γ_eq_sq_exp (t : ℝ) (i j : Fin 2) :
    process.Γ t i j = NormedSpace.exp (t • rotGen) i j ^ 2
theorem Triangle.process_Γ_two_pi_div_nine :
    process.Γ (2 * Real.pi / 9) = Matrix.of fun _ _ => (1 / 3 : ℝ)

theorem not_isOrthostochastic_uniform_three :
    ¬ IsOrthostochastic (Matrix.of fun (_ _ : Fin 3) => (1 / 3 : ℝ))

theorem Triangle.not_exists_orthogonal_realization :
    ¬ ∃ O : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ t, O t ∈ orthogonalGroup (Fin 3) ℝ) ∧
      ∀ t i j, process.Γ t i j = O t i j ^ 2
theorem Qubit.reversedProcess_spec :
    (∀ t ≤ Real.pi / 4, reversedProcess.Γ t = process.Γ t) ∧
    (∀ t ≥ Real.pi / 4, U t = U (t - Real.pi / 4) * U (Real.pi / 4) ∧
      reversedU t = U (t - Real.pi / 4) * reversedU (Real.pi / 4)) ∧
    reversedProcess.Γ (Real.pi / 2) ≠ process.Γ (Real.pi / 2)

theorem Qubit.not_exists_law :
    ¬ ∃ F : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ A ∈ unitaryGroup (Fin 2) ℂ, ∀ B ∈ unitaryGroup (Fin 2) ℂ,
        (of fun i j => ‖(B * A) i j‖ ^ 2) = F B (of fun i j => ‖A i j‖ ^ 2)
theorem not_exists_law [Nontrivial n] :
    ¬ ∃ F : Matrix n n ℂ → Matrix n n ℝ → Matrix n n ℝ,
      ∀ A ∈ unitaryGroup n ℂ, ∀ B ∈ unitaryGroup n ℂ,
        (of fun i j => ‖(B * A) i j‖ ^ 2) = F B (of fun i j => ‖A i j‖ ^ 2)

theorem forall_normSq_mul_eq_iff (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d

theorem forall_normSq_mul_eq_iff_bornDensity (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∀ j, bornDensity A (Pi.single j 1) = bornDensity A' (Pi.single j 1)
theorem Qubit.forall_normSq_U_mul_eq_iff (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ t i j, ‖(U t * A) i j‖ ^ 2 = ‖(U t * A') i j‖ ^ 2) ↔
      (∀ i j, ‖A i j‖ ^ 2 = ‖A' i j‖ ^ 2) ∧
        ∀ j, (star (A 0 j) * A 1 j).im = (star (A' 0 j) * A' 1 j).im

theorem forall_normSq_mul_eq_iff_futureObservables (S : Set (Matrix n n ℂ))
    (A A' : Matrix n n ℂ) :
    (∀ U ∈ S, ∀ i j, ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2) ↔
      ∀ j, ∀ X ∈ futureObservables S,
        (X * bornDensity A (Pi.single j 1)).trace =
          (X * bornDensity A' (Pi.single j 1)).trace

theorem trace_mul_eq_zero_of_commute (hS : S ⊆ unitaryGroup n ℂ)
    (hX : ∀ U ∈ S, Commute U X) (hd : ∀ i, X i i = 0) :
    ∀ Y ∈ futureObservables S, (Y * X).trace = 0

theorem Triangle.trace_mul_eq_zero_iff (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∃ p q : ℂ, X = p • shift + q • shiftᵀ

theorem Triangle.forall_normSq_mul_eq_iff (A A' : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ j, ∃ p q : ℂ, bornDensity A' (Pi.single j 1) - bornDensity A (Pi.single j 1) =
        p • shift + q • shiftᵀ

theorem forall_trace_mul_eq_zero_iff_bohrComponent (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∀ ω i, bohrComponent hH ω X i i = 0
```

The key step is Mathlib's `NormedSpace.map_exp`: any continuous ring homomorphism commutes
with the exponential. Matrices have no canonical norm in Mathlib, so we pick the operator
norm locally (`open scoped Norms.Operator`) for that single step.

## Exercises

1. (Paper) Check that $\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V)$ for
   $1\times 1$ matrices, that is, for complex numbers.
2. (Paper) Compute $\mathcal{A} = \mathrm{realify}(-i\sigma_x)$ and check that it is
   antisymmetric and commutes with $J$.
3. (Paper) Show that a real diagonal $H$ gives $\Gamma(t) = 1$. Which real orthogonal
   group realizes it?
4. (Paper) Check that $\Gamma(t)$ of the triangle is doubly stochastic, and that it returns
   to the identity at $t = 2\pi/3$.
5. (To think about) Does a square of four configurations ($H_{ij} = 1$ for neighbours on
   the cycle $0\to1\to2\to3\to0$) need the hidden bit? Hint: is the square bipartite?
6. (Paper) Check that $e^{+it\sigma_x} = \sigma_z\, e^{-it\sigma_x}\,\sigma_z$, and that
   $|DMD'|^2 = |M|^2$ entrywise for any diagonal unitaries $D$, $D'$. Then check that
   $|W D M|^2$ and $|W M|^2$ can differ, but $|W M D'|^2 = |W M|^2$ always.
7. (Paper) Show that a unitary $M$ with $|M_{ij}|^2 = \delta_{ij}$ is diagonal. Then count:
   how many real numbers does $\Gamma(t_1)$ leave undetermined for $n = 3$?
8. (Paper) For the qubit under $\sigma_x$, compute $U(t)^\dagger \sigma_z U(t)$ and check that
   $\mathcal O_S$ is spanned by $1$, $\sigma_z$ and $\sigma_y$. Which observable is missing?
9. (Paper) Check that $C$ commutes with $J$, that $C^2 = C^{\mathsf T}$, and that
   $i(C - C^{\mathsf T})$ is Hermitian. In the state $\psi = (1, \omega, \omega^2)/\sqrt3$ with
   $\omega = e^{2\pi i/3}$, compute $\Gamma$ at every time and the circulation: what does
   the future of $\psi$ and of $\bar\psi$ have in common?
