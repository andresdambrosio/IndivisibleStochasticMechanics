# 13. Continuous configuration spaces and identical particles

> Code: `IndivisibleStochasticMechanics/Stochastic/Kernel.lean` and
> `IndivisibleStochasticMechanics/Quantum/IdenticalParticles.lean`, with
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/StronglyContSemigroup.lean`

Up to now every configuration space has been finite. Real particles live in $\mathbb R^3$, and
real particles of the same kind cannot be told apart. This chapter takes the first step in
each direction: what a generalized stochastic process is when configurations form a
continuum, and what changes when two particles are identical.

## Processes on a continuum

When there are infinitely many configurations, a transition matrix $\Gamma_{ij}$ no longer
makes sense: the probability of landing on one exact point is usually zero. The right object
is a **Markov kernel**. For each starting configuration $x$, $\Gamma(t)(x)$ is a probability
measure, and $\Gamma(t)(x)(A)$ is the probability of being in the region $A$ at time $t$ given
$x$ at time $0$. Matrix multiplication becomes composition of kernels:

$$(\Delta \circ \Gamma)(x)(A) = \int \Delta(y)(A)\; \Gamma(x)(dy).$$

Mathlib has all of this (`ProbabilityTheory.Kernel`, with composition `∘ₖ`). Barandes'
definitions ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) then carry over word for
word:

- a **kernel process** (`ISM.KernelProcess`) is a family of Markov kernels $\Gamma(t)$ for
  $t \ge 0$ with $\Gamma(0) = \mathrm{id}$;
- $t'$ is a **division event** if $\Gamma(t) = \Delta(t) \circ \Gamma(t')$ for some Markov
  kernels $\Delta(t)$, for all $t \ge t'$.

Is this the right generalization? A test: on a finite space it should say nothing new. Every
finite process $P$ gives a kernel process `P.toKernel`, whose kernel puts mass $\Gamma_{ij}$
on the point $i$ when starting from $j$.

**Theorem** (`ISM.GenStochasticProcess.isDivisionEvent_toKernel_iff`). *On a finite space, $t'$
is a division event of the kernel process exactly when it is one of the matrix process.*

The proof is a dictionary. On a finite space, composing kernels is multiplying their
matrices, $(\eta \circ \kappa)(j)(\{i\}) = \sum_k \eta(k)(\{i\})\,\kappa(j)(\{k\})$, and Markov
kernels correspond to stochastic matrices. So everything proved for finite processes, the
indivisibility of the qubit for instance, holds unchanged for their kernel versions.

The simplest continuous example is uniform motion on the line: $x \mapsto x + vt$, a
deterministic kernel. It is divisible, with $\Delta(t)$ the translation by $v(t - t')$
(`ISM.KernelProcess.translation_isDivisible`).

What is still missing on a continuum is the quantum side: writing $\Gamma(t)$ as $|\Theta(t)|^2$
with $\Theta(t)$ an integral kernel, the continuous Born representation. That needs unitary
operators on $L^2(\mathbb R^3)$ and their generators, which Mathlib does not have yet (Stage II.2
of the roadmap).

## Time evolution in infinite dimensions

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/StronglyContSemigroup.lean`

For $\Theta(t)$ on a continuum we need $e^{-itH}$ with $H$ an **unbounded** operator, such as
$-\tfrac{1}{2m}\nabla^2 + V$. The power series of the exponential no longer converges, and
the standard replacement is a **strongly continuous (C₀) semigroup**: bounded operators
$T(t)$, $t \ge 0$, with $T(0) = 1$, $T(s+t) = T(s)T(t)$, and $T(t)x \to x$ as $t \to 0$ for each
vector $x$ ([Engel and Nagel, 2000]). Mathlib does not have them yet, so we started them in
`ForMathlib/`, written to be upstreamed:

- the **exponential bound** $\|T(t)\| \le M e^{\omega t}$, from the uniform boundedness
  principle (`exists_norm_le_exp`);
- $t \mapsto T(t)x$ is continuous at every $t$, not only at $0$ (`continuous_apply`);
- the **generator** $Ax = \lim_{h\to 0^+} (T(h)x - x)/h$, an unbounded operator defined on the
  vectors where the limit exists; $T(t)$ preserves that domain and commutes with $A$
  (`generator_apply_map`); for bounded $A$, $e^{tA}$ is a C₀ semigroup with generator $A$
  (`ofBounded_generator`);
- **the easy half of Stone's theorem** ([Stone, 1932]): if every $T(t)$ is an isometry, then
  $\langle Ax, y\rangle + \langle x, Ay\rangle = 0$, so $H = iA$ is symmetric
  (`inner_generator_add_inner_generator`).

- the generator is **densely defined and closed**, as an unbounded operator should be: the
  averages $\tfrac1t\int_0^t T(s)x\,ds$ lie in its domain and tend to $x$
  (`dense_generator_domain`), and $T(h)x - x = \int_0^h T(s)Ax\,ds$ passes to limits
  (`isClosed_generator`).

- **the necessary half of the Hille–Yosida theorem** ([Engel and Nagel, 2000]): above the
  growth bound $\omega$, $\lambda - A$ is a bijection from its domain onto the whole space,
  inverted by the Laplace transform $R(\lambda)y = \int_0^\infty e^{-\lambda s}T(s)y\,ds$
  (`bijective_sub_generator`), with $\|R(\lambda)\| \le M/(\lambda-\omega)$
  (`norm_resolvent_le`).

- **the converse half of Hille–Yosida, for contractions** ([Hille, 1948], [Yosida, 1948]):
  if $A$ is densely defined and $\lambda - A$ is invertible with
  $\|(\lambda - A)^{-1}\| \le 1/\lambda$ for every $\lambda > 0$, then $A$ generates a
  C₀ semigroup of contractions (`StronglyContSemigroup.exists_generator_eq`).

The last proof is Yosida's. The **Yosida approximations**
$A_\lambda = \lambda^2 R(\lambda) - \lambda$ are bounded, so $e^{tA_\lambda}$ is an
ordinary exponential, and $A_\lambda x \to Ax$ on the domain. Each $e^{tA_\lambda}$ is a
contraction, and the mean value inequality gives
$\|e^{tA_\lambda}x - e^{tA_\mu}x\| \le t\,\|A_\lambda x - A_\mu x\|$, so the
exponentials converge; the limit is the semigroup. Its generator extends $A$, and because
$1 - A$ is already onto, it cannot be any larger.

Rescaling extends this to **quasi-contractions**: $e^{\omega t} S(t)$ is again a C₀ semigroup,
and its generator is $B + \omega$ on the same domain (`StronglyContSemigroup.generator_expShift`).
So if $B$ satisfies the conditions above, $B + \omega$ generates a semigroup with
$\|T(t)\| \le e^{\omega t}$ (`StronglyContSemigroup.exists_generator_eq_add`). The same proof
handles the general bound $M e^{\omega t}$, if the condition on the resolvent is strengthened to
all its powers, $\|R(\lambda)^n\| \le M/\lambda^n$ (Engel–Nagel 2000, Thm. II.3.8). Summing the
series of $e^{t\lambda^2 R(\lambda)}$ term by term gives $\|e^{tA_\lambda}\| \le M$, and the rest
carries the constant $M$ along. This avoids the usual detour through an equivalent norm. Conversely, every C₀ semigroup with
$\|T(t)\| \le M e^{\omega t}$ satisfies these power bounds,
$\|R(\lambda)^n\| \le M/(\lambda-\omega)^n$ (`StronglyContSemigroup.norm_resolvent_iterate_le`).
The proof is an induction: $R(\lambda)$ commutes with $T(s)$, so a bound
$\|T(t)z\| \le C e^{\omega t}$ on the whole orbit of $z$ passes to $R(\lambda)z$ with $C$ divided
by $\lambda - \omega$.

- **the hard half of Stone's theorem** ([Stone, 1932]): if $H$ is self-adjoint, then
  $-iH$ generates a C₀ semigroup of **unitaries** $U(t) = e^{-itH}$
  (`StronglyContSemigroup.exists_unitary_of_isSelfAdjoint`).

The proof of Stone's theorem runs through Hille–Yosida. For purely imaginary $c$,
$\|(\lambda - cH)x\| \ge \lambda\|x\|$, because $\langle x, Hx\rangle$ is real. So
$\lambda - cH$ is injective with closed range ($H$ is closed), and the range is dense: a
vector orthogonal to it would be an eigenvector of $H^\dagger = H$ with a non-real
eigenvalue. Hille–Yosida then gives contraction semigroups $U$ and $V$ generated by $-iH$
and $iH$. A product rule shows that $\tfrac{d}{dt}V(t)U(t)x = 0$, so $V(t)U(t) = 1$, and
likewise $U(t)V(t) = 1$. An invertible operator whose inverse is also a contraction
preserves norms, so each $U(t)$ is unitary.

- **the converse of Stone's theorem**: the generator of a C₀ semigroup of unitaries is
  $-iH$ with $H$ self-adjoint (`StronglyContSemigroup.exists_isSelfAdjoint_of_unitary`).
  The adjoints $U(t)^*$ form another C₀ semigroup whose generator is $-A$, so both
  $1 - A$ and $1 + A$ are onto. Together with $\langle Ax, y\rangle + \langle x, Ay\rangle = 0$
  this forces $(iA)^\dagger = iA$.

So Stone's theorem is complete: self-adjoint Hamiltonians and unitary time evolutions
determine each other. The results are textbook; the formalization is ours.

## Two identical particles

Two particles hop on the sites $n$. If they are distinguishable, a configuration is an
ordered pair $(i, j)$. If they are **identical**, there is no fact about which one is where:
a configuration is an *unordered* pair $\{i, j\}$. This configuration-space view of identical
particles is due to Leinaas and Myrheim ([Leinaas and Myrheim, 1977]). It fits Barandes'
framework well, because there a system is nothing but its configurations and their
transition probabilities. In Lean, unordered pairs are Mathlib's `Sym2 n`.

- **Bosons:** any unordered pair, including $\{i, i\}$ (both on the same site).
- **Fermions:** only pairs of *distinct* sites (`ISM.FermiConfig`).

Let each particle alone evolve by a unitary $U$. Textbook quantum mechanics gives the
two-particle amplitude from $\{k, l\}$ to $\{i, j\}$ as the symmetrized or antisymmetrized
product,

$$U_{ik}U_{jl} + U_{il}U_{jk} \quad\text{(bosons, a permanent)},\qquad
U_{ik}U_{jl} - U_{il}U_{jk} \quad\text{(fermions, a determinant)}.$$

For fermions with $i = j$ the determinant vanishes: two fermions are never on the same site.
That is **Pauli exclusion**, and it is why the fermionic configuration space can leave out the
diagonal. We take the squared modulus as the transition probability (for bosons, divided by
$2$ for each doubly occupied pair: `ISM.boseWeight`).

**Theorem** (`ISM.fermiMatrix_mem_colStochastic`, `ISM.boseMatrix_mem_colStochastic`). *For
any unitary $U$, these transition probabilities form a stochastic matrix.*

*Proof.* Expand the square and use the orthonormality of the columns of $U$:

$$\sum_{i,j} \big|U_{ik}U_{jl} \pm U_{il}U_{jk}\big|^2 = 2 \pm 2\,\delta_{kl}.$$

Each unordered pair $\{i, j\}$ with $i \ne j$ appears twice in the sum over ordered pairs. For
fermions ($k \ne l$) the sum over unordered pairs is therefore $2/2 = 1$. For bosons the
factors $1/2$ for doubly occupied pairs make the count come out to $1$ as well. $\blacksquare$

With $U(0) = 1$ these matrices start at the identity, so a one-particle unitary family gives
a two-boson and a two-fermion generalized stochastic process (`ISM.boseProcess`,
`ISM.fermiProcess`). Indistinguishability is not an extra postulate on top of the
stochastic picture; it is a choice of configuration space.

The formulas are textbook quantum mechanics restricted to two particles. The stochastic
reading and the formalization are ours.

## `N` fermions

The same works for any number of fermions. A configuration is a set $S$ of $N$ occupied sites
(`ISM.FermiConfigN`), and the amplitude from $T$ to $S$ is the **Slater determinant**
$\det U[S, T]$ of the $N \times N$ minor. Its squared modulus is again a stochastic matrix
(`ISM.slaterMatrix_mem_colStochastic`), so $N$ fermions moving under a one-particle unitary
family form a generalized stochastic process (`ISM.slaterProcess`).

*Proof.* Sum over *ordered* tuples $r$ of rows instead of sets. Expanding both determinants
over permutations and summing over $r$ factorizes into column inner products of $U$:

$$\sum_{r} \big|\det U[r, T]\big|^2 = \sum_{\sigma,\tau} \operatorname{sgn}\sigma\,
\operatorname{sgn}\tau \prod_{i} \delta_{\sigma(i)\tau(i)} = N!.$$

Tuples with a repeated site give a zero determinant (Pauli again), and each set $S$ appears
as $N!$ ordered tuples, all with the same $|\det|^2$. Dividing by $N!$ gives
$\sum_S |\det U[S, T]|^2 = 1$. $\blacksquare$ This avoids the Cauchy–Binet formula, which
Mathlib does not have.

## `N` bosons

For bosons a configuration is a tuple of sites up to reordering, a multiset
(`ISM.BoseConfigN`). The amplitude is the **permanent** of the minor, and the probability is

$$P(q \leftarrow p) = \frac{|\operatorname{perm} U[q, p]|^2}{|\mathrm{Stab}\,q|\;|\mathrm{Stab}\,p|},$$

where $|\mathrm{Stab}\,q|$ is the number of permutations that fix the tuple: the product of
the factorials of the occupation numbers. This matrix is stochastic too
(`ISM.boseMatrixN_mem_colStochastic`), giving the $N$-boson process `ISM.boseProcessN`.

*Proof.* The same expansion gives, over ordered tuples, $\sum_r |\operatorname{perm}
U[r, p]|^2 = N!\,|\mathrm{Stab}\,p|$: now repeated sites do not cancel, and the sum counts the
pairs of permutations that agree on $p$. Each configuration $q$ appears as
$N!/|\mathrm{Stab}\,q|$ ordered tuples (orbit–stabilizer), and dividing gives
$\sum_q P(q \leftarrow p) = 1$. $\blacksquare$

## Towards the spectral theorem: the Cayley transform

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/Cayley.lean`

The spectral theorem for an unbounded self-adjoint $H$ is what the harmonic oscillator and the
hydrogen atom need in position space. Mathlib has it only for bounded normal operators, as a
continuous functional calculus. We follow von Neumann's route [von Neumann, 1930], which reduces
the unbounded case to a unitary one through the **Cayley transform**

$$U = (H - i)(H + i)^{-1} = 1 - 2(1 - iH)^{-1},$$

the analogue of the Möbius map $x \mapsto (x - i)/(x + i)$ from the real line to the unit circle.
For $x$ in the domain, $\|(1 + iH)x\| = \|(1 - iH)x\|$ because $\langle x, Hx\rangle$ is real, so $U$
is an isometry; it is onto because $1 + iH$ is, so it is unitary
(`IsSelfAdjoint.cayley_mem_unitary`). The point $1$, the image of $\infty$, is not an eigenvalue
(`IsSelfAdjoint.eq_zero_of_cayley_apply_eq`), the domain of $H$ is the range of $1 - U$, and
$H(1 - U)y = i(1 + U)y$ (`IsSelfAdjoint.cayley_inverse`): $U$ determines $H$.

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/SpectralTheorem.lean`

Now the **functional calculus**. For $f \in C_0(\mathbb R)$, a continuous function vanishing at
$\pm\infty$, we move $f$ to the circle: $g(z) = f\big(i(1 + z)/(1 - z)\big)$ and $g(1) = 0$. As
$z \to 1$ along the circle, $i(1 + z)/(1 - z) \to \pm\infty$, so $g$ is continuous there
(`Complex.continuousOn_circleFun`), and Mathlib's continuous functional calculus for the normal
operator $U$ gives $f(H) := g(U)$ (`IsSelfAdjoint.fc`). It is a $*$-homomorphism with
$\|f(H)\| \le \sup|f|$ (`fc_mul`, `fc_star`, `norm_fc_le`), and for $f(x) = 1/(x + i)$ it gives
exactly the resolvent $(H + i)^{-1}$ (`IsSelfAdjoint.fc_resolvent_spec`): on the circle $g$ is
$(1 - z)/(2i)$, and $(1 - U)/(2i) = (H + i)^{-1}$.

Then the **spectral measures**. For a vector $x$, $f \mapsto \langle x, f(H)x\rangle$ is a
positive linear functional on the compactly supported continuous functions, because $f \ge 0$
gives $f(H) \ge 0$. The Riesz–Markov–Kakutani theorem, which Mathlib has, turns it into a
measure $\mu_x$ on $\mathbb R$ (`IsSelfAdjoint.spectralMeasure`) with

$$\langle x, f(H)x\rangle = \int f\,d\mu_x \qquad\text{and}\qquad \mu_x(\mathbb R) \le \|x\|^2$$

(`IsSelfAdjoint.inner_fc_eq_integral`, `spectralMeasure_univ_le`). This is the spectral theorem
in measure form: for a unit vector, $\mu_x$ is the probability distribution of the energy in
the state $x$.

Next, the calculus extends to **bounded** continuous $f$, such as $e^{-itx}$, which does not
vanish at infinity. The trick is to multiply by the resolvent $r(x) = (x+i)^{-1}$, which does:
$f r$ is in $C_0$, so $(fr)(H)$ is already defined, and we set $f(H)\,r(H)z := (fr)(H)z$. The
range of $r(H)$ is dense, and positivity of $(\|f\|^2|r|^2 - |fr|^2)(H)$ gives
$\|(fr)(H)z\| \le \|f\|_\infty \|r(H)z\|$, so $f(H)$ extends by continuity to a bounded
operator (`IsSelfAdjoint.fb`). It is linear, multiplicative and $*$-preserving, with
$\|f(H)\| \le \|f\|_\infty$.

With $f(x) = e^{itx}$ this gives a unitary group $e^{itH}$ (`IsSelfAdjoint.expGroup`). Its
generator is $iH$ on the vectors $r(H)^2 z$, because there the difference quotient is
$(H+i)^{-2}$ times $(e^{ihx} - 1)/h - ix$, which is at most $3h$. A product rule on this core shows
that **any** contraction semigroup generated by $-iH$, in particular Stone's, satisfies
$U(t)\,e^{itH} = 1$, so

$$U(t) = e^{-itH} \quad\text{(functional calculus)}$$

(`IsSelfAdjoint.eq_fb_expI_of_generator`, `exists_generator_eq_fb`). This also shows that the
group is unique. The construction is the standard one (Reed–Simon 1980, §VIII.3–4); the route
through the Cayley transform and the core $r(H)^2E$ is how we chose to formalize it.

Last, the **Borel calculus** for bounded *measurable* $\varphi$, such as the indicator $1_A$ of
a set of energies. Polarization defines $\int\varphi\,d\mu_{x,y} :=
\tfrac14\sum_{c\in\{\pm1,\pm i\}}\bar c\int\varphi\,d\mu_{x+cy}$. Every identity this form
needs (sesquilinear, bounded, multiplicative) holds for compactly supported continuous
$\varphi$, and a finite measure on $\mathbb R$ is determined by its integrals of those
(Riesz–Markov–Kakutani uniqueness), so the identities pass to all bounded measurable $\varphi$.
The Riesz representation then gives an operator $\varphi(H)$ (`IsSelfAdjoint.borel`) with
$\langle x,\varphi(H)x\rangle = \int\varphi\,d\mu_x$ and $(\varphi\psi)(H) = \varphi(H)\psi(H)$.
A cutoff argument shows $\mu_x(\mathbb R) = \|x\|^2$. The **spectral projections**
$E(A) = 1_A(H)$ (`IsSelfAdjoint.spectralProj`) are orthogonal projections with
$E(A\cap B) = E(A)E(B)$, $E(\mathbb R) = 1$, and

$$\langle\psi, E(A)\psi\rangle = \mu_\psi(A).$$

That is the Born rule for an observable with continuous spectrum: in the state $\psi$, the
energy lies in $A$ with probability $\mu_\psi(A)$, and $\mu_\psi$ is a probability measure.
Finally, $H$ itself is $\int\lambda\,dE(\lambda)$: a vector $x$ is in the domain of $H$
exactly when $\int\lambda^2\,d\mu_x < \infty$, and then

$$\|Hx\|^2 = \int\lambda^2\,d\mu_x, \qquad \langle x, Hx\rangle = \int\lambda\,d\mu_x$$

(`IsSelfAdjoint.mem_domain_of_integrable`, `norm_map_sq_eq_integral`,
`inner_map_eq_integral`), so the mean energy is the mean of $\mu_x$. The key step is
$\mu_{r(H)y} = |r|^2\mu_y$ with $r(\lambda) = (\lambda+i)^{-1}$, since every vector of the domain is
$r(H)y$. This completes the spectral theorem for unbounded self-adjoint operators in the
project (for real $\varphi$ in the Borel calculus). The
uniqueness-transfer organization of the proofs is ours; the theorem is von Neumann's (1930).

## Density operators in infinite dimensions

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/DensityOperator.lean`

Mathlib has the trace only in finite dimensions. For a positive operator $\rho$ on a Hilbert
space we define it in a Hilbert basis $(e_i)$ as
$\operatorname{tr}\rho = \sum_i \langle e_i, \rho e_i\rangle \in [0, \infty]$, and prove that it
does not depend on the basis (`ContinuousLinearMap.traceIn_eq`). The proof writes
$\langle e_i, \rho e_i\rangle = \|\sqrt\rho\, e_i\|^2$ and expands with Parseval in a second
basis $(f_j)$:

$$\sum_i \|\sqrt\rho\, e_i\|^2 = \sum_i \sum_j |\langle f_j, \sqrt\rho\, e_i\rangle|^2
= \sum_j \sum_i |\langle e_i, \sqrt\rho\, f_j\rangle|^2 = \sum_j \|\sqrt\rho\, f_j\|^2.$$

A **density operator** is a positive operator of trace one
(`ContinuousLinearMap.IsDensityOperator`), as in von Neumann's formulation. Two facts follow:
the **Born rule** holds in any basis, that is, the numbers $\langle e_i, \rho e_i\rangle$ are
probabilities (`IsDensityOperator.hasSum_re_inner`), and **unitary channels**
$\rho \mapsto U\rho U^*$ preserve density operators (`IsDensityOperator.conj_unitary`), and so do
channels with finitely many Kraus operators, $\rho \mapsto \sum_i K_i \rho K_i^*$ with
$\sum_i K_i^* K_i = 1$ (`IsDensityOperator.kraus`, Kraus, 1971), including countably many
Kraus operators with the sums converging pointwise (`IsDensityOperator.kraus_hasSum`).

For operators that are not positive we take as **trace class** the complex span of the
positive operators with finite trace (`ContinuousLinearMap.traceClass`; this choice of
definition is ours). For such $T$ the sum $\sum_i \langle e_i, T e_i\rangle$ converges in every
basis to the same number (`ContinuousLinearMap.hasSum_trace`): it holds for each positive
generator and passes to linear combinations. This gives the trace as a linear functional
(`ContinuousLinearMap.traceLM`). The textbook definition asks that $\operatorname{tr}|T| < \infty$
with $|T| = \sqrt{T^*T}$ [Reed and Simon, 1980, §VI.6], and the two definitions agree
(`ContinuousLinearMap.mem_traceClass_iff`). The proof uses the **polar decomposition**
$T = V|T|$ (`ContinuousLinearMap.polarV`), which we build: since $\||T|x\| = \|Tx\|$, the map
$|T|x \mapsto Tx$ extends to an isometry on the closure of the range of $|T|$, and $V$ is that
isometry composed with the orthogonal projection, so $V^*T = |T|$. If
$\operatorname{tr}|T| < \infty$, then $T = B^*A$ with $A = |T|^{1/2}$ and $B = |T|^{1/2}V^*$, and
the polarization identity $B^*A = \tfrac14\sum_{k=0}^{3} i^k (A + i^kB)^*(A + i^kB)$ writes $T$ as
a combination of four positive operators with finite trace. Conversely, for $T$ in the span,
$\operatorname{tr}|T| = \sum_i \langle e_i, V^*Te_i\rangle$, and Cauchy–Schwarz bounds each
positive generator's contribution.

The same idea gives the **trace norm** $\|T\|_1 = \operatorname{tr}|T|$
(`ContinuousLinearMap.traceNorm`). For every contraction $W$,
$\sum_i |\langle e_i, WSe_i\rangle| \le \operatorname{tr}|S|$; taking $W = V^*$ for $S + T$ gives
the triangle inequality $\|S + T\|_1 \le \|S\|_1 + \|T\|_1$, and taking $W = 1$ gives
$|\operatorname{tr} T| \le \|T\|_1$. The trace norm is homogeneous and vanishes only at $0$.
Trace-class operators form a left ideal, $\|AT\|_1 \le \|A\|\,\|T\|_1$
(`ContinuousLinearMap.mul_mem_traceClass`), so for a density operator the **expectation
value** $\operatorname{tr}(A\rho)$ of a bounded observable $A$ is defined and
$|\operatorname{tr}(A\rho)| \le \|A\|$ (`IsDensityOperator.norm_trace_mul_le`).

The trace class is also **complete** in the trace norm (`exists_tendsto_traceNorm`). First,
$\|T\| \le \|T\|_1$, so a trace-norm Cauchy sequence converges in operator norm to some $T$.
Then $\operatorname{tr}|\cdot|$ is lower semicontinuous: it is a supremum of finite sums
$\sum_{i\in F}|\langle e_i, W S e_i\rangle|$ over contractions $W$, each continuous in $S$. So
$\|T - T_m\|_1 \le \limsup_n \|T_n - T_m\|_1$, which is small (Reed–Simon 1980, §VI.6).

Finally, the **dual of the trace class is $B(\mathcal H)$** (`exists_eq_trace_mul`): every linear
functional $\varphi$ with $|\varphi(T)| \le C\|T\|_1$ is $\varphi(T) = \operatorname{tr}(AT)$ for a
bounded $A$ with $\|A\| \le C$, and $A$ is unique (Reed–Simon 1980, Thm. VI.26). The operator
$A$ comes from the Riesz representation of $\langle x, Ay\rangle = \varphi(|y\rangle\langle x|)$.
Equality on all of the trace class follows because finite-rank operators are dense:
$T = \sum_i |V s e_i\rangle\langle s e_i|$ with $s = \sqrt{|T|}$, and the tails have trace norm at
most $\sum_{i\notin F}\|s e_i\|^2$. Physically, observables are exactly the continuous linear
functionals on states.

## The Born representation on countable spaces

> Code: `IndivisibleStochasticMechanics/Quantum/BornKernel.lean`

With a Hilbert basis $(e_i)$ indexed by the configurations, Barandes' correspondence
[Barandes, 2023a] reads the transition probabilities off a unitary evolution:

$$\Gamma_{ij}(t) = |\langle e_i, U(t) e_j\rangle|^2.$$

The configurations may now be countably infinite (energy levels, bound states, lattice sites).
For a unitary $V$, Parseval gives $\sum_i |\langle e_i, V e_j\rangle|^2 = \|V e_j\|^2 = 1$ and
$\sum_j |\langle e_i, V e_j\rangle|^2 = \|V^* e_i\|^2 = 1$, so the infinite matrix is doubly
stochastic (`ISM.tsum_bornWeight_col`, `ISM.tsum_bornWeight_row`). A unitary evolution with
$U(0) = 1$, for example the one Stone's theorem gives from a self-adjoint Hamiltonian, then
defines a generalized stochastic process (`ISM.bornProcess`).

On a continuum such as $\mathbb R$ this formula does not carry over directly: a unitary on
$L^2(\mathbb R)$ need not have a kernel $\Theta(x,y)$ for which $|\Theta(x,y)|^2$ is a probability
density in $x$. For the Fourier transform $|\Theta|^2$ is constant. In fact $\Theta(\cdot, y)$ is
formally $U\delta_y$, and $\delta_y$ is not in $L^2$, so the normalization
$\int|\Theta(x,y)|^2dx = 1$ cannot hold exactly.

> Code: `IndivisibleStochasticMechanics/Quantum/ContinuumBorn.lean`

What does work is to use Markov kernels instead of densities, with states localized near
each configuration. For a unitary $V$ on $L^2(X,\mu)$ and a continuous family of unit vectors
$\varphi_y$ concentrated near $y$, the **localized Born kernel**

$$\Gamma(A \mid y) = \int_A |(V\varphi_y)(x)|^2\,d\mu(x)$$

is a Markov kernel (`ISM.isMarkovKernel_localBornKernel`). On a countable space with exact
point states $\varphi_y = \delta_y$ it gives back the Born weights above
(`ISM.localBornKernel_pointState_singleton`). On a space without atoms, such as $\mathbb R$ with
Lebesgue measure, it puts no mass on any single point, so it is **never** the identity kernel
(`ISM.localBornKernel_ne_id`). At $t = 0$ the process starts from the spread
$|\varphi_y|^2\,d\mu$ rather than from $y$ itself. This formulation, and the obstruction, are
ours. The open question is the sharp limit: whether $\Gamma^\varepsilon(t)$ has a limit as the
localized states shrink to points, for physical Hamiltonians.

## The harmonic oscillator

> Code: `IndivisibleStochasticMechanics/Examples/Oscillator.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/PointSpectrum.lean`

In the number representation, the oscillator lives on a Hilbert space with a Hilbert basis
$(e_n)_{n\ge 0}$ of number states, and $H e_n = \omega(n + \tfrac12) e_n$. $H$ is unbounded, so
we have to say on which domain it is self-adjoint. We avoid computing its adjoint by hand. The
diagonal unitaries $e^{-itH} e_n = e^{-it\omega(n+1/2)} e_n$ form a strongly continuous unitary
group; strong continuity is dominated convergence for $\sum_n |e^{-it\lambda_n} - 1|^2|x_n|^2$.
The converse half of Stone's theorem then provides the self-adjoint generator, and each $e_n$
is in its domain with the right eigenvalue (`HilbertBasis.exists_isSelfAdjoint_diag`,
`ISM.exists_oscillator`). The same construction works for any real sequence $\lambda_n$, that is,
for any Hamiltonian with pure point spectrum.

For indivisible stochastic mechanics, two facts. In the energy basis the Born process is
trivial: $\Gamma(t)$ is the identity, because stationary states never jump
(`ISM.bornKernel_diagOp_self`). After one period $T = 2\pi/\omega$ the evolution is
$e^{-iTH} = -1$, since $e^{-i\pi(2n+1)} = -1$ (`ISM.oscillator_period`). The global sign drops out
of $|\langle e_i, U e_j\rangle|^2$, so in **every** countable configuration basis the oscillator's
process is periodic, $\Gamma(t + T) = \Gamma(t)$, and $\Gamma(T)$ is the identity
(`ISM.oscillator_bornKernel_periodic`, `ISM.oscillator_bornKernel_period`). These two
observations are elementary consequences of the spectrum, added here.

### The oscillator in the position representation

> Code: `IndivisibleStochasticMechanics/Examples/OscillatorPosition.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/HermiteBasis.lean`

In position space the configurations are the points $x \in \mathbb R$ and the Hilbert space is
$L^2(\mathbb R)$. We measure lengths in units of the oscillator length $\sqrt{\hbar/m\omega}$.
The construction above needs only a Hilbert basis, and the **Hermite functions** are one.
We obtain them by Gram–Schmidt from $x^n e^{-x^2/2}$ (`hermiteBasis`). Their completeness is
classical (see e.g. Reed and Simon, vol. I, ch. V); the formal proof follows the usual
argument. Suppose $F \in L^2$ is orthogonal to every $x^n e^{-x^2/2}$. Expand $e^{ixt}$ in its
power series; the bound $e^{-x^2/2 + |t||x|}|F(x)|$ is integrable, so the series can be
integrated term by term, and the Fourier transform of $e^{-x^2/2}F$ vanishes. Fourier
uniqueness then gives $F = 0$ (`ae_eq_zero_of_moments`). We deduce Fourier uniqueness from
Mathlib's uniqueness of characteristic functions of finite measures, applied to the positive
and negative parts. The first $n+1$ Hermite functions span exactly the functions
$p(x)e^{-x^2/2}$ with $\deg p \le n$ (`span_hermiteBasis_Iic`). So there is a self-adjoint $H$ on
$L^2(\mathbb R)$ with $H h_n = \omega(n+\tfrac12) h_n$ (`ISM.exists_oscillator_position`).

With the localized Born kernels of the previous section, the oscillator gets a genuine
stochastic process on the continuum. For every continuous family of unit states $\varphi_y$,
$\Gamma(t)(A \mid y) = \int_A |(e^{-itH}\varphi_y)(x)|^2\,dx$ is a Markov kernel at every time
(`ISM.isMarkovKernel_oscillator_localBornKernel`). It is periodic with the classical period,
$\Gamma(t + 2\pi/\omega) = \Gamma(t)$, because a global sign does not change Born probabilities
(`ISM.localBornKernel_neg`, `ISM.oscillator_localBornKernel_periodic`). Unlike the countable
case, after one period the process is back at $\Gamma(0)$, which is *not* the identity
(`ISM.oscillator_localBornKernel_period`): it returns to the initial spread of the localized
states, never to exact positions. These continuum statements are original to this project.

So far $H$ is defined by its spectrum. It is also the differential operator. The Hermite
functions are eigenfunctions of $-\tfrac12 \tfrac{d^2}{dx^2} + \tfrac12 x^2$: the $n$-th is
$q(x)e^{-x^2/2}$ with $\deg q = n$ and $-\tfrac12 g'' + \tfrac12 x^2 g = (n+\tfrac12) g$
(`hermiteBasis_eigenfunction`). On $g = p(x)e^{-x^2/2}$ the operator acts on the polynomial as
$p \mapsto \tfrac12(-p'' + 2xp' + p)$ (`oscDiff_gPoly`). The proof needs no explicit formula
for the Hermite polynomials. That polynomial operator is symmetric for the Gaussian inner
product, a consequence of the moment recursion $2M_{k+2} = (k+1)M_k$ for
$M_k = \int x^k e^{-x^2}dx$, itself an integration by parts (`inner_polyLp_hermiteOp`). It is
also triangular on degrees. So for the $n$-th Gram–Schmidt polynomial $q$, the difference
$\tfrac12(-q'' + 2xq' + q) - (n+\tfrac12)q$ has degree $< n$ and is orthogonal to everything of
degree $< n$, hence zero. It follows that every $p(x)e^{-x^2/2}$ is in the domain of $H$ and
$Hg = \omega(-\tfrac12 g'' + \tfrac12 x^2 g)$ there (`ISM.exists_oscillator_position_oscDiff`).
These functions also form a *core*, so $H$ is exactly the closure of the differential operator
on them. Every $x$ in the domain of $H$ is the limit of the truncations
$\sum_{n \in s}\langle h_n, x\rangle h_n$, which are of the form $p(x)e^{-x^2/2}$, and their images
$\sum_{n\in s} \omega(n+\tfrac12)\langle h_n, x\rangle h_n$ converge to $Hx$. This holds because
self-adjointness gives $\langle h_n, Hx\rangle = \omega(n+\tfrac12)\langle h_n, x\rangle$
(`HilbertBasis.hasSum_eigen`).

## Perturbations: the Kato–Rellich theorem

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/KatoRellich.lean`

Realistic Hamiltonians are sums $H = A + B$ of a free part and a potential, and the sum of two
unbounded operators need not be self-adjoint. Kato's theorem (T. Kato, *Trans. Amer. Math.
Soc.* 70 (1951); Reed and Simon, vol. II, Thm. X.12) settles the standard case. Let $A$ be
self-adjoint and $B$ symmetric with $\operatorname{dom} A \subseteq \operatorname{dom} B$, and
suppose $\|Bx\| \le a\|Ax\| + b\|x\|$ with $a < 1$. Then $A + B$ is self-adjoint on
$\operatorname{dom} A$ (`LinearPMap.isSelfAdjoint_add`).

The proof uses the basic criterion: a densely defined symmetric $T$ is self-adjoint once
$\mu \mp iT$ are onto for some $\mu > 0$ (`LinearPMap.isSelfAdjoint_of_surjective`; Reed and
Simon, vol. I, Thm. VIII.3). For large $\mu$, the operator $K = cB(\mu - cA)^{-1}$ ($c = \pm i$)
has norm at most $a + b/\mu < 1$, because $\|A(\mu - cA)^{-1}\| \le 1$ and
$\|(\mu - cA)^{-1}\| \le 1/\mu$. So $\mu - c(A + B) = (1 - K)(\mu - cA)$ is onto, and
$1 - K$ is inverted by the Neumann series. This is what the hydrogen atom needs, with
$A = -\tfrac12\Delta$ and $B = -1/r$. It also needs two analytic inputs on $L^2(\mathbb R^3)$:
the self-adjointness of the Laplacian, and the bound $\|\psi/r\| \le a\|\Delta\psi\| + b\|\psi\|$.
The next two sections supply them.

## The free Hamiltonian $-\tfrac12\Delta$

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/MultiplicationOperator.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/FreeHamiltonian.lean`

The first analytic input for hydrogen follows the textbook route (Reed and
Simon, vol. I, §VIII.3 and vol. II, §IX.7): in Fourier space the Laplacian is a
multiplication operator.

**Multiplication operators.** For a real measurable $f$, multiplication by $f$ on
$\{\psi : f\psi \in L^2(\mu)\}$ is self-adjoint (`MeasureTheory.exists_isSelfAdjoint_mul`).
We never compute an adjoint here. The phases $e^{-itf}$ form a strongly continuous unitary
group (`MeasureTheory.phaseGroup`), so by the converse half of Stone's theorem, $i$ times its
generator is self-adjoint. It remains to identify the generator. If $f\psi \in L^2$, dominated
convergence with the bound $|e^{-i\theta} - 1| \le |\theta|$ gives $A\psi = -if\psi$.
Conversely, on the domain the difference quotients converge in $L^2$. A subsequence then
converges almost everywhere, and its pointwise limit is $-if\psi$, so $f\psi \in L^2$.

**The Laplacian.** Mathlib provides the Fourier–Plancherel transform as a unitary on
$L^2(V)$, for $V$ a finite-dimensional real inner product space such as $\mathbb R^3$
(`MeasureTheory.Lp.fourierTransformₗᵢ`). It also provides the identity
$\Delta = -(2\pi)^2\,\mathcal F^{-1}\|\xi\|^2\mathcal F$ on Schwartz functions
(`SchwartzMap.laplacian_eq_fourierMultiplierCLM`, by Moritz Doll and the Mathlib community).
With the convention $e^{-2\pi i\langle x,\xi\rangle}$, $-\tfrac12\Delta$ has symbol
$2\pi^2\|\xi\|^2$. The free evolution is the phase group of this symbol conjugated by
$\mathcal F$ (`MeasureTheory.freeGroup`). By Stone's theorem, this yields a self-adjoint $H_0$
(`MeasureTheory.exists_freeHamiltonian_laplacian`) with three properties:

- its domain is exactly $\{\psi : \|\xi\|^2\hat\psi \in L^2\}$, the Sobolev space $H^2$;
- it acts as $\widehat{H_0\psi} = 2\pi^2\|\xi\|^2\hat\psi$;
- it equals $-\tfrac12\Delta$ on every Schwartz function.

## The hydrogen atom

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/SchrodingerOperator.lean`,
> `IndivisibleStochasticMechanics/Examples/Hydrogen.lean`

In atomic units the hydrogen-like Hamiltonian is $H = -\tfrac12\Delta - \kappa/r$ on
$L^2(\mathbb R^3)$, with $\kappa = Z$ the nuclear charge. Kato proved it self-adjoint (T. Kato,
*Trans. Amer. Math. Soc.* 70 (1951)). We follow the proof in Reed and Simon (vol. II,
Thm. X.15). That theorem is more general: in dimension at most three, $H_0 + W$ is self-adjoint
on the domain of $H_0$ for every real $W = W_1 + W_2$ with $W_1 \in L^2$ and $W_2$ bounded
(`MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add`). The proof has four steps.

1. **Functions in the domain of $H_0$ are bounded.** If $\hat\psi$ and $\|\xi\|^2\hat\psi$ are
   in $L^2$, then $\hat\psi \in L^1$, by Cauchy–Schwarz against $(\gamma + 2\pi^2\|\xi\|^2)^{-1}$.
   This weight is in $L^2$ exactly because the dimension is at most three
   (`MeasureTheory.integrable_of_memLp_kinetic`). An $L^1$ Fourier transform gives a bounded
   function: $|\psi(x)| \le \|\hat\psi\|_1$. For this we prove that on $L^1 \cap L^2$ Mathlib's
   $L^2$ inverse transform is the Fourier integral, by comparing both as tempered distributions
   (`MeasureTheory.Lp.fourierInv_ae_eq_integral`). Together:
   $\|\psi\|_\infty \le c_\gamma(\gamma\|\psi\| + \|H_0\psi\|)$, with
   $c_\gamma = \|(\gamma + 2\pi^2\|\xi\|^2)^{-1}\|_2$.
2. **The constant can be made small.** $c_\gamma \to 0$ as $\gamma \to \infty$, by dominated
   convergence (`MeasureTheory.tendsto_norm_inv_gamma_add`).
3. **The bound.** $\|W\psi\| \le \|W_1\|_2\|\psi\|_\infty + C\|\psi\|
   \le a\|H_0\psi\| + b\|\psi\|$ with $a = c_\gamma\|W_1\|_2 < \tfrac12$.
4. **Conclusion.** Multiplication by $W$ is self-adjoint, hence symmetric, so Kato–Rellich
   applies.

The Schwartz functions are a core for $H_0$
(`MeasureTheory.exists_schwartz_tendsto_freeHamiltonian`). To approximate $\psi$, approximate
$(1 + \|\xi\|^2)\hat\psi \in L^2$ by Schwartz functions $v_n$. Then $\varphi_n$ is the inverse
transform of $(1 + \|\xi\|^2)^{-1}v_n$. This factor has temperate growth, so it keeps Schwartz
functions Schwartz. The same bound makes them a core for $H_0 + W$ too. Every state in the
domain is then a limit of smooth, rapidly decaying states whose energies converge.

For hydrogen, $1/r$ splits into its part inside the unit ball, which is in $L^2(\mathbb R^3)$
because $\int_{r<1} r^{-2}\,d^3x < \infty$, and its part outside, which is bounded by $1$
(`ISM.exists_hydrogen`).

**What this gives ISM.** By Stone's theorem, $H$ generates a unitary evolution $U(t)$. So for
any normalized states $\varphi_y$ localized near each $y \in \mathbb R^3$, the localized Born
process of hydrogen is a Markov kernel on $\mathbb R^3$ at every time
(`ISM.isMarkovKernel_hydrogen_localBornKernel`; this connection is ours, built on the Born-rule
dictionary of Barandes).

### The ground state

> Code: `IndivisibleStochasticMechanics/Examples/HydrogenGroundState.lean`

For $\kappa > 0$, $e^{-\kappa r}$ is in the domain of $H$, and
$He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$
(`ISM.Hydrogen.exists_hydrogen_ground_state`). This is the familiar ground-state energy
$-Z^2/2$ hartree of hydrogen-like atoms. In physics books (e.g. Griffiths and Schroeter, §4.2) it is obtained by applying the
radial Laplacian to $e^{-\kappa r}$. The difficulty in Lean is that $e^{-\kappa r}$ is not
smooth at the origin, where $1/r$ is singular. The proof has four steps.

1. **Smooth it.** Replace $e^{-\kappa r}$ by $g_\varepsilon = e^{-\kappa\sqrt{r^2+\varepsilon^2}}$.
   This function is smooth. Integrating by parts twice against a Schwartz function $\chi$ along
   each vector of an orthonormal basis gives
   $\int g_\varepsilon\,\Delta\chi = \int(\Delta g_\varepsilon)\,\chi$
   (`ISM.Hydrogen.integral_gsε_mul_laplacian`).
2. **Let $\varepsilon \to 0$.** The bound $|\Delta g_\varepsilon| \le \kappa^2 + (d+1)\kappa/r$
   holds uniformly in $\varepsilon$, and $\chi/r$ is integrable in dimension $d \ge 2$. So
   dominated convergence gives
   $\int e^{-\kappa r}\Delta\chi = \int e^{-\kappa r}(\kappa^2 - (d-1)\kappa/r)\,\chi$
   (`ISM.Hydrogen.integral_gs_mul_laplacian`). In $\mathbb R^3$ the term $2\kappa/r$ cancels
   the Coulomb term exactly.
3. **The eigenvalue equation in weak form.** Hence
   $\langle e^{-\kappa r}, H\varphi\rangle = -\tfrac{\kappa^2}{2}\langle e^{-\kappa r},
   \varphi\rangle$ for every Schwartz $\varphi$. Because Schwartz functions are a core, it holds
   for every $\varphi$ in the domain.
4. **Self-adjointness.** That makes $e^{-\kappa r}$ a vector in the domain of $H^\dagger = H$,
   with $He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$.

The excited states $-\kappa^2/2n^2$ and the continuous spectrum are not computed. Nor do we
prove that $-\kappa^2/2$ is the lowest energy.

## What is still missing

- **Why only bosons and fermions?** In three dimensions the configuration space of identical
  particles allows only these two (Leinaas and Myrheim); in two dimensions anyons appear.
  Here the two sign choices are put in by hand.
- **The sharp continuum limit**: whether the localized Born kernels have a limit as the
  states $\varphi_y$ concentrate at $y$, for physical Hamiltonians.
- **The rest of the hydrogen spectrum**: the ground state $-\kappa^2/2$ is done; the excited
  states $-\kappa^2/2n^2$, the continuum $[0,\infty)$ and the lower bound $H \ge -\kappa^2/2$
  are not.
