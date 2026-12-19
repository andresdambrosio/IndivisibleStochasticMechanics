# 15. Quantum mechanics in infinite dimensions

> Code: `IndivisibleStochasticMechanics/ForMathlib/Analysis/StronglyContSemigroup.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/Cayley.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/SpectralTheorem.lean` and
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/DensityOperator.lean`

## The physical idea

Up to now every configuration space has been finite, and every operator a matrix. A
particle on a line, or an electron around a nucleus, has infinitely many configurations,
and its Hamiltonian, such as $-\tfrac{1}{2m}\nabla^2 + V$, is not a matrix. Before we can
build stochastic processes for those systems (chapter 16), we need the infinite-dimensional
versions of three tools of the earlier chapters:

| Finite dimensions | Infinite dimensions | Section |
|---|---|---|
| $U(t) = e^{-itH}$ as a power series (chapter 5) | strongly continuous groups and **Stone's theorem** | 3–5 |
| diagonalizing a Hermitian matrix | the **spectral theorem** | 6 |
| density matrices and channels (chapter 7) | **density operators** and the trace class | 7 |

This chapter is the most mathematical of the book. The results are classic textbook
functional analysis (Stone, Hille, Yosida, von Neumann); what is ours is the formalization
and some choices of route, said explicitly where they occur. Mathlib did not have most of
these theorems, so the code lives in `ForMathlib/`, written to be upstreamed. If you only
want the physics, read section 1, the statements in bold, and the summary in section 8.

## 1. A primer on operators in Hilbert space

We recall the vocabulary that the rest of the chapter uses. A good reference is Reed and
Simon, vol. I (1980), chapters II, VI and VIII.

**Hilbert space.** A complex vector space $\mathcal H$ with an inner product
$\langle x, y\rangle$ (linear in $y$, antilinear in $x$) that is *complete*: every Cauchy
sequence converges. Examples: $\mathbb C^n$; the square-summable sequences $\ell^2$; the
square-integrable functions $L^2(\mathbb R^3)$, where the wave functions of quantum
mechanics live.

**Hilbert basis.** An orthonormal family $(e_i)$ whose finite linear combinations are dense.
Every vector expands as $x = \sum_i \langle e_i, x\rangle e_i$, and **Parseval's identity**
$\|x\|^2 = \sum_i |\langle e_i, x\rangle|^2$ holds. It is the infinite version of an
orthonormal basis. In $L^2$ there is no basis of "position states": $\delta$ functions are
not square-integrable.

**Bounded operators.** A linear map $A$ defined on all of $\mathcal H$ with
$\|Ax\| \le C\|x\|$. The smallest such $C$ is the **operator norm** $\|A\|$. Bounded
operators behave much like matrices: they have an adjoint $A^\dagger$ with
$\langle A^\dagger x, y\rangle = \langle x, Ay\rangle$, and power series in them converge.
A **unitary** is a bounded $U$ with $U^\dagger U = UU^\dagger = 1$; an **isometry** only
has $\|Ux\| = \|x\|$; a **contraction** has $\|U\| \le 1$.

**Unbounded operators.** Physical Hamiltonians are not bounded: kinetic energy can be as
large as you like. Such an $H$ is defined only on a subspace, its **domain**
$\operatorname{dom} H$. For $-\tfrac12 \tfrac{d^2}{dx^2}$ on $L^2(\mathbb R)$, the domain
must exclude functions that are not differentiable. The domain is *part of the operator*:
the same formula on two different domains gives two different operators. We always ask
the domain to be **dense**.

**Adjoint, symmetric, self-adjoint.** The adjoint $H^\dagger$ is defined on the vectors $y$
for which $x \mapsto \langle y, Hx\rangle$ is bounded, by
$\langle H^\dagger y, x\rangle = \langle y, Hx\rangle$. The operator $H$ is **symmetric** if
$\langle Hx, y\rangle = \langle x, Hy\rangle$ on its domain, and **self-adjoint** if
moreover $\operatorname{dom} H^\dagger = \operatorname{dom} H$, so that $H^\dagger = H$
exactly. In finite dimensions the two notions coincide (both say "Hermitian"). In infinite
dimensions they do not, and the difference is physics: **only self-adjoint operators
generate unitary evolutions** (Stone's theorem, below). A symmetric operator with too small
a domain is an incomplete specification of the dynamics. The classic example is
$-i\,\tfrac{d}{dx}$ on a finite interval: what happens at the endpoints is a boundary
condition that the formula alone does not fix.

**Closed operators and cores.** $H$ is **closed** if whenever $x_n \to x$ in the domain and
$Hx_n \to y$, then $x$ is in the domain and $Hx = y$. Self-adjoint operators are closed. A
**core** is a subspace $D$ of the domain from which everything can be recovered by limits:
every $x$ in the domain is a limit of $x_n \in D$ with $Hx_n \to Hx$. Cores let us check
identities on nice functions (smooth, rapidly decaying) and extend them.

**Resolvent.** For a number $\lambda$, if $\lambda - H$ is a bijection from the domain onto
$\mathcal H$ with bounded inverse, that inverse $R(\lambda) = (\lambda - H)^{-1}$ is the
**resolvent**. It is a bounded operator that carries all the information of $H$, and many
proofs work with it instead of $H$.

**In Lean.** An unbounded operator is a `LinearPMap`, written `E →ₗ.[ℂ] E`: a linear map
together with its domain, a submodule. A bounded operator is a continuous linear map
`E →L[ℂ] E`.

## 2. Why the power series is not enough

In chapter 5, $U(t) = e^{-itH} = \sum_k (-itH)^k/k!$. For unbounded $H$ the series makes no
sense: $H^k x$ may not even be defined, and when it is, the series need not converge. The
replacement keeps the *properties* of the exponential instead of its formula.

**Definition (C₀ semigroup).** A family of bounded operators $T(t)$, $t \ge 0$, with
$$T(0) = 1, \qquad T(s+t) = T(s)\,T(t), \qquad T(t)x \to x \text{ as } t \to 0 \text{ for each } x .$$
The last condition is **strong continuity**: it is pointwise in $x$, not in operator norm.
For a quantum evolution, norm continuity would be too much to ask: it holds only for
bounded Hamiltonians.

**Definition (generator).** The generator of $T$ is
$$Ax = \lim_{h\to 0^+} \frac{T(h)x - x}{h},$$
defined on the vectors $x$ where the limit exists. It is the derivative at $t = 0$, so
"$T(t) = e^{tA}$". For a quantum evolution $U(t) = e^{-itH}$ the generator is $A = -iH$.

The standard reference is [Engel and Nagel, 2000] (see the [references](99-references.md)).

## 3. Basic facts about C₀ semigroups

Each of the following is proved in the code:

- **Exponential bound.** There are $M \ge 1$ and $w$ with $\|T(t)\| \le M e^{w t}$. The proof
  uses the uniform boundedness principle: strong continuity gives a bound for each $x$ near
  $t = 0$, which becomes a uniform bound, and the semigroup law propagates it.
- **Continuity everywhere.** $t \mapsto T(t)x$ is continuous at every $t$, not only at $0$.
- **Bounded generators.** For bounded $A$, $e^{tA}$ (the power series) is a C₀ semigroup
  with generator $A$. So the new notion contains the old one.
- **The generator commutes with the evolution.** $T(t)$ preserves the domain of $A$ and
  $AT(t)x = T(t)Ax$: energy is conserved.
- **The generator is densely defined and closed**, as an unbounded operator should be. The
  averages $\tfrac1t\int_0^t T(s)x\,ds$ lie in the domain and tend to $x$ as $t \to 0$, so
  the domain is dense. And $T(h)x - x = \int_0^h T(s)Ax\,ds$ passes to limits, which gives
  closedness.

## 4. Which operators generate a semigroup: Hille–Yosida

Not every operator is a generator. The **Hille–Yosida theorem**
([Hille, 1948]; [Yosida, 1948])
says exactly which ones, in terms of the resolvent.

**Necessary half.** If $A$ generates $T$ with $\|T(t)\| \le Me^{wt}$, then for $\lambda > w$
the operator $\lambda - A$ is a bijection from its domain onto the whole space. Its inverse
is the Laplace transform of the semigroup,
$$R(\lambda)y = \int_0^\infty e^{-\lambda s}\,T(s)y\,ds,$$
the analogue of $\int_0^\infty e^{-\lambda s} e^{as}\,ds = 1/(\lambda - a)$ for numbers. It
satisfies $\|R(\lambda)^n\| \le M/(\lambda - w)^n$ for every $n$. The proof of the power
bound is an induction: $R(\lambda)$ commutes with $T(s)$, so a bound
$\|T(t)z\| \le C e^{wt}$ on the whole orbit of $z$ passes to $R(\lambda)z$ with $C$
divided by $\lambda - w$.

**Sufficient half, for contractions.** If $A$ is densely defined and $\lambda - A$ is
invertible with $\|(\lambda - A)^{-1}\| \le 1/\lambda$ for every $\lambda > 0$, then $A$
generates a C₀ semigroup of contractions ($\|T(t)\| \le 1$).

The proof is Yosida's, and it is a nice idea. The **Yosida approximations**
$A_\lambda = \lambda^2 R(\lambda) - \lambda$ are bounded operators, so $e^{tA_\lambda}$ is an
ordinary power series. As $\lambda \to \infty$, $A_\lambda x \to Ax$ on the domain. Each
$e^{tA_\lambda}$ is a contraction, and the mean value inequality gives
$\|e^{tA_\lambda}x - e^{tA_\mu}x\| \le t\,\|A_\lambda x - A_\mu x\|$, so the exponentials
converge. The limit is the semigroup. Its generator extends $A$, and because $1 - A$ is
already onto, it cannot be any larger.

**Variants.** Rescaling handles **quasi-contractions**: $e^{wt}S(t)$ is again a C₀
semigroup, with generator $B + w$ on the same domain, so if $B$ satisfies the conditions
above, $B + w$ generates a semigroup with $\|T(t)\| \le e^{wt}$. The same proof handles the
general bound $Me^{wt}$ if the resolvent condition is asked for all powers,
$\|R(\lambda)^n\| \le M/\lambda^n$ (Engel and Nagel, Thm. II.3.8). Summing the series of
$e^{t\lambda^2 R(\lambda)}$ term by term gives $\|e^{tA_\lambda}\| \le M$, and the rest
carries the constant $M$ along. This avoids the usual detour through an equivalent norm;
that choice of route is ours.

## 5. Stone's theorem: Hamiltonians and unitary groups

Now the case that matters for quantum mechanics.

**Theorem (Stone, 1932).** Self-adjoint operators $H$
and strongly continuous unitary groups $U(t)$ correspond one to one, through
$U(t) = e^{-itH}$, that is, through "the generator of $U$ is $-iH$".

This is what makes "self-adjoint" the right definition of a Hamiltonian: it is exactly what
is needed for the evolution to exist, be unique, and conserve probability. We prove it in
three pieces.

**The easy half.** If every $T(t)$ is an isometry, then
$\langle Ax, y\rangle + \langle x, Ay\rangle = 0$ on the domain: differentiate
$\langle T(t)x, T(t)y\rangle = \langle x, y\rangle$ at $t = 0$. So $H = iA$ is symmetric.

**The hard half.** If $H$ is self-adjoint, then $-iH$ generates a C₀ semigroup of
unitaries. The proof runs through Hille–Yosida:

1. For purely imaginary $c$, $\|(\lambda - cH)x\| \ge \lambda\|x\|$, because
   $\langle x, Hx\rangle$ is real. So $\lambda - cH$ is injective with closed range ($H$ is
   closed).
2. The range is dense: a vector orthogonal to it would be an eigenvector of
   $H^\dagger = H$ with a non-real eigenvalue, which is impossible.
3. So Hille–Yosida gives contraction semigroups $U$ and $V$ generated by $-iH$ and $iH$.
4. A product rule shows $\tfrac{d}{dt}V(t)U(t)x = 0$, so $V(t)U(t) = 1$, and likewise
   $U(t)V(t) = 1$. An invertible contraction whose inverse is also a contraction preserves
   norms, so each $U(t)$ is unitary.

**The converse.** The generator of a C₀ semigroup of unitaries is $-iH$ with $H$
self-adjoint. The adjoints $U(t)^\dagger$ form another C₀ semigroup, whose generator is
$-A$, so both $1 - A$ and $1 + A$ are onto. Together with the easy half this forces
$(iA)^\dagger = iA$.

The converse is also a convenient way to *build* self-adjoint operators without computing
any adjoint: write down a unitary group, and its generator is automatically self-adjoint.
Chapter 16 uses this trick three times.

## 6. The spectral theorem

In finite dimensions a Hermitian matrix is diagonalized, $H = \sum_a \lambda_a P_a$, and
then any function of it is $f(H) = \sum_a f(\lambda_a) P_a$; the Born rule says that the
energy is $\lambda_a$ with probability $\langle\psi, P_a\psi\rangle$. For an unbounded
self-adjoint $H$ the sum becomes an integral over the spectrum, $H = \int \lambda\,dE(\lambda)$.
Mathlib has the spectral theorem for bounded normal operators, as a continuous functional
calculus. We follow von Neumann's route
([von Neumann, 1930]), which reduces the unbounded case
to a unitary one.

**The Cayley transform.** Set
$$U = (H - i)(H + i)^{-1} = 1 - 2(1 - iH)^{-1},$$
the analogue of the Möbius map $x \mapsto (x - i)/(x + i)$, which sends the real line to
the unit circle minus the point $1$. For $x$ in the domain,
$\|(1 + iH)x\| = \|(1 - iH)x\|$ because $\langle x, Hx\rangle$ is real, so $U$ is an
isometry; it is onto because $1 + iH$ is, so it is **unitary**. The point $1$, the image of
$\infty$, is not an eigenvalue of $U$, the domain of $H$ is the range of $1 - U$, and
$H(1 - U)y = i(1 + U)y$: $U$ determines $H$.

**Functions that vanish at infinity.** For a continuous $f$ on $\mathbb R$ with
$f(\pm\infty) = 0$, move $f$ to the circle: $g(z) = f\big(i(1 + z)/(1 - z)\big)$ and
$g(1) = 0$. As $z \to 1$ along the circle, $i(1 + z)/(1 - z) \to \pm\infty$, so $g$ is
continuous. Mathlib's functional calculus for the unitary $U$ then gives $f(H) := g(U)$. It
is multiplicative and respects adjoints, with $\|f(H)\| \le \sup|f|$, and for
$f(x) = 1/(x + i)$ it gives exactly the resolvent $(H + i)^{-1}$.

**Spectral measures.** For a vector $x$, $f \mapsto \langle x, f(H)x\rangle$ is a positive
linear functional on the compactly supported continuous functions. The
Riesz–Markov–Kakutani theorem, which Mathlib has, turns such a functional into a measure
$\mu_x$ on $\mathbb R$ with
$$\langle x, f(H)x\rangle = \int f\,d\mu_x .$$
For a unit vector, **$\mu_x$ is the probability distribution of the energy in the state
$x$**: this is the spectral theorem in measure form.

**Bounded functions, and the evolution.** The calculus extends to bounded continuous $f$,
such as $e^{-itx}$, which does not vanish at infinity. The trick is to multiply by
$r(x) = (x+i)^{-1}$, which does: $fr$ vanishes at infinity, so $(fr)(H)$ is defined, and we
set $f(H)\,r(H)z := (fr)(H)z$. The range of $r(H)$ is dense and $\|(fr)(H)z\| \le
\sup|f|\,\|r(H)z\|$, so $f(H)$ extends by continuity to a bounded operator with
$\|f(H)\| \le \sup|f|$. With $f(x) = e^{itx}$ this gives a unitary group $e^{itH}$, and a
product rule on the core of vectors $r(H)^2z$ shows that **any** contraction semigroup
generated by $-iH$, in particular Stone's, equals $e^{-itH}$ of the functional calculus.
So the two constructions of the evolution agree, and the group is unique. The construction
is the standard one (Reed and Simon, vol. I, §VIII.3–4); the route through the Cayley
transform and that core is how we chose to formalize it.

**Borel functions and spectral projections.** Last, the calculus extends to bounded
*measurable* $\varphi$, such as the indicator $1_A$ of a set of energies, by polarization
and the uniqueness part of Riesz–Markov–Kakutani. The **spectral projections**
$E(A) = 1_A(H)$ are orthogonal projections with $E(A\cap B) = E(A)E(B)$, $E(\mathbb R) = 1$
and
$$\langle\psi, E(A)\psi\rangle = \mu_\psi(A).$$
That is the **Born rule for an observable with continuous spectrum**: in the state $\psi$,
the energy lies in $A$ with probability $\mu_\psi(A)$. Finally, $H$ itself is
$\int\lambda\,dE(\lambda)$: a vector $x$ is in the domain of $H$ exactly when
$\int\lambda^2\,d\mu_x < \infty$, and then
$$\|Hx\|^2 = \int\lambda^2\,d\mu_x, \qquad \langle x, Hx\rangle = \int\lambda\,d\mu_x ,$$
so the mean energy is the mean of $\mu_x$. The theorem is von Neumann's; the organization
of the proofs is ours.

## 7. Density operators and the trace class

Chapter 7 used density matrices. In infinite dimensions the trace needs care: an infinite
sum may diverge, and it must not depend on the basis.

**Trace of a positive operator.** For a positive operator $\rho$ ($\langle x, \rho x\rangle
\ge 0$) and a Hilbert basis $(e_i)$, set
$\operatorname{tr}\rho = \sum_i \langle e_i, \rho e_i\rangle \in [0, \infty]$. It does not
depend on the basis: write $\langle e_i, \rho e_i\rangle = \|\sqrt\rho\, e_i\|^2$ and expand
with Parseval in a second basis $(f_j)$,
$$\sum_i \|\sqrt\rho\, e_i\|^2 = \sum_i \sum_j |\langle f_j, \sqrt\rho\, e_i\rangle|^2
= \sum_j \sum_i |\langle e_i, \sqrt\rho\, f_j\rangle|^2 = \sum_j \|\sqrt\rho\, f_j\|^2.$$
Swapping the two sums is allowed because all terms are nonnegative.

**Density operators.** A **density operator** is a positive operator of trace one, as in
von Neumann's formulation. Two facts follow: the **Born rule** holds in any basis (the
numbers $\langle e_i, \rho e_i\rangle$ are probabilities), and **channels** preserve
density operators. This covers unitary channels $\rho \mapsto U\rho U^\dagger$ and Kraus
channels $\rho \mapsto \sum_k K_k \rho K_k^\dagger$ with $\sum_k K_k^\dagger K_k = 1$
([Kraus, 1971](https://doi.org/10.1016/0003-4916(71)90108-4)), with finitely or countably
many Kraus operators.

**Trace class.** For operators that are not positive we take as **trace class** the complex
span of the positive operators with finite trace (this choice of definition is ours). For
such $T$, $\sum_i \langle e_i, Te_i\rangle$ converges in every basis to the same number:
it holds for each positive generator and passes to linear combinations. The textbook
definition (Reed and Simon, vol. I, §VI.6) asks instead that
$\operatorname{tr}|T| < \infty$, with $|T| = \sqrt{T^\dagger T}$, and we prove that the two
definitions agree. The proof builds the **polar decomposition** $T = V|T|$, the operator
analogue of $z = e^{i\theta}|z|$: since $\||T|x\| = \|Tx\|$, the map $|T|x \mapsto Tx$
extends to an isometry $V$ on the closure of the range of $|T|$.

**Trace norm and duality.** The **trace norm** $\|T\|_1 = \operatorname{tr}|T|$ is a norm,
the trace class is complete in it, and $|\operatorname{tr}T| \le \|T\|_1$. For a bounded
$A$, $\|AT\|_1 \le \|A\|\,\|T\|_1$, so the **expectation value** $\operatorname{tr}(A\rho)$
of a bounded observable in a density operator is defined, and
$|\operatorname{tr}(A\rho)| \le \|A\|$. Conversely, every linear functional $\varphi$ with
$|\varphi(T)| \le C\|T\|_1$ is $\varphi(T) = \operatorname{tr}(AT)$ for a unique bounded $A$
with $\|A\| \le C$ (Reed and Simon, vol. I, Thm. VI.26). Thus the continuous
complex dual of the trace class identifies with the bounded operators.
On the convex set of density operators, bounded self-adjoint operators
give real affine expectation values. Unbounded observables require
additional domain conditions.

## 8. Summary

- Time evolution with an unbounded Hamiltonian is a strongly continuous unitary group.
- Stone: those groups are the same thing as self-adjoint Hamiltonians.
- Spectral theorem: a self-adjoint $H$ has a spectral measure $\mu_\psi$ in each state,
  the probability distribution of the energy, and $e^{-itH}$ is a function of $H$.
- Density operators, trace class and Kraus channels work as in finite dimensions, once the
  trace is defined with care.

## In Lean

C₀ semigroups are the structure `StronglyContSemigroup`, with fields for $T(0) = 1$, the
semigroup law and strong continuity at $0$. The generator is a `LinearPMap`.

| Result | Lean |
|---|---|
| exponential bound | `StronglyContSemigroup.exists_norm_le_exp` |
| continuity at every $t$ | `StronglyContSemigroup.continuous_apply` |
| bounded generators | `StronglyContSemigroup.ofBounded_generator` |
| generator commutes with $T(t)$ | `StronglyContSemigroup.generator_apply_map` |
| dense domain, closed generator | `dense_generator_domain`, `isClosed_generator` |
| Hille–Yosida, necessary half | `bijective_sub_generator`, `norm_resolvent_le`, `norm_resolvent_iterate_le` |
| Hille–Yosida, sufficient half | `StronglyContSemigroup.exists_generator_eq`, `exists_generator_eq_add`, `generator_expShift` |
| Stone, easy half | `inner_generator_add_inner_generator` |
| Stone, hard half | `StronglyContSemigroup.exists_unitary_of_isSelfAdjoint` |
| Stone, converse | `StronglyContSemigroup.exists_isSelfAdjoint_of_unitary` |
| Cayley transform | `IsSelfAdjoint.cayley_mem_unitary`, `eq_zero_of_cayley_apply_eq`, `cayley_inverse` |
| calculus for $C_0$ functions | `IsSelfAdjoint.fc`, `fc_resolvent_spec`, `norm_fc_le` |
| spectral measures | `IsSelfAdjoint.spectralMeasure`, `inner_fc_eq_integral` |
| bounded calculus, evolution | `IsSelfAdjoint.fb`, `expGroup`, `eq_fb_expI_of_generator` |
| Borel calculus, projections | `IsSelfAdjoint.borel`, `spectralProj` |
| $H = \int\lambda\,dE$ | `mem_domain_of_integrable`, `norm_map_sq_eq_integral`, `inner_map_eq_integral` |
| trace independent of basis | `ContinuousLinearMap.traceIn_eq` |
| density operators, Born rule | `IsDensityOperator`, `IsDensityOperator.hasSum_re_inner` |
| channels | `IsDensityOperator.conj_unitary`, `kraus`, `kraus_hasSum` |
| trace class | `traceClass`, `hasSum_trace`, `traceLM`, `mem_traceClass_iff`, `polarV` |
| trace norm, completeness, duality | `traceNorm`, `exists_tendsto_traceNorm`, `exists_eq_trace_mul` |
| expectation values | `mul_mem_traceClass`, `IsDensityOperator.norm_trace_mul_le` |

## Exercises

1. (Paper) Show that on $\ell^2$ the operator $(Hx)_n = n\,x_n$ is unbounded. What is its
   natural domain? Show that $U(t)x = (e^{-itn}x_n)_n$ is a strongly continuous unitary
   group that is *not* continuous in operator norm.
2. (Paper) For a bounded $A$, check that $e^{tA}$ is a C₀ semigroup with generator $A$.
3. (Paper) Compute $\int_0^\infty e^{-\lambda s}e^{as}\,ds$ for $\lambda > a$, and compare
   with the resolvent formula.
4. (Paper) Prove the easy half of Stone's theorem: differentiate
   $\langle U(t)x, U(t)y\rangle$ at $t = 0$.
5. (Paper) For a Hermitian matrix with eigenvalues $\lambda_a$ and eigenvectors $v_a$, what
   is the spectral measure $\mu_\psi$? Check that it is a sum of point masses with weights
   given by the Born rule.
6. (Paper) Show that the Möbius map $x \mapsto (x - i)/(x + i)$ sends $\mathbb R$ to the unit
   circle minus $\{1\}$, and find its inverse.
7. (To think about) Why must the definition of the trace check basis independence, if in
   finite dimensions it was automatic?
