# 16. Continuous configurations, the oscillator and the full hydrogen spectrum

> Code: `IndivisibleStochasticMechanics/Stochastic/Kernel.lean`,
> `IndivisibleStochasticMechanics/Quantum/BornKernel.lean`,
> `IndivisibleStochasticMechanics/Quantum/ContinuumBorn.lean`,
> `IndivisibleStochasticMechanics/Quantum/SharpLimit.lean`,
> `IndivisibleStochasticMechanics/Examples/Oscillator.lean`,
> `IndivisibleStochasticMechanics/Examples/OscillatorPosition.lean`,
> `IndivisibleStochasticMechanics/Examples/Hydrogen.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenGroundState.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenSpectrum.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenContinuum.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenResidual.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenVirial.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenNegative.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenSturmians.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenForms.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenWeights.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenTriangular.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenNormalization.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenCompleteness.lean`, and in
> `ForMathlib/Analysis/`: `PointSpectrum`, `HermiteBasis`, `KatoRellich`,
> `MultiplicationOperator`, `FreeHamiltonian`, `FourierIntegrable` and `SchrodingerOperator`

## The physical idea

Real particles live in $\mathbb R^3$, not on a finite set of sites. This chapter extends the
stochastic-quantum dictionary to configuration spaces that are infinite, and applies it to
the two systems every quantum mechanics course solves: the harmonic oscillator and the
hydrogen atom. It has three parts:

1. **Stochastic processes on a continuum**: Barandes' definitions, with matrices replaced
   by Markov kernels.
2. **The Born rule on infinite spaces**: from a unitary evolution to transition
   probabilities, first for countably many configurations and then on a continuum, where a
   genuinely new obstacle appears.
3. **The examples**: the oscillator and hydrogen, with their Hamiltonians built as
   self-adjoint operators using the tools of chapter 15.

## 1. Processes on a continuum

When there are infinitely many configurations, a transition matrix $\Gamma_{ij}$ no longer
makes sense: the probability of landing on one exact point is usually zero. We assign
probabilities to *regions* instead.

**Definition (Markov kernel).** A Markov kernel $\Gamma$ assigns to each starting
configuration $x$ a probability measure $\Gamma(x)$; the number $\Gamma(x)(A)$ is the
probability of ending in the region $A$ having started at $x$.

It is the continuous version of a column of a stochastic matrix: nonnegative, and with total
mass one. Matrix multiplication becomes **composition of kernels**, "go to $y$ with
$\Gamma$, then to $A$ with $\Delta$, and add over $y$":

$$(\Delta \circ \Gamma)(x)(A) = \int \Delta(y)(A)\; \Gamma(x)(dy).$$

Mathlib has all of this (`ProbabilityTheory.Kernel`, with composition `∘ₖ`). Barandes'
definitions ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) then carry over word for
word:

- a **kernel process** is a family of Markov kernels $\Gamma(t)$ for $t \ge 0$ with
  $\Gamma(0) = \mathrm{id}$, the kernel that stays put;
- $t'$ is a **division event** if $\Gamma(t) = \Delta(t) \circ \Gamma(t')$ for some Markov
  kernels $\Delta(t)$, for all $t \ge t'$.

Is this the right generalization? A test: on a finite space it should say nothing new.
Every finite process gives a kernel process, whose kernel puts mass $\Gamma_{ij}$ on the
point $i$ when starting from $j$.

**Theorem.** *On a finite space, $t'$ is a division event of the kernel process exactly when
it is one of the matrix process.*

The proof is a dictionary. On a finite space, composing kernels is multiplying their
matrices, $(\eta \circ \kappa)(j)(\{i\}) = \sum_k \eta(k)(\{i\})\,\kappa(j)(\{k\})$, and
Markov kernels correspond to stochastic matrices. So everything proved for finite
processes, the indivisibility of the qubit for instance, holds unchanged for their kernel
versions.

The simplest continuous example is uniform motion on the line: $x \mapsto x + vt$, a
deterministic kernel. It is divisible, with $\Delta(t)$ the translation by $v(t - t')$.

## 2. The Born rule on infinite spaces

### Countably many configurations

With a Hilbert basis $(e_i)$ indexed by the configurations, Barandes' correspondence
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) reads the transition probabilities
off a unitary evolution exactly as in chapter 5:

$$\Gamma_{ij}(t) = |\langle e_i, U(t) e_j\rangle|^2.$$

The configurations may now be countably infinite (energy levels, lattice sites). For a
unitary $V$, Parseval gives $\sum_i |\langle e_i, V e_j\rangle|^2 = \|V e_j\|^2 = 1$ and
$\sum_j |\langle e_i, V e_j\rangle|^2 = \|V^\dagger e_i\|^2 = 1$, so the infinite matrix is
doubly stochastic. A unitary evolution with $U(0) = 1$, for example the one Stone's theorem
gives from a self-adjoint Hamiltonian (chapter 15), then defines a generalized stochastic
process.

### A continuum: the obstacle

On a continuum such as $\mathbb R$ the formula does not carry over directly. We would want
a kernel $\Theta(x,y)$, "the amplitude to go from $y$ to $x$", with $|\Theta(x,y)|^2$ a
probability density in $x$. But $\Theta(\cdot, y)$ is formally $U\delta_y$, and the
position state $\delta_y$ is not in $L^2$ (chapter 15, section 1), so the normalization
$\int|\Theta(x,y)|^2dx = 1$ cannot hold exactly. For the Fourier transform, for instance,
$|\Theta|^2$ is constant, and its integral over $x$ is infinite.

### Localized Born kernels

What does work is to replace the exact point $y$ by a state localized near it. For a
unitary $V$ on $L^2(X,\mu)$ and a continuous family of unit vectors $\varphi_y$ concentrated
near $y$ (for example, narrow Gaussians centred at $y$), the **localized Born kernel** is

$$\Gamma(A \mid y) = \int_A |(V\varphi_y)(x)|^2\,d\mu(x):$$

"prepare the system near $y$, evolve, and ask for the probability of finding it in $A$".

**Theorem.** *The localized Born kernel is a Markov kernel.* On a countable space with exact
point states $\varphi_y = \delta_y$ it gives back the Born weights above. On a space without
atoms, such as $\mathbb R$ with Lebesgue measure, it puts no mass on any single point, so it
is **never** the identity kernel.

So at $t = 0$ the process starts from the spread $|\varphi_y|^2\,d\mu$ rather than from $y$
itself. This formulation, and the obstruction, are ours.

### No sharp limit

Could we at least take a limit, letting the localized states shrink to points? For the free
particle $H_0 = -\tfrac12\frac{d^2}{dx^2}$ the answer is no. Take the Gaussian state
$\varphi_\beta \propto e^{-\pi\beta x^2}$ centred at $0$, of width $1/\sqrt{4\pi\beta}$, and
let $\beta \to \infty$. In Fourier space the free evolution multiplies by the phase
$e^{-2\pi^2 i t\xi^2}$, and the Fourier transform of a Gaussian is a Gaussian, so the evolved
state is again a Gaussian: with $B = 1/\beta + 2\pi i t$,

$$e^{-itH_0}\,e^{-\pi\beta x^2} = \beta^{-1/2}B^{-1/2}\,e^{-\pi x^2/B}.$$

Since $|B| \ge 2\pi t$ and $\operatorname{Re}(1/B) > 0$, the normalized density is at most
$1/(\pi t\sqrt{2\beta})$ everywhere. So the probability of finding the particle in a set $A$
of finite length is at most $|A|/(\pi t\sqrt{2\beta})$, which tends to $0$.

**Theorem (no sharp limit).** *For the free particle at any time $t > 0$, the Born
probabilities $\Gamma_\beta(t)(A \mid 0)$ of every set of finite length tend to $0$ as the
initial Gaussian sharpens.*

Each $\Gamma_\beta(t)(\cdot\mid 0)$ is a probability measure, yet every bounded set loses all
its mass: the probability escapes to infinity, and no Markov kernel is the limit. A sharper
initial position means a broader momentum distribution, hence faster spreading: the
uncertainty principle at work. So on a continuum the localized states cannot be removed. The
free spreading of Gaussian packets is textbook; its use as a no-go for the sharp limit of
localized Born kernels is ours. To pass between the $L^2$ Fourier transform and the Fourier
integral we prove that they agree on $L^1 \cap L^2$ (Mathlib had this for Schwartz functions
only).

## 3. The harmonic oscillator

### In the number basis

In the number representation, the oscillator lives on a Hilbert space with a Hilbert basis
$(e_n)_{n\ge 0}$ of number states, and $H e_n = \omega(n + \tfrac12) e_n$. $H$ is unbounded,
so we have to say on which domain it is self-adjoint. We avoid computing its adjoint by
using the converse of Stone's theorem (chapter 15, section 5). The diagonal unitaries
$e^{-itH} e_n = e^{-it\omega(n+1/2)} e_n$ form a strongly continuous unitary group: strong
continuity is dominated convergence for $\sum_n |e^{-it\lambda_n} - 1|^2|x_n|^2$. Stone's
converse then provides the self-adjoint generator, and each $e_n$ is in its domain with the
right eigenvalue. The same construction works for any real sequence $\lambda_n$, that is, for
any Hamiltonian with pure point spectrum.

For indivisible stochastic mechanics, two facts:

- In the energy basis the Born process is trivial, $\Gamma(t) = \mathbb 1$: stationary
  states never jump (compare exercise 4 of chapter 5).
- After one period $T = 2\pi/\omega$ the evolution is $e^{-iTH} = -1$, since
  $e^{-i\pi(2n+1)} = -1$. The global sign drops out of $|\langle e_i, U e_j\rangle|^2$, so
  in **every** countable configuration basis the oscillator's process is periodic,
  $\Gamma(t + T) = \Gamma(t)$, and $\Gamma(T)$ is the identity.

These two observations are elementary consequences of the spectrum.

### In position space

In position space the configurations are the points $x \in \mathbb R$ and the Hilbert space
is $L^2(\mathbb R)$. We measure lengths in units of the oscillator length
$\sqrt{\hbar/m\omega}$. The construction above needs only a Hilbert basis, and the
**Hermite functions** are one. We obtain them by Gram–Schmidt from $x^n e^{-x^2/2}$.

Their completeness is classical (see e.g. Reed and Simon, vol. I, ch. V), and the formal
proof follows the usual argument. Suppose $F \in L^2$ is orthogonal to every
$x^n e^{-x^2/2}$. Expand $e^{ixt}$ in its power series; the bound
$e^{-x^2/2 + |t||x|}|F(x)|$ is integrable, so the series can be integrated term by term,
and the Fourier transform of $e^{-x^2/2}F$ vanishes. Fourier uniqueness then gives $F = 0$.
We deduce Fourier uniqueness from Mathlib's uniqueness of characteristic functions of
finite measures, applied to the positive and negative parts. So there is a self-adjoint $H$
on $L^2(\mathbb R)$ with $H h_n = \omega(n+\tfrac12) h_n$.

**The oscillator as a process on the line.** With localized Born kernels, the oscillator
gets a genuine stochastic process on the continuum. For every continuous family of unit
states $\varphi_y$,
$$\Gamma(t)(A \mid y) = \int_A |(e^{-itH}\varphi_y)(x)|^2\,dx$$
is a Markov kernel at every time. It is periodic with the classical period,
$\Gamma(t + 2\pi/\omega) = \Gamma(t)$, because a global sign does not change Born
probabilities. Unlike the countable case, after one period the process is back at
$\Gamma(0)$, which is *not* the identity: it returns to the initial spread of the localized
states, never to exact positions. These continuum statements are original to this project.

### It is the differential operator

So far $H$ is defined by its spectrum. It is also the familiar differential operator: the
Hermite functions are eigenfunctions of $-\tfrac12 \tfrac{d^2}{dx^2} + \tfrac12 x^2$. The
proof needs no explicit formula for the Hermite polynomials:

1. On $g = p(x)e^{-x^2/2}$ the operator acts on the polynomial as
   $p \mapsto \tfrac12(-p'' + 2xp' + p)$.
2. That polynomial operator is symmetric for the Gaussian inner product
   $\langle p, q\rangle = \int \bar p\,q\,e^{-x^2}dx$, a consequence of the moment
   recursion $2M_{k+2} = (k+1)M_k$ for $M_k = \int x^k e^{-x^2}dx$, itself an integration
   by parts.
3. It does not raise degrees. So for the $n$-th Gram–Schmidt polynomial $q$, the
   difference $\tfrac12(-q'' + 2xq' + q) - (n+\tfrac12)q$ has degree $< n$ and is orthogonal
   to everything of degree $< n$, hence zero.

It follows that every $p(x)e^{-x^2/2}$ is in the domain of $H$ and
$Hg = \omega(-\tfrac12 g'' + \tfrac12 x^2 g)$ there. These functions also form a **core**
(chapter 15, section 1): every $x$ in the domain is the limit of its truncations
$\sum_{n \le N}\langle h_n, x\rangle h_n$, and their images converge to $Hx$. So $H$ is
exactly the closure of the differential operator on them.

## 4. The hydrogen atom

In atomic units the hydrogen-like Hamiltonian is
$$H = -\tfrac12\Delta - \frac{\kappa}{r} \qquad\text{on } L^2(\mathbb R^3),$$
with $\kappa = Z$ the nuclear charge and $\Delta$ the Laplacian. Kato proved it
self-adjoint ([Kato, 1951](https://doi.org/10.1090/S0002-9947-1951-0041010-X)). Unlike the
oscillator, we do not know its full spectrum in advance, so we cannot build it from a basis.
We need three ingredients:

1. a theorem that says when a **sum** of a self-adjoint operator and a perturbation is still
   self-adjoint (Kato–Rellich);
2. the free Hamiltonian $-\tfrac12\Delta$ as a self-adjoint operator;
3. a bound showing that $1/r$ is a small enough perturbation of it.

### Kato–Rellich

The sum of two unbounded operators need not be self-adjoint, even if each one is: the
domains may barely overlap. Kato's theorem (Reed and Simon, vol. II, Thm. X.12) settles the
standard case.

**Theorem (Kato–Rellich).** Let $A$ be self-adjoint and $B$ symmetric with
$\operatorname{dom} A \subseteq \operatorname{dom} B$, and suppose
$$\|Bx\| \le a\|Ax\| + b\|x\| \qquad\text{with } a < 1 .$$
Then $A + B$ is self-adjoint on $\operatorname{dom} A$.

In words: a perturbation that is "smaller than $A$", up to a bounded error, does not spoil
self-adjointness. The proof uses the basic criterion: a densely defined symmetric $T$ is
self-adjoint once $\mu \mp iT$ are onto for some $\mu > 0$ (Reed and Simon, vol. I,
Thm. VIII.3). For large $\mu$, the operator $K = cB(\mu - cA)^{-1}$ ($c = \pm i$) has norm
at most $a + b/\mu < 1$, so $\mu - c(A + B) = (1 - K)(\mu - cA)$ is onto, and $1 - K$ is
inverted by the Neumann series $\sum_k K^k$.

### The free Hamiltonian $-\tfrac12\Delta$

The textbook route (Reed and Simon, vol. I, §VIII.3 and vol. II, §IX.7) is that **in Fourier
space the Laplacian is a multiplication operator**: $\widehat{\Delta\psi}(\xi) = -(2\pi)^2
\|\xi\|^2\hat\psi(\xi)$, with the convention $\hat\psi(\xi) = \int e^{-2\pi i\langle
x,\xi\rangle}\psi(x)\,dx$. So we need two facts.

**Multiplication operators are self-adjoint.** For a real measurable $f$, multiplication by
$f$ on $\{\psi : f\psi \in L^2\}$ is self-adjoint. Again we never compute an adjoint: the
phases $e^{-itf}$ form a strongly continuous unitary group, so by the converse of Stone's
theorem, $i$ times its generator is self-adjoint. It remains to identify the generator.
If $f\psi \in L^2$, dominated convergence with $|e^{-i\theta} - 1| \le |\theta|$ gives
$A\psi = -if\psi$. Conversely, on the domain the difference quotients converge in $L^2$;
a subsequence then converges almost everywhere, and its pointwise limit is $-if\psi$, so
$f\psi \in L^2$.

**Fourier transform.** Mathlib provides the Fourier–Plancherel transform as a unitary on
$L^2(\mathbb R^3)$, and the identity $\Delta = -(2\pi)^2\,\mathcal F^{-1}\|\xi\|^2\mathcal F$
on **Schwartz functions**: smooth functions that, with all their derivatives, decay faster
than any power of $1/|x|$. Gaussians are the typical example.

Putting these together, $-\tfrac12\Delta$ has symbol $2\pi^2\|\xi\|^2$, the free evolution
is the phase group of this symbol conjugated by $\mathcal F$, and Stone's theorem yields a
self-adjoint $H_0$ such that:

- its domain is exactly $\{\psi : \|\xi\|^2\hat\psi \in L^2\}$ (the Sobolev space $H^2$, the
  functions with two derivatives in $L^2$);
- it acts as $\widehat{H_0\psi} = 2\pi^2\|\xi\|^2\hat\psi$;
- it equals $-\tfrac12\Delta$ on every Schwartz function.

### Adding the Coulomb potential

We follow Reed and Simon (vol. II, Thm. X.15), which is more general than hydrogen: **in
dimension at most three, $H_0 + W$ is self-adjoint on the domain of $H_0$ for every real
potential $W = W_1 + W_2$ with $W_1 \in L^2$ and $W_2$ bounded.** The proof has four steps.

1. **Functions in the domain of $H_0$ are bounded.** If $\hat\psi$ and
   $\|\xi\|^2\hat\psi$ are in $L^2$, then $\hat\psi \in L^1$, by Cauchy–Schwarz against
   $(\gamma + 2\pi^2\|\xi\|^2)^{-1}$. This weight is in $L^2$ exactly because the dimension
   is at most three. An integrable Fourier transform gives a bounded function,
   $|\psi(x)| \le \|\hat\psi\|_1$. (For this we prove that on $L^1 \cap L^2$ Mathlib's $L^2$
   inverse transform is the Fourier integral.) Together:
   $\|\psi\|_\infty \le c_\gamma(\gamma\|\psi\| + \|H_0\psi\|)$, with
   $c_\gamma = \|(\gamma + 2\pi^2\|\xi\|^2)^{-1}\|_2$.
2. **The constant can be made small.** $c_\gamma \to 0$ as $\gamma \to \infty$, by
   dominated convergence.
3. **The bound.** $\|W\psi\| \le \|W_1\|_2\|\psi\|_\infty + \sup|W_2|\,\|\psi\|
   \le a\|H_0\psi\| + b\|\psi\|$ with $a = c_\gamma\|W_1\|_2 < \tfrac12$ for large $\gamma$.
4. **Conclusion.** Multiplication by $W$ is self-adjoint, hence symmetric, so Kato–Rellich
   applies.

For hydrogen, $1/r$ splits into its part inside the unit ball, which is in
$L^2(\mathbb R^3)$ because $\int_{r<1} r^{-2}\,d^3x = 4\pi < \infty$, and its part outside,
which is bounded by $1$.

The Schwartz functions are a core for $H_0$, and the same bound makes them a core for
$H_0 + W$ too: every state in the domain is a limit of smooth, rapidly decaying states whose
energies converge. (To approximate $\psi$, approximate $(1 + \|\xi\|^2)\hat\psi \in L^2$ by
Schwartz functions $v_n$, and take the inverse transform of $(1 + \|\xi\|^2)^{-1}v_n$.)

**What this gives indivisible stochastic mechanics.** By Stone's theorem, $H$ generates a
unitary evolution $U(t)$. So for any normalized states $\varphi_y$ localized near each
$y \in \mathbb R^3$, the localized Born process of hydrogen is a Markov kernel on
$\mathbb R^3$ at every time. This connection is ours, built on Barandes' Born-rule
dictionary.

### The ground state

For $\kappa > 0$, $e^{-\kappa r}$ is in the domain of $H$, and
$$He^{-\kappa r} = -\tfrac{\kappa^2}{2}\,e^{-\kappa r}.$$
This is the familiar ground-state energy $-Z^2/2$ hartree of hydrogen-like atoms. Physics
books (e.g. Griffiths and Schroeter, §4.2) obtain it by applying the radial Laplacian to
$e^{-\kappa r}$. The difficulty in a rigorous proof is that $e^{-\kappa r}$ is not smooth at
the origin, exactly where $1/r$ is singular. The proof has four steps.

1. **Smooth it.** Replace $e^{-\kappa r}$ by $g_\varepsilon = e^{-\kappa\sqrt{r^2+\varepsilon^2}}$,
   which is smooth. Integrating by parts twice against a Schwartz function $\chi$ gives
   $\int g_\varepsilon\,\Delta\chi = \int(\Delta g_\varepsilon)\,\chi$.
2. **Let $\varepsilon \to 0$.** The bound $|\Delta g_\varepsilon| \le \kappa^2 + (d+1)\kappa/r$
   holds uniformly in $\varepsilon$, and $\chi/r$ is integrable in dimension $d \ge 2$. So
   dominated convergence gives
   $\int e^{-\kappa r}\Delta\chi = \int e^{-\kappa r}(\kappa^2 - (d-1)\kappa/r)\,\chi$. In
   $\mathbb R^3$ the term $2\kappa/r$ cancels the Coulomb term exactly.
3. **The eigenvalue equation in weak form.** Hence
   $\langle e^{-\kappa r}, H\varphi\rangle = -\tfrac{\kappa^2}{2}\langle e^{-\kappa r},
   \varphi\rangle$ for every Schwartz $\varphi$. Because Schwartz functions are a core, it
   holds for every $\varphi$ in the domain.
4. **Self-adjointness.** That makes $e^{-\kappa r}$ a vector in the domain of
   $H^\dagger = H$, with $He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$.

Step 4 is where self-adjointness, rather than mere symmetry, pays off: an equation that
holds "against every test function" becomes an equation in the domain.

### The Bohr levels

For every $n \ge 1$, the function $\psi_n = e^{-\kappa r/n}(x + iy)^{n-1}$ is in the domain
of $H$, and
$$H\psi_n = -\frac{\kappa^2}{2n^2}\,\psi_n.$$
These are the Bohr energies $-Z^2/2n^2$ hartree. $\psi_n$ is the textbook eigenfunction with
$l = m = n - 1$ (Griffiths and Schroeter, §4.2). We do not redo the smoothing. Two remarks
reduce it to the ground state.

1. **$z = x + iy$ is harmonic, and so are its powers**, because $\partial_x z = 1$,
   $\partial_y z = i$ and $1 + i^2 = 0$. So for a Schwartz $\chi$,
   $\Delta(z^l\chi) = z^l\Delta\chi + 2l\,z^{l-1}(\partial_x + i\partial_y)\chi$.
2. **One integration by parts against $e^{-\kappa r}$**,
   $\int e^{-\kappa r}\,\partial_v\chi = \int \kappa e^{-\kappa r}\,\frac{x\cdot v}{r}\,\chi$,
   proved by the same smoothing as step 1 above. Since $\partial_x + i\partial_y$ kills $z$,
   it turns the cross term into $\kappa\int e^{-\kappa r}z^l\chi/r$.

Applying the ground-state identity to the Schwartz function $z^l\chi$ then gives
$$\int e^{-\kappa r}z^l\,\Delta\chi = \int e^{-\kappa r}\Big(\kappa^2 -
\frac{2\kappa(l+1)}{r}\Big)z^l\chi.$$
With $\kappa/n$ in place of $\kappa$ and $l = n - 1$, the term $2\kappa/r$ cancels the
Coulomb term again, and $-\kappa^2/2n^2$ is left. Steps 3 and 4 then go through unchanged.

### The bottom of the spectrum

**Theorem.** *$H \ge -\kappa^2/2$: $\operatorname{Re}\langle\psi, H\psi\rangle \ge
-\tfrac{\kappa^2}{2}\|\psi\|^2$ for every $\psi$ in the domain.* With the ground state, this
makes $-\kappa^2/2$ the lowest energy.

The proof completes a square. For a Schwartz $\varphi$,
$$\langle\varphi, H\varphi\rangle + \frac{\kappa^2}{2}\|\varphi\|^2 =
\frac12\int\sum_i\Big|\partial_i\varphi + \kappa\,\frac{x_i}{r}\,\varphi\Big|^2 \ge 0.$$
Expanding the square, the cross term is $\kappa\sum_i\int\frac{x_i}{r}\,\partial_i|\varphi|^2$,
and it equals $-2\kappa\int|\varphi|^2/r$ because $\Delta r = 2/r$. We need that identity only
weakly, $\sum_i\int\frac{x_i}{r}\partial_i\chi = -2\int\chi/r$, and we get it from the
ground-state identities for free: they hold for every $\kappa > 0$, and dividing by $\kappa$
and letting $\kappa \to 0$ gives it. The field $-\kappa x/r$ is
$\nabla\log e^{-\kappa r}$, so this is the ground-state substitution, a standard trick in
physics; the formalization is ours. The inequality passes from Schwartz functions to the
whole domain because they are a core.

### The continuous spectrum

**Theorem.** *Every $E \ge 0$ is an approximate eigenvalue of $H$: for every
$\varepsilon > 0$ there is a unit vector $\psi$ in the domain with
$\|H\psi - E\psi\| < \varepsilon$.* So $[0,\infty)$ is in the spectrum: if $H - E$ had a
bounded inverse $R$, then $1 = \|\psi\| \le \|R\|\,\|(H - E)\psi\| < \|R\|\varepsilon$ for
every $\varepsilon$, which is impossible. This is Weyl's criterion (Weyl 1910; Reed and
Simon I, Thm. VII.12).

The states are the usual ones: a plane wave $e^{ikx}$ with $k = \sqrt{2E}$, under an envelope
spread over a region of size $L$. Physically they describe an electron that is not bound,
moving with energy $E$ far from the nucleus. We take a fixed smooth bump $\beta$ supported in
the unit ball around $(2,0,0)$ and set $\psi_L \propto e^{ikx}\beta(x/L)$. Two estimates
give $\|H\psi_L - E\psi_L\| = O(1/L)$:

1. **The free part.** $-\tfrac12\Delta(e^{ikx}u) - \tfrac{k^2}{2}e^{ikx}u =
   e^{ikx}\big(-\tfrac12\Delta u - ik\,\partial_x u\big)$. Spreading by $L$ divides
   $\|\Delta u\|$ by $L^2$ and $\|\partial_x u\|$ by $L$, relative to $\|u\|$.
2. **The Coulomb part.** $\beta(x/L)$ vanishes on the ball of radius $L$, so
   $\|(\kappa/r)\psi_L\| \le (|\kappa|/L)\,\|\psi_L\|$.

Pushing the bump away from the nucleus as it spreads avoids any estimate of $1/r^2$ near the
origin. The construction is standard; the formalization is ours.

Could you do the same for $E<-\kappa^2/2$? For any unit vector in the domain,
Cauchy–Schwarz and the lower bound give

$$\|(H-E)\psi\|\ge\operatorname{Re}\langle\psi,(H-E)\psi\rangle
\ge-\kappa^2/2-E>0.$$

The error cannot tend to zero. `ISM.Hydrogen.exists_hydrogen_residual_bound`
formalizes this estimate. Between the ground energy and zero the bound stops
excluding energies. That region requires another argument.

## 5. Are there other energies?

Assume $\kappa>0$ and ignore spin, in the units of this chapter. We have
constructed one state per level and arbitrarily accurate approximate states
at every nonnegative energy. Could another line lie **between** two Bohr
levels? How many independent states give the **same** energy?

The answer for the Coulomb Hamiltonian is

$$\boxed{\sigma(H)=
\left\{-\frac{\kappa^2}{2n^2}:n=1,2,\ldots\right\}\cup[0,\infty)}.$$

Each negative level has spatial multiplicity $n^2$. Zero belongs to the
continuous spectrum. Self-adjointness makes the spectrum real. For real
energies a bijective $H-E$ has bounded inverse by the closed graph theorem.
**Lean verifies the full spectrum and the spatial multiplicities.**
We first give the argument using spherical harmonics. Then we construct
the Sturmians in Cartesian coordinates as in the formal proof.

### The ionization threshold

Let $H\psi=E\psi$ for a nonzero normalizable state. Write $H=T-W$, with
$T=-\Delta/2$ and positive $W=\kappa/r$. Following the dilation argument
in [Teschl's virial theorem, Theorem 10.3](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=235),
compare $\psi$ with $D_s\psi(x)=\psi(sx)$ for $s>1$. Kinetic energy scales
with $s^2$ and the Coulomb term with $s$. Move the derivatives onto a test
function and use self-adjointness. Pairing with $\psi$ gives

$$E\langle D_s\psi,\psi\rangle =
s^2E\langle D_s\psi,\psi\rangle+
(s^2-s)\langle D_s W\psi,\psi\rangle.$$

Divide by $s-1$ before taking $s\downarrow1$. Dilations converge strongly
to the identity on $L^2$. It suffices to prove this on Schwartz functions
and use $\|D_s\|=s^{-3/2}\le1$. We get

$$2E\|\psi\|^2=-\int_{\mathbb R^3}\frac{\kappa}{r}|\psi(x)|^2\,d^3x<0.$$

This excludes $E=0$ too. For $E\ge0$, $H-E$ is injective with dense range
because the orthogonal complement of the range is the kernel of the adjoint.
If it were onto, its inverse would be symmetric on the entire space, hence
bounded. Our unit vectors with arbitrarily small residual rule that out.
This is the operator criterion for continuous spectrum. The proof does not
classify the spectral measure.

### Why only isolated levels occur below zero

Imagine normalized states $\psi_j$ with $(H-E)\psi_j\to0$ and $E<0$.
If $E$ is not an eigenvalue, $H-E$ has dense range. Then
$\langle (H-E)u,\psi_j\rangle\to0$ for every $u$ in the domain. By density,
$\psi_j$ converges weakly to zero. Here is why this is impossible.

1. The pairs $(\psi_j,H\psi_j)$ are bounded and converge weakly to zero in
   the graph of the operator, since $H\psi_j=E\psi_j+o(1)$.
2. The Fourier condition on the domain gives each state a bounded continuous
   representative. The map from the graph to these representatives is
   continuous by the closed graph theorem. A uniform limit must agree almost
   everywhere with the $L^2$ limit. Thus point evaluation is a continuous
   functional on the graph. The representatives converge pointwise to zero
   with a uniform bound.
3. On any ball, $\kappa/r$ is integrable. By dominated convergence the
   contribution of that ball to $\langle W\rangle$ tends to zero. Outside
   the ball of radius $\kappa/\delta$, the contribution is at most $\delta$.
   Since $\delta>0$ is arbitrary and $T\ge0$, mean energy cannot converge
   to a negative number.

Thus in the absence of eigenvectors we have $\|(H-E)u\|\ge c\|u\|$ for some
$c>0$. The range is closed because $H$ is closed, and it was already dense.
This puts $E$ outside the spectrum.

The same argument excludes an orthonormal sequence of eigenvectors whose
energies converge to a negative number, since every orthonormal sequence
converges weakly to zero. This proves finite multiplicity. Furthermore,
$[-\kappa^2/2,b]$ with $b<0$ can contain only finitely many levels.
A sequence of distinct levels would have a convergent subsequence with
orthogonal normalized eigenvectors. For the classical treatment see
[Teschl, chapter 10](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=235).

### Fix the energy and vary the coupling

Here is the delicate step. Fix **any** $E=-a^2/2$ with $a>0$ before choosing
$n$. Use Coulomb Sturmians ([McCoy and Caprio, section II](https://arxiv.org/abs/1605.04994))
and the [spherical harmonics of Teschl, sections 10.3 and 10.4](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=241).
For $0\le\ell<n$ and $-\ell\le m\le\ell$ take

$$b_{n\ell m}=C_{n\ell}\,r^\ell e^{-ar}
p_{n-\ell-1}^{(2\ell+1)}(2ar)\,Y_{\ell m}(\omega),
\qquad d_{n\ell m}=b_{n\ell m}/r.$$

Here $Y_{\ell m}$ are orthonormal on the sphere. Choose $C_{n\ell}>0$
so that $\int |b_{n\ell m}|^2/r=1$. Within a given $n$, distinct pairs
$(\ell,m)$ are already orthogonal by their angular parts.

Normalize the Laguerre polynomial $p_k^{(\alpha)}(t)=\sum_j c_jt^j$ by
$c_0=1$. Equating coefficients gives

$$c_{j+1}=\frac{(j-k)c_j}{(j+1)(j+1+\alpha)},\qquad
t p''+(\alpha+1-t)p'+kp=0.$$

The series terminates at degree exactly $k$. Lean verifies both the degree
and the equation. To evaluate the Laplacian write $R=r^\ell e^{-ar}p(2ar)$
and use $\Delta(RY)=(R''+2R'/r-\ell(\ell+1)R/r^2)Y$. With $t=2ar$,
the radial part of $(T+a^2/2)RY$ reduces to

$$a r^{\ell-1}e^{-ar}
\left[(\ell+1)p-tp''-(2\ell+2-t)p'\right].$$

The bracket equals $(\ell+1+k)p=np$. The identity extends across the
origin. On a sphere of radius $\epsilon$, $b$ and its radial derivative
are bounded and the area is $4\pi\epsilon^2$, so Green's boundary terms
vanish. Both $b$ and $d$ lie in $L^2$, even for $\ell=0$. The weak
identity, the Schwartz core and self-adjointness give $b\in D(H)$ and

$$\boxed{(H+a^2/2)b_{n\ell m}=(an-\kappa)d_{n\ell m}}.$$

### Why these tests detect every state

If $f\in L^2$ is orthogonal to every $d$, fix $\ell,m$ and let $F(r)$
be its angular coefficient. By Cauchy–Schwarz, $F\in L^2(r^2\,dr)$. Varying
$n$ gives polynomials of every degree with nonzero leading coefficient.
By triangularity, for every integer $j\ge0$,

$$\int_0^\infty F(r)\,r^{\ell+1+j} e^{-ar}\,dr=0.$$

The function $G(z)=\int_0^\infty F(r)\,r^{\ell+1}e^{-ar}e^{zr}\,dr$
is holomorphic for $\operatorname{Re}z<a$. On each compact subset of that
half-plane, exponential decay persists after multiplication by any power
of $r$, and Cauchy–Schwarz allows differentiation under the integral.
All derivatives at zero vanish. The identity theorem gives $G=0$ on the
half-plane. On the imaginary axis this is the Fourier transform of an
integrable function extended by zero to the negative half-line. Fourier
uniqueness gives $F=0$ almost everywhere. Completeness of the spherical
harmonics gives $f=0$.

### Spectrum and counting

Pair the boxed identity with an eigenfunction of energy $-a^2/2$.
By self-adjointness, $(an-\kappa)\langle d_{n\ell m},\psi\rangle=0$.
If no $n$ satisfies $an=\kappa$, all coefficients vanish, forcing $\psi=0$.
This rules out extra levels.

When $an=\kappa$, every $b_{n\ell m}$ of that level is an eigenfunction.
Subtract from $\psi$ the sum of these $b$ with coefficients
$\langle d_{n\ell m},\psi\rangle$. The remainder stays in the same eigenspace.
All coefficients of that level vanish by normalization and orthogonality,
and those of other levels vanish by the preceding identity. Thus the
remainder is zero. The eigenspace basis has exactly

$$\sum_{\ell=0}^{n-1}(2\ell+1)=n^2$$

elements. For $n=2$ there is one $2s$ state and three $2p$ states. With $a=\kappa/2$, the
first has radial factor proportional to $(1-ar)e^{-ar}$, with a node at
$r=2/\kappa$. All three $2p$ states share the radial factor $re^{-ar}$
and differ in their angular part. The state
$e^{-\kappa r/2}(x+iy)$ constructed earlier is just one of those four.

### How Lean constructs the Sturmians

Why are there four states in the second shell? You can see all four without
choosing a quantization axis. Fix $a>0$ and start with the four functions
$x,y,z,r$. Multiply them by $e^{-ar}$. The first three already solve the
equation at coupling $2a$. The last needs a constant correction. To find it,
write $T=-\Delta/2$ and define $A_a$ through the weak identity

$$(T+a^2/2)(e^{-ar}P)=\frac{e^{-ar}}{r}A_a P.$$

The ground-state equation gives $A_a 1=a$. Differentiating with respect to
$a$ gives $A_a r=2ar-1$. Thus

$$A_a(r-1/a)=2a(r-1/a).$$

This gives the $2s$ state. Its zero at $r=1/a$ reproduces the node we just
found for $a=\kappa/2$. The correction leaves the degree-one term intact.

**The same procedure works in every degree.** The fixed-scale equation and
weight are those of [McCoy and Caprio, equations (7)–(9)](https://arxiv.org/pdf/1605.04994#page=7).
For this project's formalization we use the following Cartesian construction.
In degree $k$ write each form as $P_k(x,y,z)+rQ_{k-1}(x,y,z)$, with
homogeneous polynomials. For $k=0$ only the constant remains. One factor of
$r$ suffices because $r^2=x^2+y^2+z^2$. Under spatial inversion the two terms
have opposite parity, so their dimensions add up to

$$\binom{k+2}{2}+\binom{k+1}{2}=(k+1)^2.$$

To separate degrees, evaluate at $tx$, divide by $t^k$ and let $t$ tend to
infinity. Only the degree $k$ part survives.

Away from the origin the product rule and homogeneity give

$$A_a P=a(k+1)P-\frac{r}{2}\Delta P.$$

The last term has lower degree. To include the origin, Lean works against
Schwartz tests. It starts with the weak identities for $e^{-ar}$, differentiates
under the integral to obtain those for $re^{-ar}$ and uses the product rule
for multiplication by each coordinate. Keeping the scale above $a/2$ during
differentiation gives a common integrable bound. This proves the triangular
identity while accounting for any possible term concentrated at the origin.

To solve $A_a P=a(k+1)P$, correct the lower degrees in descending order.
In degree $j<k$ the divisor $a(j+1)-a(k+1)=a(j-k)$ never vanishes.
Each leading form therefore admits a correction. For $n=k+1$ we obtain
$n^2$ independent solutions. Choose an orthonormal basis of the functions
$b/\sqrt r$ in their finite-dimensional subspace of $L^2$. This gives precisely
the inner product with weight $1/r$ for the $b$'s. Self-adjointness and the
Schwartz core turn the weak identity into the equation on the domain of $H$.
The indices count states. A Cartesian basis can mix different values of
$\ell$ and $m$.

### What completeness means here

**Holding $a$ fixed matters.** At fixed scale the coupling $an$ changes
from one shell to the next. In the physical atom we hold $\kappa$ fixed
and use a different scale $a=\kappa/n$ at every level. Completeness at
fixed scale is consistent with the need for a continuum at fixed coupling.

Suppose $f\in L^2$ is orthogonal to every $b$ at fixed scale. The lower-degree
corrections let us recover all moments of $e^{-ar}f$ by induction. If instead
$f$ is orthogonal to every dual $d=b/r$, use the same induction with $rP$
to cancel the denominator. In either case, for every Cartesian polynomial $P$,

$$\int_{\mathbb R^3}e^{-ar}P(x)f(x)\,d^3x=0.$$

As in the [oscillator proof](#3-the-harmonic-oscillator), we want to introduce
$e^{i w\cdot x}$ through its series. This time the absolute value of each
partial sum is bounded by $e^{\|w\|r}$, so decay is guaranteed only for
$\|w\|<a$. But after this step **every moment still vanishes**, because each
term multiplies $P$ by another polynomial. To reach an arbitrary frequency
$\xi$, choose $N$ with $\|\xi/N\|<a$ and repeat the step $N$ times.
The accumulated phase has modulus one, so the same integrable bound
$e^{-(a-\|\xi/N\|)r}|P(x)f(x)|$ works at each step by Cauchy–Schwarz.
The Fourier transform of $e^{-ar}f$ vanishes everywhere. Fourier uniqueness
gives $f=0$.

In Lean, `Coulomb.complete_family` proves both completeness claims and the
identity $d=b/r$ almost everywhere. `Coulomb.orthogonal_shells` proves
orthogonality between shells with the Coulomb weight. `Model.spectrum`
combines this construction with the spectral classification for the same
operator realized in `model_nonempty`. The full spectrum and spatial
multiplicities now follow for every $\kappa>0$.

## In Lean

| Result | Lean |
|---|---|
| kernel processes | `ISM.KernelProcess` |
| finite processes as kernels | `ISM.GenStochasticProcess.isDivisionEvent_toKernel_iff` |
| uniform motion is divisible | `ISM.KernelProcess.translation_isDivisible` |
| Born weights on countable spaces | `ISM.tsum_bornWeight_col`, `ISM.tsum_bornWeight_row`, `ISM.bornProcess` |
| localized Born kernels | `ISM.isMarkovKernel_localBornKernel`, `ISM.localBornKernel_pointState_singleton`, `ISM.localBornKernel_ne_id` |
| no sharp limit (free particle) | `ISM.FreeGaussian.freeGroup_gaussLp`, `ISM.FreeGaussian.tendsto_bornMeasure_freeGroup_gaussState`, `MeasureTheory.fourier_toLp_eq_of_integrable` |
| pure point spectrum, oscillator | `HilbertBasis.exists_isSelfAdjoint_diag`, `ISM.exists_oscillator` |
| oscillator: trivial in energy basis, periodic | `ISM.bornKernel_diagOp_self`, `ISM.oscillator_period`, `ISM.oscillator_bornKernel_periodic`, `ISM.oscillator_bornKernel_period` |
| Hermite basis | `hermiteBasis`, `ae_eq_zero_of_moments`, `span_hermiteBasis_Iic`, `ISM.exists_oscillator_position` |
| oscillator on the line | `ISM.isMarkovKernel_oscillator_localBornKernel`, `ISM.localBornKernel_neg`, `ISM.oscillator_localBornKernel_periodic`, `ISM.oscillator_localBornKernel_period` |
| the differential operator | `hermiteBasis_eigenfunction`, `oscDiff_gPoly`, `inner_polyLp_hermiteOp`, `ISM.exists_oscillator_position_oscDiff`, `HilbertBasis.hasSum_eigen` |
| Kato–Rellich | `LinearPMap.isSelfAdjoint_add`, `LinearPMap.isSelfAdjoint_of_surjective` |
| multiplication operators | `MeasureTheory.exists_isSelfAdjoint_mul`, `MeasureTheory.phaseGroup` |
| free Hamiltonian | `MeasureTheory.freeGroup`, `MeasureTheory.exists_freeHamiltonian_laplacian` |
| Kato's theorem (X.15) | `MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add`, `integrable_of_memLp_kinetic`, `Lp.fourierInv_ae_eq_integral`, `tendsto_norm_inv_gamma_add` |
| Schwartz core | `MeasureTheory.exists_schwartz_tendsto_freeHamiltonian` |
| hydrogen | `ISM.exists_hydrogen`, `ISM.isMarkovKernel_hydrogen_localBornKernel` |
| ground state | `ISM.Hydrogen.exists_hydrogen_ground_state`, `integral_gsε_mul_laplacian`, `integral_gs_mul_laplacian` |
| Bohr levels | `ISM.Hydrogen.exists_hydrogen_excited_states`, `ISM.Hydrogen.laplacian_zmul`, `ISM.Hydrogen.integral_gs_zmul_laplacian` |
| continuous spectrum | `ISM.Hydrogen.exists_hydrogen_continuum`, `ISM.Hydrogen.laplacian_pmul`, `ISM.Hydrogen.norm_hydrogen_sub_le` |
| homogeneous forms and corrections | `Coulomb.layer_dim`, `Coulomb.triangular`, `Coulomb.lift_exists` |
| normalization and domain | `Coulomb.normalized`, `Coulomb.domain_eq` |
| completeness of both families | `Coulomb.moment_unique`, `Coulomb.complete_family` |
| spectrum and spatial multiplicities | `ISM.Hydrogen.Model.spectrum` |
| lower bound | `ISM.Hydrogen.exists_hydrogen_lower_bound`, `ISM.Hydrogen.energy_completed_square`, `ISM.Hydrogen.sum_integral_rad_mul_lineDeriv` |

The statement of `ISM.exists_hydrogen` shows how the pieces fit: there are $H_0$ and $H$,
`LinearPMap`s on $L^2(\mathbb R^3)$, with $H_0$ self-adjoint, its domain given by the
Fourier condition, and $H_0 = -\tfrac12\Delta$ on Schwartz functions; and so on for $H$.

## Exercises

1. (Paper) Show that the composition of two deterministic kernels $x \mapsto f(x)$ and
   $x \mapsto g(x)$ is the deterministic kernel of $g \circ f$.
2. (Paper) For uniform motion, check $\Gamma(t) = \Delta(t)\circ\Gamma(t')$ with $\Delta(t)$
   the translation by $v(t-t')$.
3. (Paper) Prove that the countable Born matrix of a unitary is doubly stochastic, using
   Parseval.
4. (Paper) Take $\varphi_y$ a normalized Gaussian of width $\sigma$ centred at $y$, and
   $V = 1$. Compute $\Gamma(A\mid y)$ for $A = (-\infty, y]$. Why is it not the identity
   kernel, however small $\sigma$ is?
5. (Paper) Check that $h_0 = \pi^{-1/4}e^{-x^2/2}$ satisfies
   $-\tfrac12 h_0'' + \tfrac12 x^2 h_0 = \tfrac12 h_0$.
6. (Paper) Prove the moment recursion $2M_{k+2} = (k+1)M_k$ by integrating by parts.
7. (Paper) Compute $\Delta e^{-\kappa r}$ in $\mathbb R^3$ for $r > 0$ with the radial formula
   $\Delta f = f'' + \tfrac{2}{r}f'$, and check $He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$.
8. (Paper) Show that $\int_{r<1} r^{-2}\,d^3x$ is finite but $\int_{r<1} r^{-4}\,d^3x$ is not.
   What does this say about a potential $1/r^2$?
9. Obtain $p_2^{(1)}$ from the recurrence. How many radial nodes away
   from the origin does the $3s$ state have?
10. A detector records energy $-\kappa^2/18$. How many independent spatial
    states are compatible with this outcome? How many have $\ell=1$?
11. Recover the nine states of the third shell by the Cartesian count.
    Which identity makes it redundant to add $r^2$ to the monomials?
12. Explain why the continuum of an atom at fixed $\kappa$ is consistent
    with completeness of the Sturmians at fixed scale.
