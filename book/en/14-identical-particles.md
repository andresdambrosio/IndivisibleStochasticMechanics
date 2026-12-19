# 14. Identical particles

> Code: `IndivisibleStochasticMechanics/Quantum/IdenticalParticles.lean` and
> `IndivisibleStochasticMechanics/Quantum/ExchangeSymmetry.lean`

## The physical idea

Real particles of the same kind cannot be told apart: two electrons have no labels. In
textbook quantum mechanics this is a postulate about the state vector. It must be
symmetric (bosons) or antisymmetric (fermions) under exchange of the particles.

In Barandes' framework a system is nothing but its configurations and their transition
probabilities, so the natural question is different: **what is the configuration space of
two identical particles?** If they are distinguishable, a configuration is an ordered pair
$(i, j)$: particle 1 at $i$, particle 2 at $j$. If they are **identical**, there is no fact
about which one is where, and a configuration is an *unordered* pair $\{i, j\}$. This
configuration-space view of identical particles is due to Leinaas and Myrheim
([Leinaas and Myrheim, 1977](https://doi.org/10.1007/BF02727953)). This chapter shows that
it gives honest generalized stochastic processes, first for two particles and then for
$N$.

Everything here is finite-dimensional: the particles hop on a finite set of sites $n$, and
each particle alone evolves by an $n\times n$ unitary $U$, as in chapter 5.

## Two tools: permanent and determinant

For an $N\times N$ matrix $A$, the **determinant** and the **permanent** are the same sum
over permutations $\sigma$ of $\{1, \dots, N\}$, with and without signs:
$$\det A = \sum_\sigma \operatorname{sgn}\sigma \prod_{k} A_{k\,\sigma(k)}, \qquad
\operatorname{perm} A = \sum_\sigma \prod_{k} A_{k\,\sigma(k)} .$$
For $2\times 2$ matrices, $\det A = A_{11}A_{22} - A_{12}A_{21}$ and
$\operatorname{perm} A = A_{11}A_{22} + A_{12}A_{21}$. A determinant with two equal rows
vanishes; a permanent does not.

Given a matrix $U$, a list of rows $r$ and a list of columns $c$, we write $U[r, c]$ for
the **minor** with those rows and columns.

## Two particles

- **Bosons:** a configuration is any unordered pair, including $\{i, i\}$ (both on the
  same site).
- **Fermions:** only pairs of *distinct* sites.

Textbook quantum mechanics gives the two-particle amplitude from $\{k, l\}$ to $\{i, j\}$
as the symmetrized or antisymmetrized product of one-particle amplitudes,

$$U_{ik}U_{jl} + U_{il}U_{jk} \quad\text{(bosons, a permanent)},\qquad
U_{ik}U_{jl} - U_{il}U_{jk} \quad\text{(fermions, a determinant)}.$$

The two terms are the two ways the particles can get there: "the one at $k$ goes to $i$
and the one at $l$ goes to $j$", or crossed. For identical particles the two histories
cannot be told apart, so their amplitudes add (or subtract), and they interfere.

For fermions with $i = j$ the determinant vanishes: two fermions are never on the same
site. That is **Pauli exclusion**, and it is why the fermionic configuration space can
leave out the diagonal. We take the squared modulus as the transition probability (for
bosons, divided by $2$ for each doubly occupied pair, to compensate for the double
counting in the symmetrized vector).

**Theorem.** *For any unitary $U$, these transition probabilities form a stochastic
matrix.*

*Proof.* Expand the square and use the orthonormality of the columns of $U$,
$\sum_i \overline{U_{ik}}U_{il} = \delta_{kl}$:

$$\sum_{i,j} \big|U_{ik}U_{jl} \pm U_{il}U_{jk}\big|^2 = 2 \pm 2\,\delta_{kl}.$$

Each unordered pair $\{i, j\}$ with $i \ne j$ appears twice in the sum over ordered pairs.
For fermions ($k \ne l$) the sum over unordered pairs is therefore $2/2 = 1$. For bosons
the factors $1/2$ for doubly occupied pairs make the count come out to $1$ as well.
$\blacksquare$

With $U(0) = \mathbb 1$ these matrices start at the identity, so a one-particle unitary
family gives a two-boson and a two-fermion generalized stochastic process.
**Indistinguishability is not an extra postulate on top of the stochastic picture; it is a
choice of configuration space.**

The formulas are textbook quantum mechanics restricted to two particles. The stochastic
reading and the formalization are ours.

## $N$ fermions

The same works for any number of fermions. A configuration is a set $S$ of $N$ occupied
sites, and the amplitude from $T$ to $S$ is the **Slater determinant** $\det U[S, T]$ of
the $N \times N$ minor. Its squared modulus is again a stochastic matrix, so $N$ fermions
moving under a one-particle unitary family form a generalized stochastic process.

*Proof.* Sum over *ordered* tuples $r$ of rows instead of sets. Expanding both determinants
over permutations and summing over $r$ factorizes into column inner products of $U$:

$$\sum_{r} \big|\det U[r, T]\big|^2 = \sum_{\sigma,\tau} \operatorname{sgn}\sigma\,
\operatorname{sgn}\tau \prod_{i} \delta_{\sigma(i)\tau(i)} = N!.$$

Only $\sigma = \tau$ survives the product of deltas, and there are $N!$ of them, each with
sign $(\operatorname{sgn}\sigma)^2 = 1$. Tuples with a repeated site give a zero
determinant (Pauli again), and each set $S$ appears as $N!$ ordered tuples, all with the
same $|\det|^2$. Dividing by $N!$ gives $\sum_S |\det U[S, T]|^2 = 1$. $\blacksquare$

This proof avoids the Cauchy–Binet formula, which Mathlib does not have.

## $N$ bosons

For bosons a configuration is a tuple of sites up to reordering, that is, a **multiset**:
it records how many particles sit on each site (the *occupation numbers*), not which is
which. The amplitude is the **permanent** of the minor, and the probability is

$$P(q \leftarrow p) = \frac{|\operatorname{perm} U[q, p]|^2}{|\mathrm{Stab}\,q|\;|\mathrm{Stab}\,p|},$$

where $|\mathrm{Stab}\,q|$ is the number of permutations that fix the tuple $q$: the product
of the factorials of the occupation numbers. For two bosons this is the factor $1/2$ for a
doubly occupied pair. This matrix is stochastic too, which gives the $N$-boson process.

*Proof.* The same expansion gives, over ordered tuples,
$\sum_r |\operatorname{perm} U[r, p]|^2 = N!\,|\mathrm{Stab}\,p|$: now repeated sites do not
cancel, and the sum counts the pairs of permutations that agree on $p$. Each configuration
$q$ appears as $N!/|\mathrm{Stab}\,q|$ ordered tuples (this is the orbit–stabilizer theorem:
the orbit of $q$ under the $N!$ permutations has $N!/|\mathrm{Stab}\,q|$ elements), and
dividing gives $\sum_q P(q \leftarrow p) = 1$. $\blacksquare$

## Why only bosons and fermions?

So far the two sign choices were put in by hand. Why only these two? The answer has two
halves.

**The algebraic half.** Write a wavefunction of $N$ identical particles on *ordered* tuples
$x = (x_1, \dots, x_N)$. Forgetting order preserves multiplicities.
**We assume** that every permutation preserves the ray of the entire state.
Thus $\psi(x\circ\sigma)=c(\sigma)\psi(x)$ with one phase for all tuples.
Equal probabilities alone would allow the phase to vary with the tuple.

Relabeling twice multiplies the phases, so
$c(\sigma\tau) = c(\sigma)\,c(\tau)$: $c$ is a one-dimensional character of the symmetric
group $S_N$. For $N\ge2$ there are two such characters.
For $N=0$ or $1$, the trivial and sign characters coincide. Any two transpositions are conjugate,
$\tau' = \pi \tau \pi^{-1}$, so $c(\tau') = c(\pi)c(\tau)c(\pi)^{-1} = c(\tau)$: $c$ takes one
value on all transpositions. Since $\tau^2 = 1$, that value is $\pm 1$. Every permutation is a
product of transpositions, so $c \equiv 1$ (bosons) or $c = \operatorname{sign}$ (fermions).

**Theorem (bosons or fermions).** A nonzero wavefunction on ordered tuples whose relabelings
act by phases is either symmetric or antisymmetric.

**The topological half.** Why should relabelings act through $S_N$ at all? Following
[Leinaas and Myrheim](https://doi.org/10.1007/BF02727953), consider unordered
configurations of particles at distinct positions in $\mathbb R^d$. In the
scalar case the exchange phases form a one-dimensional representation of
the fundamental group of that space. For $d \ge 3$ that group is $S_N$, and the theorem above
applies. For $d = 2$ it is the braid group, whose one-dimensional representations allow any
phase $e^{i\theta}$: *anyons*. We cite this half; computing fundamental groups of
configuration spaces is beyond what Mathlib offers today.

The classification of the characters of $S_N$ is standard, and the argument for
wavefunctions is the textbook one; the formalization is ours.

## In Lean

Unordered pairs are Mathlib's `Sym2 n`. Fermionic pairs (`ISM.FermiConfig`) are the
off-diagonal ones; $N$-fermion configurations (`ISM.FermiConfigN`) are sets of size $N$,
and $N$-boson configurations (`ISM.BoseConfigN`) are multisets of size $N$.

| Result | Lean |
|---|---|
| two fermions: stochastic | `ISM.fermiMatrix_mem_colStochastic` |
| two bosons: stochastic, with the factor $1/2$ in `ISM.boseWeight` | `ISM.boseMatrix_mem_colStochastic` |
| the two-particle processes | `ISM.fermiProcess`, `ISM.boseProcess` |
| $N$ fermions (Slater) | `ISM.slaterMatrix_mem_colStochastic`, `ISM.slaterProcess` |
| $N$ bosons (permanent) | `ISM.boseMatrixN_mem_colStochastic`, `ISM.boseProcessN` |
| the characters of $S_N$: trivial or sign | `ISM.monoidHom_perm_eq_one_or_sign` |
| bosons or fermions | `ISM.exchange_symmetric_or_antisymmetric` |

## Exercises

1. (Paper) Two fermions on three sites: how many configurations are there? Two bosons?
   Compare with two distinguishable particles.
2. (Paper) Take $U = \tfrac{1}{\sqrt2}\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}$ (a beam
   splitter) and two bosons starting at $\{0, 1\}$. Show that the probability of ending at
   $\{0, 1\}$ is zero: both bosons leave on the same site. This is the Hong–Ou–Mandel
   effect.
3. (Paper) Same $U$, two fermions on two sites. What is the only configuration, and what
   is $\Gamma$?
4. (Paper) Check the formula $\sum_{i,j}|U_{ik}U_{jl} \pm U_{il}U_{jk}|^2 = 2 \pm
   2\delta_{kl}$ by expanding the square.
5. (To think about) Is the two-boson process divisible whenever the one-particle process is?
   Try the qubit of chapter 6 as the one-particle evolution.
