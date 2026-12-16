# 19. Discrete physics from first principles

> Code in `IndivisibleStochasticMechanics/Examples/IntegerWalk.lean`.
> [Reproducible Python experiment](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/integer_walk.py).

Imagine three detectors on a ring. We prepare the same site twice. Read out
immediately and detector 0 fires with certainty in both cases. Wait one tick
and one preparation lights up detector 1 with certainty, the other detector 2.
What information survived the first instant?

In [chapter 13](13-what-a-process-remembers.md#one-bit-before-fourier)
we saw how a relative phase can be invisible in the present distribution.
Here we work backwards. We **postulate a local rule on integers** and ask
which detector weights it admits. The result is the Hadamard walk studied by
[Nayak and Vishwanath](https://arxiv.org/abs/quant-ph/0010117), with periodic
boundary conditions. The choice of assumptions for this test and the Lean
formalization are this project's work.

## What we put in

1. Space is a ring of $N\ge 1$ sites. Time advances in synchronous ticks.
   Each site receives two signed integers $a,b$. These are computational
   variables. Their physical interpretation remains open.
2. Every site uses the same linear mixer $(a,b)\mapsto(a+b,a+s b)$ with
   $s\in\{-1,1\}$. Send the first output to the right neighbor and the
   second to the left. We have fixed three signs and the magnitudes of
   all four coefficients.
3. Channel weights add. One function $w$ applies everywhere, with
   $w(z)\ge 0$, $w(0)=0$ and $w(1)=1$. Detection probabilities are relative
   weights. We require a common gain $g$ independent of the mixer's inputs.

$$
w(a+b)+w(a+s b)=g\,[w(a)+w(b)] \quad (a,b\in\mathbb Z).
$$

Why ask for local balance? If the total weight of a packet depended on its
internal mix, normalization could change the relative weight of a distant
packet before they could meet. This is a strong physical assumption. We
also chose to add weights across channels and signed integers for different
contributions to the same channel.

## What follows

**Theorem** (`ISM.IntegerWalk.rigidity`). These assumptions force

$$
s=-1,\qquad g=2,\qquad w(z)=z^2.
$$

Try $(1,0)$ first. Both outputs are 1, so $g=2$. With $s=1$ the input
$(1,-1)$ would give two zeros, impossible since $2[1+w(-1)]\ge 2$.
With $s=-1$ the input $(0,b)$ gives $w(-b)=w(b)$. Set $b=1$ to obtain

$$
w(a+1)=2w(a)-w(a-1)+2.
$$

Starting from 0 and 1 we get 4, 9, 16… Induction gives the square on
the natural numbers and symmetry extends it to all integers. The identity
$(a+b)^2+(a-b)^2=2(a^2+b^2)$ checks that the solution works.

The derivation assumes a linear mixer and readout proportional to weight.
The Born rule for general preparations and measurements remains open here.

## What the detector sees

Write $R_x,L_x$ for the two integers at site $x$. One tick gives

$$
R'_x=R_{x-1}+L_{x-1},\qquad L'_x=R_{x+1}-L_{x+1}.
$$

Indices are taken modulo $N$. Transport permutes the channels, so the total
weight $W=\sum_x(R_x^2+L_x^2)$ doubles at each tick. For $W_0>0$ the position
probability is

$$
P_t(x)=\frac{R_x(t)^2+L_x(t)^2}{2^t W_0}.
$$

Lean verifies weight growth, normalization and the dependence cone
(`double`, `total`, `law`, `cone`). If two states agree within $t$ sites of
$x$, their two integers at $x$ agree after $t$ ticks. To compare local
probabilities we also need equal total initial weights.

Back to the three detectors. Put $(1,1)$ or $(1,-1)$ at site 0 and zeros
elsewhere. Even the weights of the individual channels agree. The first
pair gives $(2,0)$ and the second gives $(0,2)$. After transport we obtain
the table verified by `interference`.

| Preparation | Initial law on sites 0, 1, 2 | After one tick |
|---|---|---|
| $(1,1)$ | $(1,0,0)$ | $(0,1,0)$ |
| $(1,-1)$ | $(1,0,0)$ | $(0,0,1)$ |

Each time column represents a separate trial with a terminal measurement.
Try `python3 scripts/integer_walk.py --sitios 3 --pasos 1`.

## What would unification require?

Divide each channel by $\sqrt{W_t}$ and the mixer becomes
$\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$. We recover a known
quantum walk. The integers can grow without bound. We supplied the ring
and the clock. Why nature would choose these ingredients is still open.

- **Composition.** How do two rings prepared by independent sources combine?
  Our first test will be [Bell](11-composite-systems.md). Settings independent
  of the shared variable and responses that factor at fixed variable imply
  $|S|\le 2$ ([Brunner et al.](https://arxiv.org/abs/1303.2849)).
  The cone of one walk leaves the composition rule open.
- **Matter and relativity.** We seek a family with a controlled low-energy
  limit. [D’Ariano and Perinotti](https://arxiv.org/abs/1306.1934) obtain
  Dirac dynamics in a regime of an automaton that assumes unitarity. We need
  to justify each assumption, bound the detector errors, introduce interactions
  and look for signs of a preferred frame.
- **Gravity.** A particle on a prescribed metric, as in
  [Arrighi, Facchini and Forets](https://arxiv.org/abs/1505.07023), provides
  a first check. Dynamical geometry requires rules for how matter changes
  causal relations and how these affect matter in return. Among other
  predictions, one law should recover the [clock in chapter 17](17-gravity.md)
  and the weak-field limit.

A discrepancy that vanishes under mesh refinement may be numerical error.
A claim of new physics needs an independently fixed physical scale and a
prediction that could rule the model out.

## Exercises

1. Drop nonnegativity. Check that $s=1$, $g=2$ and $w(z)=z$ satisfy balance.
   Why does the probability interpretation fail?
2. Start with $(1,1)$ at site 0 of a seven-site ring. Compute $P_4(2)$
   and compare with discarding signs at every step.
3. Which weights would the rule $(a,b)\mapsto(a,b)$ admit? What does this
   tell us about the role of the mixer in the theorem?
