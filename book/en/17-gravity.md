# 17. How to look for new physics with a quantum clock

> 🚧 Lean verifies the records in [chapter 10](10-collapse-and-decoherence.md)
> and the return law for the classical two-sign source in
> [chapter 13](13-what-a-process-remembers.md#four-controls).
> The [discrete clock](20-pulse-geometry.md#a-four-site-clock) uses external steps.
> Relating ticks to proper time and coupling matter to geometry remain open.

Imagine preparing an atom that can follow two paths and reach the same detector.
You hold one path higher than the other for a while. The atom carries a clock.
When the paths meet again, could you tell which path it took by reading the time?

There is a second question. If the clock carries information about the path,
what happens to the interference fringes even if nobody reads the clock?

We will separate two problems. First we take spacetime geometry as given and
calculate what the detector records. Then we ask how to determine that geometry
when the very matter we are describing changes it. The second problem brings
us closer to the question of unification.

## How much time elapsed along each path?

**Proper time** is the time an ideal clock would accumulate along its trajectory.
Two clocks that start together and meet again can disagree. Let $\tau_a$ and
$\tau_b$ denote their readings and $\Delta\tau=\tau_b-\tau_a$ the difference.

In a weak, nearly uniform field, suppose we hold arm $b$ at an extra height
$\Delta h$ for an interval $T$. If we can neglect differences in motion and
the journeys into and out of the holding region, the contribution of the wait is

$$\Delta\tau \simeq \frac{g\,\Delta h}{c^2}T.$$

Here $g$ is the local gravitational acceleration and $c$ the speed of light.
One metre of separation for one second gives just $1.1\times10^{-16}$ seconds.
In a real experiment we need to calculate the trajectories and specify when
the clock starts. [Roura](https://arxiv.org/abs/1810.06744) explains why this
matters in freely falling atom interferometers.

## A two-level clock

Follow the proposal of [Zych, Costa, Pikovski and Brukner](https://arxiv.org/abs/1105.4531).
Use two internal levels of the atom separated by an energy $\hbar\omega$.
The clock keeps time through their relative phase. If we start it in an equal
superposition, after proper time $\tau$ its state is

$$|c(\tau)\rangle=\frac{|0\rangle+e^{-i\omega\tau}|1\rangle}{\sqrt{2}}.$$

The clock states on the two arms play the role of the two records in Chapter 10.
Their inner product is

$$s=\langle c(\tau_a)|c(\tau_b)\rangle
=\frac{1+e^{-i\omega\Delta\tau}}{2}
=e^{-i\omega\Delta\tau/2}\cos(\omega\Delta\tau/2).$$

To read out the effect, vary a phase $\phi$ on one arm. We absorb the other
path phases into $\phi$. In an ideal balanced interferometer the amplitude at
the $+$ port is the vector
$(|c(\tau_a)\rangle+e^{i\phi}|c(\tau_b)\rangle)/2$.
Its squared norm gives the probability of a click,

$$P_+(\phi)=\frac{1+\operatorname{Re}(e^{i\phi}s)}{2}.$$

The maximum and minimum as we scan $\phi$ are $(1+|s|)/2$ and $(1-|s|)/2$.
We can therefore measure **visibility** by counting clicks,

$$V=\frac{P_{\max}-P_{\min}}{P_{\max}+P_{\min}}
=|s|=\left|\cos(\omega\Delta\tau/2)\right|.$$

| Clock phase difference | Can the time tell the paths apart? | Visibility |
|---|---|---|
| Zero | Both clocks agree | 1 |
| Half a turn | The readings are orthogonal | 0 |
| One full turn | The clocks agree again | 1 |

The last row suggests an experimental test. As the proper time difference
grows, **the fringes can return**. The clock is periodic. After a full turn
it loses the distinction it could make after half a turn. The rows compare
runs of different durations with no other path records. Keeping a photograph
from halfway through a run would change the experiment.

There is an experimental control for this idea. [Margalit et al.](https://arxiv.org/abs/1505.05765)
made the two parts of an atomic clock tick at different rates to **simulate**
a proper time difference. [Zhou et al.](https://arxiv.org/abs/1802.09235)
studied how contrast relates to the ability to distinguish the paths. This lets
us calibrate the clock response before asking how much of the phase difference
comes from gravity.

## What the stochastic description adds

In [Chapter 13](13-what-a-process-remembers.md) we saw how two preparations
can have identical configuration probabilities and different futures. Here
the clock populations are always half and half. Yet the contrast falls and
then recovers. Relative phase matters for the next reading.

In Lean, the real records of Chapter 10 give
$\text{divisionDefect}=|\cos\theta|/2$ for **that family of evolutions**.
In our setup we can compensate the phase of $s$ and choose the maximum to
reproduce the same final probability with $\cos\theta=|s|$. Does that identify
the division defect with $V/2$? One output at one instant is insufficient.
The defect compares all columns and all later times of the process. Our first
formal goal is to establish which assumptions on later evolution would extend
that equality to the clock.

So far a quantum calculation on a fixed geometry reproduces the entire table.
Seeing the fringes return would confirm a prediction of that model. What
would have to change for the theories to give different answers?

## When matter also determines geometry

In general relativity, matter and energy help determine geometry. In turn,
geometry determines the proper times of the clocks. We call the influence
of matter on the background **backreaction**. If a mass can occupy two
positions, what should source the field experienced by a nearby clock?

One approach in semiclassical gravity uses the expectation value of the
stress-energy tensor. The stochastic gravity of
[Hu and Verdaguer](https://arxiv.org/abs/0802.0658) also includes fluctuations
of this source. The shared terminology can be confusing. In Barandes'
formulation the [stochastic-quantum correspondence](https://arxiv.org/abs/2309.03085)
supplies transition probabilities and leaves the coupling between matter
and geometry to be specified.

Consider a hypothesis. If we used the actual configuration of the mass as
a source, would its distribution at each instant suffice? The following
teaching example for this course isolates the missing information.

### Two histories a clock could distinguish

Split the wait into two intervals. In each interval a source can be on the
left or right with equal probability given the same preparation. Suppose a
probe clock picks up an extra phase $+\alpha$ or $-\alpha$ relative to a
reference depending on the side. Ignore motion between positions. Compare
two laws for the history of the source.

| Law | Equally likely histories | Total clock phase |
|---|---|---|
| A. The source stays put | left–left or right–right | $+2\alpha$ or $-2\alpha$ |
| B. The source switches sides | left–right or right–left | $0$ in both cases |

Prepare the clock in $(|0\rangle+|1\rangle)/\sqrt{2}$ and test for a return
to that state. For total phase $\Phi$, the probability is
$|(1+e^{-i\Phi})/2|^2=(1+\cos\Phi)/2$. Averaging over histories gives

$$P_A=\cos^2\alpha,\qquad P_B=1.$$

At $\alpha=\pi/4$, one model predicts a return in half the runs and the
other in every run. **The difference lies in the correlation between the
two intervals.** Both laws give exactly the same position distribution for
the source in each interval separately.

We have just distinguished two classical noise models. A gravitational
prediction would require deriving the phase from a geometry and justifying
the law of histories. This also explains why there is no conflict with the
correspondence. We fixed only the source marginals. If we already knew the
transition matrix of the combined source, clock and detector, that matrix
would include the return probability.

The distinction between probabilities at each time and probabilities of
histories is central to [Egri et al.](https://arxiv.org/abs/2602.23491).
For what changes when we require common dynamics across preparations, see
also [Doukas](https://arxiv.org/abs/2602.22095).

## A second test with two masses

If classical noise can mimic the clock signal, what do we gain by measuring
two systems together? [Bose et al.](https://arxiv.org/abs/1707.06050) and
[Marletto and Vedral](https://arxiv.org/abs/1707.06036) propose looking for
entanglement generated by the gravitational interaction between two masses.

In an ideal model each mass has two paths, initially with equal amplitudes
and no entanglement. Let $\phi_{ab}$ denote the phase acquired by path pair
$a,b$. All four path probabilities remain $1/4$. Now consider the amplitude
matrix and its determinant,

$$A=\frac12\begin{pmatrix}e^{i\phi_{00}}&e^{i\phi_{01}}\\
e^{i\phi_{10}}&e^{i\phi_{11}}\end{pmatrix},\qquad
|\det A|=\frac12\left|\sin\frac{\chi}{2}\right|,$$

$$\chi=\phi_{00}+\phi_{11}-\phi_{01}-\phi_{10}.$$

A pure product state has a rank-one matrix. Thus $\chi=\pi$ gives entanglement
and $\chi=0$ gives none. Local phases depending only on $a$ or $b$ cancel in
$\chi$. As in [Chapter 11](11-composite-systems.md), we need to change the
readout bases to access the correlations. With noise the pure-state determinant
argument alone no longer suffices.

What would a positive result exclude? We need to specify how the interaction
is mediated and rule out other couplings. Compare the classical channel of
[Kafri, Taylor and Milburn](https://arxiv.org/abs/1401.0946) with the assumptions
discussed by [Hall and Reginatto](https://arxiv.org/abs/1707.07974) and
[Galley et al.](https://arxiv.org/abs/2012.01441). If the proposed law meets
the hypotheses of [Oppenheim et al.](https://arxiv.org/abs/2203.01982), we
can also test matter decoherence jointly with diffusion of the classical
variables.

## How to decide whether we found something new

1. **Specify the comparison.** Fix the preparation, source motion, clock
   pulses and detector. Calculate the same observable in the reference
   quantum model and the proposed extension.
2. **Supply the missing law.** Say what determines geometry, how the source
   evolves and how the clock responds. Require coordinate-independent
   predictions, covariant conservation of the total source and compatibility
   with no signalling. Recover the weak-field limit.
3. **Look for a measurable difference.** Vary the waiting time and the
   distance to the source. Calculate the probability difference before
   looking at the data. Repeat with the clock in a single energy level to
   control for other causes of contrast loss. Estimate phase noise, vibrations
   and uncertainty in the trajectories.
4. **Decide what would rule out the hypothesis.** If the models agree for
   the whole protocol, we have established equivalence in that regime. If
   they differ, quantify the precision needed to exclude the proposed coupling.
   A discrepancy with the ideal model has ordinary explanations to test.

## Research and formalization exercises

- Compute $P_+(\phi)$ for a clock initially in $|0\rangle$. Can the clock
  store path information in that case?
- Reproduce the calculation in chapter 13. If the probability of staying put is $q$,
  show that the return probability is $1-q\sin^2\alpha$. When can you infer
  $q$ from measurements of the return frequency?
- In Lean, start from `overlap_recordState` and `decoheredProcess_divisionDefect`
  in `Examples/DecoheredQubit.lean`. Separate the proof about the two amplitudes
  from any gravitational hypothesis. Then use `ISM.FourControls.joint`
  to recover the four histories and compare your result with `ISM.FourControls.laws`.

The [research plan, Stage III.2](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md#iii2-gravity-and-new-predictions)
tracks these tasks and the transition from fixed geometry to coupled dynamics.
