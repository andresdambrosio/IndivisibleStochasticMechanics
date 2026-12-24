# Indivisible Stochastic Mechanics

A project by **Andrés D'Ambrosio**, open to the community, to **formalize Jacob Barandes' indivisible-stochastic reformulation of
quantum mechanics in Lean 4** and test its extensions. It is built on
[Mathlib](https://github.com/leanprover-community/mathlib4).

Think of it as *mathlib for one foundations-of-physics program*: every definition and
theorem of the stochastic-quantum correspondence is stated precisely and checked by
machine.

## The physics in one paragraph

Barandes argues that every quantum system can be understood as a stochastic process on an
ordinary configuration space, governed by **indivisible** transition laws `Γ(t ← 0)`.
Unlike Markov processes, these laws need not factor through intermediate times. The
*stochastic-quantum correspondence* says such processes and unitary quantum theory are
equivalent descriptions, linked by the Born-type relation `Γᵢⱼ(t) = |Θᵢⱼ(t)|²`. In this
picture the wave function, Hilbert space and collapse are mathematical tools rather than
physical ingredients.

## How we work: AI-first, with a trusted layer

AI tools write as much as possible, proofs included, at any scale: Lean checks every
proof. What Lean cannot check is whether a *definition* means what the physics says. So
every definition and main statement is listed in [TRUSTED.md](TRUSTED.md), with its
source and a human-review status, and CI enforces that the list is complete. See
[CONTRIBUTING.md](CONTRIBUTING.md).

## Research roadmap

[Overview in English](book/en/roadmap.md) · [Mapa en español](book/es/roadmap.md) · [Technical roadmap](ROADMAP.md) · [Research proposal](PROPUESTA.md)

The primary milestones of Stages I and II are complete within their stated
scope. An open question ties the memory, circuit and gravity work together.
Can one calibrated rule predict what happens when a control changes midway
through a coupled experiment? The [four controls](book/en/roadmap.md#one-experiment-four-controls)
give a positive answer for a classical sign source. Run
`python3 scripts/four_controls.py` for 144 numerical comparisons.
The [four-site clock](book/en/20-pulse-geometry.md#a-four-site-clock)
produces random ticks under continuous monitoring and periodic ticks with
scheduled inspections. Run `python3 scripts/walk_clock.py`. The [two-clock test](book/en/20-pulse-geometry.md#reading-b-when-a-ticks)
predicts one register from paired calibration counts. Growing transmission
delays can reproduce the arrival law of a slower clock. Run `python3 scripts/clock_pair.py`.
In [the timed probe](book/en/13-what-a-process-remembers.md#echo-between-two-ticks),
replaying the first wait isolates an assumed measurement disturbance.
Run `python3 scripts/timed_probe.py` for 2,160 checks against amplitudes.
[Clock records and memory](book/en/20-pulse-geometry.md#independent-ticks-and-position-memory)
can be tested with `python3 scripts/clock_memory.py`. Every finite word has
a product law, yet a position test between ticks can recover the start.
[Eight classical states](book/en/20-pulse-geometry.md#eight-classical-states)
suffice and are necessary for a larger menu including site, channel and
one-step position, with no side information. Run `python3 scripts/clock_alphabet.py`.
With site supplied, [three internal labels](book/en/20-pulse-geometry.md#memory-and-precision)
achieve optimal worst error $(5-\sqrt{17})/8$ for the two immediate tests.
Run `python3 scripts/clock_error.py` for exact checks of the constructions.
[Sequential predictions](book/en/20-pulse-geometry.md#when-errors-accumulate)
keep those bounds for any finite decision tree with public records and
one initial encoding. Run `python3 scripts/clock_sequence.py` for the
contrast with a fresh encoding at each cycle.
Formal verification and [human review](TRUSTED.md)
are tracked separately.

## Status

[Stage III.0](ROADMAP.md#iii0-predicting-from-experiments) now has a verified
predictor for a qubit with fixed-axis rotations, resets and discarded basis
measurements. Two binary test settings suffice and every single setting
misses some pair of preparations. For the rational rotation, reproducing K exact
probabilities starting at time zero takes at least K−1 hidden states of a
time-homogeneous Markov chain with fixed readout. A K-state clock suffices
for K positive. When the order divides half the exponent register size,
two probes of the modular circuit give identical full
configuration laws before Fourier and disjoint readouts. The optimal common
worst-case postprocessing error in total variation is 1/2. See [chapter 13](book/en/13-what-a-process-remembers.md)
and the [Spanish research note](PROPUESTA.md). Run
`python3 scripts/check_predictive_memory.py` for complementary finite checks.

[Chapter 19](book/en/19-integer-walk.md) starts the discrete research program
with an integer walk. Local balance forces a square detector weight within
a specified mixer family. With a joint array of four signed integers and
a choice between direct and mixed readout, the optimal absolute CHSH score
has supremum 2√2. Every finite preparation falls strictly below it.
A [single occupied channel on a ring](book/en/19-integer-walk.md#three-sites-and-three-steps)
gives CHSH 5/2 after three steps on three sites, counting every site. Both
minima are sharp for this protocol. The composition rule is still an input.
Run `python3 scripts/walk_source.py` for the exact tables. The individual
components are in `scripts/integer_walk.py` and `scripts/integer_bell.py`.

On [two aligned rings](book/en/19-integer-walk.md#two-rings-and-a-record),
opposite shifts preserve all 16 probabilities. Leaving a distinguishable
copy of Bob's input port in a fraction r of trials changes CHSH to
5/2 − 5r/4. For this source and these measurements a finite Bell-local
model exists exactly when r ≥ 2/5. Run `python3 scripts/bell_flight.py`.

[Two independent walk sources](book/en/19-integer-walk.md#two-sources-and-shared-memory)
with a central Bell measurement give 6/5 against the bilocal bound of 1
([Branciard et al.](https://arxiv.org/abs/1112.4502)). A shared classical
mode reproduces all 64 probabilities. Run `python3 scripts/bell_network.py --tabla`
and compare with `--ruido 11/36`.

[Chapter 20](book/en/20-pulse-geometry.md) reconstructs directed distances
and relative clock offsets from timed pulses with unit links, equal rates
and full access to a strongly connected network. Try the interactive
comparison of two six-site networks or run `python3 scripts/pulse_geometry.py`.

With [unequal clock rates](book/en/20-pulse-geometry.md#clocks-running-at-different-rates)
and stable heterogeneous delays, two exact local readings per ordered pair
identify relative rates and the minimal directed graph on observed stations.
One-way times can remain ambiguous. Run `python3 scripts/affine_timing.py` to
compare five indistinguishable delay splits and test immediate relays.

| Module | Contents |
|---|---|
| `Stochastic/Experiment` | equivalence under all finite control sequences and the induced predictor on equivalence classes |
| `Examples/PredictiveQubit` | real two-test update, one-test obstruction, selection, reset and the discarded-record mixture |
| `Examples/TimedProbe` | four controls at walk ticks, echo loss, replay and sign identification |
| `Examples/FourControls` | correlated phase kicks, four probe actions, lost correlation and calibration error |
| `Examples/PredictiveComparison` | agreement with the quantum readout and failure of the summary for unrestricted unitaries |
| `Stochastic/Peripheral` | finite order of peripheral roots and the characteristic root forced by m+2 samples |
| `Examples/FourierMemory` | exact supports for two probes, optimal error without the bit and a label criterion |
| `Examples/ClockSequence` | one initial encoding, conditional memory loss and repeated error injection |
| `Examples/ClockError` | sharp error for one to four internal labels and two immediate clock queries |
| `Examples/ClockAlphabet` | eight classical labels are necessary and sufficient for the specified clock queries |
| `Examples/ClockMemory` | independent clock words, a nondividing position cut and sharp prediction error |
| `Examples/ClockPair` | random stopping, calibration risk and an indistinguishable accumulated delay |
| `Examples/WalkClock` | four-site monitored returns, scheduled inspections, reset and lossy counter |
| `Examples/AffineTiming` | relative clock rates, causal accessibility and indispensable weighted links |
| `Examples/PulseGeometry` | pulse propagation, clock calibration, causal order and limits of reconstruction |
| `Examples/WalkSource` | dynamic Bell preparation, all-site readout and minimum ring size and time |
| `Examples/BellNetwork` | two independent walk sources, central Bell readout and exact bilocality threshold |
| `Examples/BellFlight` | separation, reversible port records and exact threshold for finite Bell locality |
| `Examples/IntegerBell` | two-port composition, no signalling, rational Bell violation and sharp CHSH supremum |
| `Examples/IntegerWalk` | conditional square law, integer transport, finite propagation and three-site interference |
| `Examples/MarkovMemory` | K−1 lower bound for fixed Markov memory and a cyclic K-state realization |
| `Examples/MarkovPrecision` | positive approximation gap at fixed size, exact integer arithmetic and accumulated errors |
| `Stochastic/Basic` | probability distributions; evolution under Mathlib's `colStochastic` matrices |
| `Stochastic/Indivisible` | generalized stochastic processes, division events, (in)divisibility |
| `Stochastic/Unistochastic` | Born representations (every stochastic matrix has `√Γ`), unistochastic ⇒ stochastic, and a stochastic matrix that is not unistochastic |
| `Stochastic/Kernel` | **continuous configuration spaces**: processes of Markov kernels, whose division events agree with the matrix ones on finite spaces |
| `Stochastic/ApproxDivision` | **approximate division events**: the supremum of directed Le Cam deficiencies over later times vanishes exactly at division events |
| `Stochastic/FiniteHorizon` | division events and divisibility up to a finite horizon `T` |
| `Quantum/UnitaryProcess` | unitary evolution ⇒ generalized stochastic process |
| `Quantum/Hamiltonian` | Hamiltonian evolution `exp(-itH)`: unitary, group law, and the process it induces |
| `Quantum/HamiltonianDivision` | **generic Hamiltonian dynamics are indivisible**: division events are exactly the times where `Γ` is a permutation, so a Hamiltonian process is divisible only if `Γ ≡ 1` |
| `Quantum/InitialDivision` | **divisible at first?** yes when every off-diagonal `Hᵢⱼ ≠ 0`; for a missing link, two-step interference decides unless the balance is zero |
| `Quantum/Interference` | interference as the cross terms of `\|Θ\|²`: `Γ(t) = \|U(t)U(t')†\|² Γ(t') + I(t, t')` |
| `Examples/Triangle` | a real Hamiltonian (the triangle `K₃`) whose process passes through a non-orthostochastic matrix, so it **needs the hidden bit** in dimension 3 |
| `Examples/InitialDivision` | the qubit is divisible exactly up to `π/4`, three sites in a row on no window, five sites with one missing link at first |
| `Examples/Qubit` | a qubit under `H = σₓ` whose process is provably indivisible; its division events are exactly the multiples of `π/2` |
| `Examples/FieldReversal` | **no autonomous law for `Γ`:** reversing the qubit's field before `π/4` leaves `Γ` unchanged up to `π/4` and the later dynamics identical, yet swaps the outcome at `π/2` |
| `Quantum/Memory` | what a process must remember beyond `Γ`: the same `\|BA\|²` for every later `B` iff the same states `ρⱼ` conditioned on each initial configuration; for a fixed future, only their expectations of the evolved projectors `U† Pᵢ U` |
| `Quantum/BohrMemory` | what the future of a Hamiltonian can see: `X` is invisible iff every Bohr-frequency component of `X` has zero diagonal; invisible is more than conserved |
| `Quantum/GenericMemory` | when the future of `H` needs the full memory: with nondegenerate Bohr frequencies and overlapping eigenvectors, invisible ⇔ conserved with zero diagonal; if `\|V\|²` is invertible, nothing is invisible |
| `Examples/QubitMemory` | the memory for a fixed future: with field `σₓ` the qubit only needs `⟨σ_y⟩` of each `ρⱼ`, strictly less than for an arbitrary future |
| `Quantum/Identifiability` | what the transition probabilities fix about `H`: for a generic `H` with known levels, `Γ(t)` at every time fixes `H` up to gauge, energy shift and `H ↦ -H̄` |
| `Quantum/IdentifiabilityLevels` | the levels too: the Bohr frequencies are read off `Γ(t)`, and for levels in general position (an elementary case of Piccard's theorem on Golomb rulers) `Γ(t)` fixes a generic `H` up to gauge, shift and `H ↦ -H̄`, with no hypothesis on `H'` |
| `Examples/RulerQutrit` | three levels `0, 1, 4` (a Golomb ruler) with eigenvectors of `1 - (2/3) J`: any Hermitian `H'` with the same `Γ(t)` is `D H D† + c` or `c - D H̄ D†` |
| `Examples/TiltedQubitMemory` | a qubit in a tilted field (`H₀₁ ≠ 0`, `H₀₀ ≠ H₁₁`) needs the full memory: same future iff column phases |
| `Examples/TriangleMemory` | the memory of the triangle: its future never sees exactly the energy and the circulation, so it needs 4 of the 6 off-diagonal numbers of each `ρⱼ` |
| `Quantum/RealDilation` | **trading ℂ for a hidden bit**: every Hamiltonian process is the marginal of a real orthogonal group on `n × Bool` (Stueckelberg; Barandes); gauge-imaginary Hamiltonians, like the qubit's `σₓ`, need no bit |
| `Quantum/Dilation` | **stochastic-quantum correspondence (finite dimensions)**: every stochastic process is the marginal of a unitary evolution on a larger system; an environment of size `n` suffices and is necessary for reset, and one state suffices iff `Γ` is unistochastic |
| `Quantum/StochasticQuantumTheorem` | **Barandes' theorem in his words**: every process is a subsystem of a unistochastic process, via an explicit real dilation that is continuous in `t` with `U(0) = 1` |
| `Quantum/DensityMatrix` | Barandes' density matrix `Θ diag(p) Θᴴ`: a genuine density matrix whose diagonal is the stochastic distribution |
| `Quantum/Channel` | stochastic readout of quantum channels and a channel realization of any stochastic matrix |
| `Quantum/Measurement` | **the Born rule for arbitrary observables, derived** from pointer-configuration probabilities |
| `Quantum/Observables` | noncommutative observables: expectations as traces, and emergeables `V diag(c) V†` from pointer statistics |
| `Quantum/GeneralMeasurement` | **any measurement**: Kraus operators and POVMs (every POVM is realized by pointer configurations), degenerate observables, repeated measurements, and division events from measurements in any basis |
| `Quantum/Collapse` | **collapse as a division event**: after a measurement, later evolution depends only on the outcome, and interference between outcomes disappears |
| `Examples/MeasuredQubit` | measuring the qubit at `π/4` turns a non-division time into a division event |
| `Quantum/Decoherence` | **decoherence creates division events**: an environment that records the configuration removes interference, with no one reading it; an imperfect record gives an approximate division event, with defect at most `(N − 1) ε / 2`, and `M` accumulating records give `(N − 1) εᴹ / 2` |
| `Examples/DecoheredQubit` | partial decoherence of the qubit: a division event appears iff the record is perfect, and the defect is exactly `\|cos θ\| / 2` |
| `Quantum/ContinuumBorn` | the Born representation on continuous spaces via Markov kernels: localized Born kernels `|(V φ_y)(x)|² dμ(x)` are Markov, agree with the countable case, and can never be the identity on an atomless space |
| `Quantum/BornKernel` | the Born representation on countably infinite configuration spaces: Born weights of a unitary are doubly stochastic, and a unitary evolution gives a kernel process |
| `Quantum/ExchangeSymmetry` | why only bosons and fermions, the algebraic half: the characters of `Sₙ` are trivial or the sign, so relabelings that act by phases make `ψ` symmetric or antisymmetric |
| `Quantum/SharpLimit` | no sharp Born representation on `ℝ`: for the free particle, as the initial Gaussian sharpens, the Born probability of every set of finite length at `t > 0` tends to `0` |
| `ForMathlib/Analysis/FourierIntegrable` | the `L²` Fourier transform agrees with the Fourier integral on `L¹ ∩ L²` |
| `Quantum/SchrodingerEquation` | where the Schrödinger equation comes from: a Born representation that is a continuous one-parameter unitary group is `e^{-itH}` with `H` Hermitian, so the process is a Hamiltonian process |
| `Quantum/IdenticalParticles` | two identical particles: unordered pairs as configurations; the two-boson, two-fermion, `N`-fermion (Slater) and `N`-boson (permanent) processes of a unitary are stochastic |
| `Quantum/Composite` | composite systems: independent systems give product processes; **no signalling** for any local operation, including measurements |
| `Quantum/Circuit` | ordered gate lists, stochastic process at each cut, parallel composition on bit strings and the exact defect of uniform mixing followed by inversion |
| `Quantum/AdaptiveCircuit` | adaptive Kraus instruments, joint transcript and output, discarded records |
| `Examples/DeutschJozsa` | one-query phase-oracle test for constant and balanced functions |
| `Examples/Grover` | reflection on a finite search space, rotation, query bound and recorded input |
| `Examples/FourierCircuit` | little-endian quantum Fourier circuit, controlled rotations, reversal and exact normalized amplitudes |
| `Examples/ModularCircuit` | reversible modular powering with clean scratch and the first-register Born law |
| `Examples/FourierPeaks` | arbitrary-period peak bound and a finite rational continued-fraction scan |
| `Examples/OrderFinding` | one-shot success probability for the measured order |
| `Examples/ShorReduction` | a CRT pairing of bases, the gcd step and a lower bound including rejected random words |
| `Examples/Shor` | a proper divisor with bounded failure and arithmetic cost, plus the effect of recording before the QFT |
| `Examples/Period` | recursive Fourier sum, exact period peaks and the conditional gcd step |
| `Examples/Simulation` | first-order product formula with a total-variation guarantee |
| `Examples/HydrogenVirial` | finite dilations exclude nonnegative eigenvalues, including zero. Every nonnegative shift has dense proper range |
| `Examples/HydrogenNegative` | every negative spectral point is an eigenvalue of finite multiplicity, with only finitely many below each negative cutoff |
| `Examples/HydrogenSturmians` | radial Laguerre equation, angular count and reduction of the spectral problem to fixed-scale tests |
| `Examples/HydrogenForms` | dimension and independence by degree of the Cartesian forms in x, y, z and r |
| `Examples/HydrogenWeights` | integrability of the duals at the nucleus and weak identities by differentiation in the scale |
| `Examples/HydrogenTriangular` | correct each homogeneous form by lower degrees to solve the Sturmian equation |
| `Examples/HydrogenNormalization` | weighted normalization and operator identity on the self-adjoint domain |
| `Examples/HydrogenCompleteness` | totality of tests and duals by Fourier uniqueness, exact hydrogen spectrum and n² spatial multiplicity |
| `Examples/HydrogenResidual` | quantitative exclusion below the hydrogen ground energy |
| `Quantum/CircuitReadout` | selected wires, reversible gates, zero-initialized ancillas and the interference correction to a partial readout |
| `Quantum/Bell` | the CHSH inequality for local hidden-variable models; Tsirelson's bound `2√2`, also for transition probabilities and for local apparatuses' pointers |
| `Examples/Oscillator` | the harmonic oscillator in the number representation: `H eₙ = ω (n + ½) eₙ` is self-adjoint, and its Born process is periodic with period `2π/ω` in every countable configuration basis |
| `Examples/OscillatorPosition` | the oscillator on `L²(ℝ)` in the Hermite basis, acting as `ω (-½ d²/dx² + ½ x²)` on every `p(x) e^{-x²/2}`: its localized Born process on `ℝ` is Markov and `2π/ω`-periodic, returning to `Γ(0)`, which is not the identity |
| `Examples/Hydrogen` | the hydrogen atom `-½Δ - κ/r` on `L²(ℝ³)` is self-adjoint (Kato's theorem), and its localized Born process on `ℝ³` is Markov at every time |
| `Examples/HydrogenSpectrum` | the Bohr levels: every `-κ²/2n²` is an eigenvalue of hydrogen (eigenfunction `e^{-κr/n}(x + iy)ⁿ⁻¹`), and `H ≥ -κ²/2` by completing the square |
| `Examples/HydrogenContinuum` | the continuous spectrum of hydrogen: every `E ≥ 0` is an approximate eigenvalue (Weyl sequences: a plane wave under a bump spread to size `L` and pushed out from the nucleus) |
| `Examples/HydrogenGroundState` | the hydrogen ground state: `e^{-κr}` is in the domain of `-½Δ - κ/r` with eigenvalue `-κ²/2`, via Green's identity for a smoothed `e^{-κr}` and the Schwartz core |
| `Examples/DoubleHadamard` | two Hadamards with and without an intermediate measurement, and the exact defect `1 − 2⁻ⁿ` for two layers on n qubits |
| `Examples/CircuitGates` | Pauli gates and phase-sensitive readout with and without a record |
| `Examples/BellCircuit` | Hadamard and CNOT preparation, joint and single-bit readout in two bases |
| `Examples/BellPair` | a Bell pair: correlations that survive a local change of basis only without a division event |
| `ForMathlib/` | general results we build for Mathlib and upstream ([details](IndivisibleStochasticMechanics/ForMathlib/README.md)) |

## The book

**[Read it online](https://andresdambrosio.github.io/IndivisibleStochasticMechanics/)**
([en español](https://andresdambrosio.github.io/IndivisibleStochasticMechanics/es/)).
*Indivisible Stochastic Mechanics* by **Andrés D'Ambrosio** is a step-by-step course, in
English and Spanish, that explains the physics, the mathematics and the Lean code as the
project grows. The theory is Jacob Barandes'; every chapter credits the source of each
result and marks what is original to this project. Sources are in
[`book/en/`](book/en/README.md) and [`book/es/`](book/es/README.md).

## Building

```bash
# install elan (Lean toolchain manager) once: https://lean-lang.org/install
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Good places to start are the issues labelled
[`good first issue`](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/labels/good%20first%20issue).

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, Philosophy of Physics 3(1) (2025);
  [arXiv:2302.10778](https://arxiv.org/abs/2302.10778)
* J. A. Barandes, *The Stochastic-Quantum Theorem*, [arXiv:2309.03085](https://arxiv.org/abs/2309.03085)
* J. A. Barandes, *Quantum Systems as Indivisible Stochastic Processes*, Stud. Hist. Phil. Sci. (2026);
  [arXiv:2507.21192](https://arxiv.org/abs/2507.21192)
* Related Lean physics effort: [physlib](https://github.com/leanprover-community/physlib)

## License

Code: Apache 2.0 ([LICENSE](LICENSE)). Book: CC BY 4.0 ([book/LICENSE](book/LICENSE)).
