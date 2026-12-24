# Roadmap

**[Research overview in Spanish](book/es/roadmap.md) · [English overview](book/en/roadmap.md) · [Spanish technical proposal](PROPUESTA.md) · [Human review](TRUSTED.md)**

## What the project has established

**Can a single discrete law predict records, compose independent systems
and supply its own clocks and geometry?** We have verified several parts
of that question under different assumptions. Combining them is the
research problem. The long-term goal includes recovering the predictions
of quantum theory and testing whether an additional law yields a measurable
departure. The starting point is [Barandes' correspondence](https://arxiv.org/abs/2309.03085).

Three claims need separate evidence.

1. **Representation.** Show which probabilities a stochastic process and
   a quantum model share, with the initial conditions and readout specified.
2. **Prediction.** From a finite calibration and a sequence of controls,
   generate records for a new sequence. State what information is retained,
   how independent sources compose and what the calculation costs.
3. **New physics.** Specify additional dynamics, recover known limits and
   compare a predicted residual with ordinary noise and regulator error.
   A change of variables alone gives no residual.

### Status by research question

This is the baseline at [`88074d4`](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/tree/88074d43dc75d7f8ff4bc84f39b3e5e71782bd7c).
Counts refer to top-level milestones, with subtasks and transfers excluded.
They measure the scope of the checklist. They do not estimate how close
the project is to a theory of nature.

| Track | Established within the stated model | Open question |
|---|---|---|
| [I](#stage-i-formalize-barandes-published-results) | 25 primary milestones. Finite correspondence in both directions, division events, interference and dilation. | What supplies the joint law of records at several times? Our process conditions on the initial time. |
| [II](#stage-ii-complete-the-dictionary-with-textbook-quantum-mechanics) | 73 primary milestones. Measurement, channels, Bell, infinite-dimensional operators, hydrogen including multiplicities, circuits through QFT and Shor. | What physical assumptions select those processes? Field theory, a continuum limit of the walk and simulation cost have separate tests. |
| [III.0](#iii0-predicting-from-experiments) and [V](#stage-v-without-the-hilbert-space-and-without-complex-numbers) | Five predictive tests, a field-reversal obstruction, memory for specified futures, generic identifiability and a real representation with a bit. | Can an operational update predict composite experiments with independent sources? Which information is equivalent to the original quantum state? |
| [III.1](#iii1-computational-complexity-and-simulation) and [III.3](#iii3-what-can-a-later-observation-reveal) | Sharp error 1/2 at one Fourier cut. A near-maximal division defect can occur in a circuit that cancels. | What do sampling, calibration and finite precision cost? Which records change when an intervention actually occurs? |
| [III.4](#iii4-bell-causality-and-the-limits-of-physical-correlations) | Local and quantum bounds, an excluded PR box and a finite bilocality test. | Can one generate separate records and justify the composition and causal assumptions? |
| [III.6](#iii6-discrete-physics-from-first-principles) | Fourteen discrete milestones through III.6.4.K. Integer walk, prepared source, records, two-source network, timed geometry, unequal clock rates, two monitored clocks, a timed probe, a memory test and sharp memory costs for exact, approximate and sequential queries. | What if the source changes during a wait? What generates links and signs? |
| [III.5](#iii5-from-a-grid-to-detector-probabilities) and [III.2](#iii2-gravity-and-new-predictions) | Continuum reference results in II.3 and timing results in III.6. Chapter 17 supplies a proposed test. | Recover detector probabilities under refinement, then test matter, relativistic consistency and backreaction. The gravity protocol is open. |
| [IV](#stage-iv-community-and-infrastructure) | Reproducible builds, bilingual book, executable examples and a registry of definitions and main statements. | Human review, external replication, documentation and upstream contributions. |

## Recommended sequence

The four-control test now works for a prescribed classical source.
The monitored walk produces its own click record on an external step grid.
Two registers now predict relative counts. A single register now schedules four probe controls.

### 1. Predict a record after an intervention

- [x] **Two intervals, one preparation, four controls** (III.0, III.2,
      III.3, V). [Chapter 13](book/en/13-what-a-process-remembers.md#four-controls)
      extends the fixed-axis predictor to the [chapter 17 source](book/en/17-gravity.md)
      with paired sign records and separate single-kick calibration.
- [x] **Proof and counterexample.** `Examples/FourControls.lean` proves
      the [four laws](book/en/roadmap.md#one-experiment-four-controls),
      equal marginals, the two sufficient moments for the last step and
      the precise degeneracy of the free readout. No general minimality claim.
- [x] **Cost and uncertainty.** `python3 scripts/four_controls.py`
      emits 144 CSV rows including both endpoints, fair resampling and
      zero phase. Complex amplitudes provide a numerical cross-check.
      Lean bounds calibration error. Chapter 13 bounds sampling error
      for independent trials. No gravitational coupling is assumed.

### 2. Build a clock and compare descriptions

- [x] **First clock** (III.6.4.E, III.3). [Chapter 20](book/en/20-pulse-geometry.md#a-four-site-clock)
      derives the first detection law, back-action and the counter distribution.
      The detector is externally scheduled. Active reset is optional.
- [x] **Two clocks** (III.6.4.F). [Chapter 20](book/en/20-pulse-geometry.md#reading-b-when-a-ticks)
      predicts B at a prescribed A count, bounds prediction error including
      calibration, and gives an exact ambiguity under accumulating delays.
- [x] **Join the experiments** (III.6.4.G). [Two ticks](book/en/13-what-a-process-remembers.md#echo-between-two-ticks)
      schedule the intervention and final readout. Independent waits reduce
      echo contrast even with an undisturbed probe. Replaying the duration
      removes this loss for a persistent source.
- [x] **Independent records and a nondividing cut** (III.6.4.H).
      [Chapter 20](book/en/20-pulse-geometry.md#independent-ticks-and-position-memory)
      compares position and channel measurements. One binary test has
      minimax error r/2 if the channel is left unresolved with probability r.
- [x] **Exact memory for additional tests** (III.6.4.I). [Eight labels](book/en/20-pulse-geometry.md#eight-classical-states)
      are necessary even for randomized encoding and sufficient for all
      finite measured paths. Four internal labels suffice with site supplied.
- [x] **Immediate precision** (III.6.4.J). With site supplied, the
      [two queries](book/en/20-pulse-geometry.md#memory-and-precision)
      have optimal errors 1/2, 1/4, (5−√17)/8 and 0 for one to four labels.
- [x] **Sequential precision** (III.6.4.K). [Public histories](book/en/20-pulse-geometry.md#when-errors-accumulate)
      preserve the single-encoding bound. Channel resolution removes future
      error on shared histories. Repeated compression can accumulate error.
- [ ] **Charge for the record.** Restrict decoder access to earlier outcomes
      and count persistent internal labels. Compare with the public-history bound.
      Assess priority against the literature on nonnegative rank, stabilizer
      simulations and [hidden memory](https://arxiv.org/abs/2204.08298).
- [ ] **Let the source evolve during each wait.** Compare with the
      tick-synchronized source and test identifiability from probe records.

### 3. Test composition, cost and scale

These questions can proceed in parallel. Each has its own criterion for
a negative result.

| Work | Deliverable | Decision if it fails |
|---|---|---|
| III.4 + V, composition | Generate the 64 entries of the two-source test and at least one new local setting from one update. Compare independent local memories, the joint rule and a shared real bit. Declare shared data and messages. | A witness separates candidate laws. If all controls agree, state the restricted equivalence and add a phase-sensitive network test. |
| II.4 + III.0–1 + V, resources | Generate the Fourier probe distributions from the circuit and compare memory between gates against permutation, cancelling Hadamard and Clifford controls. Count bits, work, calibration and precision at equal error. | A selector for known distributions gives no simulation speedup. Publish the obstruction or cost at the stated scale. |
| II.3 + III.5–6, continuum | Freeze detector bins and physical time on a two-mode ring, then bound preparation, cutoff, mesh, time step and rounding errors in total variation. | If refinement fails, locate the offending assumption before extending to the oscillator or hydrogen. |

### 4. Test a physical extension

Start the fixed-background clock and the noise controls of III.2 now.
A unification claim additionally needs a common low-energy matter limit,
interactions and field statistics, a dynamical law for causal links,
relativistic consistency, conservation and backreaction. Use the same
parameters across tests. Specify a detector observable, uncertainty and
a rejection criterion before comparison with data. If the residual
vanishes with refinement or can be reproduced by calibrated noise, record
that limit on the proposal.

### Evidence and review

Review the definitions behind each result as it is
used. Start with `GenStochasticProcess`, the dilation and division
definitions, `Experiment`, the Bell source assumptions and the timing model.
At `baa026d`, all 1,035 declarations in [TRUSTED.md](TRUSTED.md) awaited
human sign-off. A successful build checks the formal implications.
Physical interpretation and attribution require review as well.

The detailed backlog below retains work outside this sequence, including
minimal dilations, time homogeneity, topology, thermodynamics, gauge
freedom and community infrastructure. See the [bibliography](book/en/99-references.md)
([español](book/es/99-references.md)) for sources and attribution.

**Legend.** `[x]` marks completion within the stated scope, `[ ]` an
open task and `[→]` a transfer. For claims about formal results, follow
the named declaration and its hypotheses. The proposed experiments above
are indexed here for planning and do not add to the milestone counts.
The stage numbers group topics. III and V overlap, and IV runs throughout.

---

## Stage I: Formalize Barandes' published results

### I.1 Foundations (book ch. 3–5)
- [x] Probability distributions; evolution under Mathlib's `Matrix.colStochastic`
- [x] Generalized stochastic processes `Γ(t ← 0)`, division events, (in)divisibility
- [x] Born representations `Γᵢⱼ = |Θᵢⱼ|²`, unistochastic matrices
- [x] Unistochastic ⇒ stochastic (columns of a unitary are unit vectors)

### I.2 Quantum → stochastic (book ch. 5–6)
- [x] A unitary evolution `U(t)` with `U(0) = 1` induces a generalized stochastic process
- [x] Example: a qubit under `H = σₓ` whose process is indivisible (`π/4` is not a division event)
- [x] Qubit: no `t' ∈ (0, π/2)` is a division event, and `π/2` is one; the division events
      are exactly the multiples of `π/2` (`isDivisionEvent_iff_exists_nat`, book ch. 6).
      *Known:* a special case of Pimenta's characterization of divisible two-configuration
      dynamics ([arXiv:2505.08785](https://arxiv.org/abs/2505.08785))
- [x] Hamiltonian evolution `U(t) = exp(-itH)` via Mathlib's `NormedSpace.exp`: unitary,
      group law, induced process; the qubit's `U` is `exp(-itσₓ)` (book ch. 5–6)
- [x] Density matrix `ρ(t) = Θ(t) diag(p₀) Θ(t)†` with `pᵢ(t) = ρᵢᵢ(t)`, and it is a genuine density matrix
- [x] Generic Hamiltonian dynamics are indivisible (`Quantum/HamiltonianDivision`, book
      ch. 4 and 6): a time `t' ≥ 0` is a division event iff `Γ(t')` is a permutation matrix
      (`ofHamiltonian_isDivisionEvent_iff`), so a Hamiltonian process is divisible iff
      `Γ ≡ 1`, and every other one is indivisible (`ofHamiltonian_isIndivisible_iff`).
      Ingredients: recurrence of `exp(-itH)`, compactness, and Barandes' lemma that a
      stochastic matrix with a non-negative inverse is a permutation
      ([arXiv:2507.21192](https://arxiv.org/abs/2507.21192) §2.2, footnote 7). *Related:*
      the classical reduction of a unitary dynamics loses P-divisibility (Benatti,
      Chruściński, Nichele, PRA 110, 052212 (2024),
      [arXiv:2405.05794](https://arxiv.org/abs/2405.05794)). *Candidate original:* the
      exact characterization, for our definition of division event. Example: the
      triangle's division events are the multiples of `2π/3` (`Triangle.isDivisionEvent_iff`)

### I.3 Stochastic → quantum: the Stochastic-Quantum Theorem (book ch. 8)
- [x] The marginal of a unitary on system ⊗ environment is stochastic
- [x] Every stochastic matrix has a unitary dilation (environment `Option n`)
- [x] **Flagship theorem, first version:** transition matrices are stochastic at all times
      iff at all times they are unitary marginals
      (`forall_mem_colStochastic_iff_exists_isUnitaryDilation`)
- [x] Every stochastic matrix has a Born representation `Θᵢⱼ = √Γᵢⱼ` (`isBornRep_sqrt`, issue #3)
- [x] Strengthen the dilation: `U(0) = 1`, and `U(t)` continuous in `t` when `Γ(t)` is
      (`exists_continuous_isUnitaryDilation`, `Quantum/StochasticQuantumTheorem`). The
      dilation `rotDilation` is an explicit real formula, so it is continuous in `Γ`.
      Barandes notes `U(0) = 1` can be arranged (arXiv:2309.03085, footnote 13).
      *Candidate original:* the explicit continuous construction
- [x] Smaller environments: an environment of size `n` always suffices
      (`exists_isUnitaryDilation_self`, total dimension `N²`), and none suffices iff `Γ` is
      unistochastic (`isUnistochastic_iff_exists_isUnitaryDilation_unit`), which fails for
      `nonUnistochastic` (issue #5). [Barandes, eqs. 42–43 and 50](https://arxiv.org/abs/2608.04354)
      credits Gopalkrishnan for the improved total dimension `N²`.
- [x] **Optimal universal environment size** (ch. 8). For a fixed initial environment
      of size `m`, each row of Γ sums to at most `m`
      (`IsUnitaryDilation.row_sum_le_card`). A reset to one output has a row sum
      of `N`, so `N` is necessary in the worst case (`IsUnitaryDilation.card_le_of_reset`).
      This concerns one matrix and allows all column-stochastic inputs.
- [x] Barandes' exact statement, "every indivisible stochastic process can be regarded
      as a subsystem of a unistochastic process" (arXiv:2309.03085 §4.1, eq. 69):
      `exists_isUnistochasticProcess_isSubsystem`. *Difference:* our processes are
      conditioned on `t = 0` only, and the environment starts in a fixed state
- [→] Gauge freedom: moved to Stage V

### I.4 Quantum phenomena from the stochastic side
- [x] Interference as the cross terms of `|Θ|²` (`Quantum/Interference`, book ch. 6):
      `Γ(t) = |U(t) U(t')†|² Γ(t') + I(t, t')`, and no interference after `t'` makes `t'` a
      division event. The qubit's interference from `π/4` to `π/2` is `-1/2`
- [x] Collapse as the creation of division events (book ch. 10)
- [x] Decoherence as the creation of division events (book ch. 10)
- [x] Composite systems: independent systems give the product process, and common division
      events survive (book ch. 11)
- [x] No signalling: local unitaries on one system do not change the other's statistics
- [x] Entanglement, stochastically: a Bell pair's correlations survive a local change of
      basis only without a division event (book ch. 11)
- [x] Noncommutative observables from the Hilbert-space representation
      (`Quantum/Observables`, book ch. 9): expectations are traces `tr(A ρ(t))`
      (arXiv:2302.10778 eq. 18); an ideal measurement in basis `V` has expected reading
      `⟨ψ, V diag(c) V† ψ⟩` (an *emergeable*, §4.1); for the qubit, `U(π/4)† σ_z U(π/4) = σ_y`
      does not commute with `σ_z`
- [→] The role of complex numbers: moved to Stage V

## Stage II: Complete the dictionary with textbook quantum mechanics

All 73 primary milestones in II.1–II.4 are complete. Items explicitly
moved to later stages remain there. Human review is tracked in [TRUSTED.md](TRUSTED.md).

The milestones distinguish four scopes of increasing difficulty.

1. **Finite dimensions, closed systems:** unitary evolution. *(Stage I, done.)*
2. **Finite dimensions, everything else:** density matrices, quantum channels, measurement
   of arbitrary observables (POVMs), composite systems. Mathlib has what we need.
3. **Infinite dimensions:** particles in ℝ³, unbounded observables like position,
   momentum and energy. The supporting infrastructure is in
   [ForMathlib](IndivisibleStochasticMechanics/ForMathlib/README.md).
   Upstream contributions are tracked in Stage IV.
4. **Fields:** QFT. See Stage III.

The [quantum computing track](#ii4-quantum-computing) branches off after II.1.
It can proceed independently of the continuum work. Stage II asks whether ISM
reproduces circuit outputs, [Stage III](#iii1-computational-complexity-and-simulation)
tests what a simulator needs to retain and what it costs to generate the outputs.
Stage V asks which parts generalize beyond these circuits.

### II.1 Finite dimensions, everything else (book ch. 7, 9, 10, 11)
- [x] Barandes' density matrix is a density matrix whose diagonal is the stochastic distribution
- [x] Quantum channels (Kraus form) induce stochastic matrices
- [x] Every stochastic matrix is induced by a quantum channel (classical Kraus operators)
- [x] Every non-degenerate observable admits an ideal (von Neumann) measurement interaction
- [x] **Born rule for arbitrary observables, derived:** pointer-configuration probabilities
      equal `‖⟨v a, ψ⟩‖²`
- [x] Degenerate observables (projectors of higher rank): spectral projectors form a Kraus
      family, with Born rule `‖P_b ψ‖² = ∑_{a : f a = b} |⟨v_a, ψ⟩|²` (Lüders measurement,
      `Quantum/GeneralMeasurement`, book ch. 9)
- [x] Non-ideal measurements and POVMs: any measurement interaction has Kraus operators
      `K_b`, the pointer reads `b` with probability `⟨ψ, K_bᴴ K_b ψ⟩`, and **every POVM is
      realized by pointer configurations** (`exists_measurement_of_isPOVM`; Naimark, 1940)
- [x] **Collapse, derived:** after evolve–measure–evolve, `P(i, a | j) = |(W v_a)ᵢ|² · |⟨v_a|U|j⟩|²`;
      later evolution depends only on the recorded outcome (`collapse_apply`)
- [x] Measurement removes interference: `Γ_sys = |W V|² · |Vᴴ U|²`
- [x] **Collapse as a division event:** measuring the configuration at `t₁` makes `t₁` a
      division event, for any unitary dynamics (`measuredAt_isDivisionEvent`); for the qubit,
      measuring at `π/4` turns a non-division time into a division event
- [x] Division events from measurements of arbitrary observables (`V ≠ 1`), and repeated
      measurements: an ideal measurement in any basis makes its time a division time of
      system ⊗ pointer (`IsIdealMeasurement.isDivisionTime`; more generally any measurement
      with rank-one Kraus operators); two measurements in sequence give Wigner's formula
      `(K₂_c W K₁_b U)ᵢⱼ`, and a repeated Lüders measurement gives the same outcome
- [x] **Decoherence:** an environment that records configurations perfectly creates a
      division event, with no one reading it (`recordedAt_isDivisionEvent`); the general
      formula weights interference by the overlaps of the records
- [x] Partial decoherence of the qubit: swap probability `(1 + cos θ)/2`, and `π/4` is a
      division event iff the record is perfect
- [x] **Approximate division events** (ch. 10): `divisionDefect`, zero iff
      division event; a record with overlaps `≤ ε` gives defect `≤ (N − 1) ε / 2`, attained
      by the qubit (`|cos θ| / 2`) (book ch. 10). Related to `qCor`: Barandes, Hasan and
      Kagan's `qCor(t ← t' ← t₀)` is our interference matrix, and small `qCor` bounds the
      defect (`ofUnitary_divisionDefect_le_of_interference`). The relation to the RHP measure
      of quantum CP-divisibility is moved to Stage III (open systems). Background: Barandes, Hasan and
      Kagan say division events "are often only approximate or effective" and hold up to
      "some given level of precision", but give no measure (PRA 114, 022208 (2026),
      [arXiv:2512.18105](https://arxiv.org/abs/2512.18105) §3.1; their discrepancy `qCor`,
      eqs. 19–20). RHP divisibility measure: Rivas, Huelga, Plenio, PRL 105, 050403 (2010).
      The fixed-pair optimization is precisely Le Cam's directed deficiency
      ([Mariucci, Def. 2.5](https://arxiv.org/abs/1605.03301)). See III.3 for
      the distinction from a prescribed intervention.
- [x] Continuous decoherence: records that build up, and division events that become exact
      only in the limit. With `M` independent records the overlap is a product, so the
      defect is at most `(N − 1) εᴹ / 2 → 0` (`recordedAt_divisionDefect_le_pow`;
      Joos–Zeh, 1985)
- [x] Composite systems and a Bell pair (book ch. 11)
- [x] No signalling for any local operation (unitary on system + own ancilla), in particular
      local measurements with an apparatus (book ch. 11)
- [x] CHSH inequality for local hidden-variable models, Tsirelson's bound `2√2`, and the
      Bell pair reaching it (book ch. 11)
- [x] Tsirelson's bound stated directly for the transition probabilities of a composite
      process (any unitary preparation, local unitaries, `±1` outcomes)
- [x] Bell/CHSH with explicit local measurement apparatuses (ch. 9): the pointers'
      distribution equals rotate-then-read, Tsirelson holds, and the Bell pair reaches `2√2`

### II.2 Infrastructure for infinite dimensions (in `ForMathlib/`, to be upstreamed)
- [x] Spectral measures; the spectral theorem for unbounded self-adjoint operators, following
      von Neumann's Cayley-transform proof:
  - [x] A. the Cayley transform `U = (H - i)(H + i)⁻¹` is unitary, `1` is not an eigenvalue,
        and `U` determines `H` (`ForMathlib/Analysis/Cayley.lean`)
  - [x] B. the functional calculus `f(H)` for `f ∈ C₀(ℝ)`, through Mathlib's continuous
        functional calculus for `U`: a `*`-homomorphism with `‖f(H)‖ ≤ ‖f‖∞`, sending
        `1/(x + i)` to `(H + i)⁻¹` (`ForMathlib/Analysis/SpectralTheorem.lean`)
  - [x] C. spectral measures `μₓ` with `∫ f dμₓ = ⟪x, f(H) x⟫` (Riesz–Markov–Kakutani),
        finite with `μₓ(ℝ) ≤ ‖x‖²` (`IsSelfAdjoint.spectralMeasure`)
  - [x] D1. bounded continuous calculus `f(H)` (`IsSelfAdjoint.fb`); `e^{-itH}` from it is
        Stone's group (`IsSelfAdjoint.exists_generator_eq_fb`)
  - [x] D2. bounded Borel functional calculus (`IsSelfAdjoint.borel`, multiplicative) and the
        projection-valued measure `E(A) = 1_A(H)` with `⟪x, E(A) x⟫ = μₓ(A)`, `μₓ(ℝ) = ‖x‖²`
        (`ForMathlib/Analysis/BorelCalculus`)
  - [x] E. `H = ∫ λ dE(λ)`: `x ∈ dom H ↔ ∫ λ² dμₓ < ∞`, with `‖H x‖² = ∫ λ² dμₓ` and
        `⟪x, H x⟫ = ∫ λ dμₓ` (`IsSelfAdjoint.mem_domain_of_integrable`,
        `norm_map_sq_eq_integral`, `inner_map_eq_integral`). The Borel calculus is for real `φ`
        (complex `φ` by `Re φ + i Im φ` is not formalized; unbounded `φ(H)` beyond `H` itself
        is not either)
- [x] Stone's theorem, hard half: a self-adjoint `H` generates unitaries `U t = exp(−itH)`
      with generator `−iH` (`ForMathlib/Analysis/Stone`,
      `StronglyContSemigroup.exists_unitary_of_isSelfAdjoint`), via Hille–Yosida
- [x] Stone's theorem, converse: the generator of a unitary C₀ semigroup is `−iH` with `H`
      self-adjoint (`StronglyContSemigroup.exists_isSelfAdjoint_of_unitary`)
- [x] Strongly continuous (C₀) semigroups, basics (`ForMathlib/Analysis/StronglyContSemigroup`):
      exponential bound, continuity, `exp(tA)`, the generator and its commutation with `T t`
- [x] C₀ semigroups: the generator is densely defined and closed
- [x] C₀ semigroups: Hille–Yosida, necessary half (`l − A` is invertible above the growth
      bound, inverted by the Laplace transform of the orbit)
- [x] C₀ semigroups: the resolvent bound `‖R(l)‖ ≤ M / (l − ω)`
- [x] C₀ semigroups: the converse (generation) half of Hille–Yosida (Yosida approximations),
      in general: power bounds `‖R(l)ⁿ‖ ≤ M / lⁿ` give `‖T t‖ ≤ M`, and rescaling gives
      `M e^{ωt}` (`StronglyContSemigroup.exists_generator_eq_add`), without renorming; and
      conversely every C₀ semigroup satisfies the power bounds
      (`StronglyContSemigroup.norm_resolvent_iterate_le`)
- [x] Density operators on Hilbert spaces (`ForMathlib/Analysis/DensityOperator`): the trace
      of a positive operator is basis-independent, the Born rule in any basis, and unitary
      channels and channels with finitely or countably many Kraus operators preserve density
      operators
- [x] Trace-class operators (the span of positive operators with finite trace) and the trace
      as a basis-independent linear functional (`ForMathlib/Analysis/DensityOperator`)
- [x] The polar decomposition `T = V |T|`, and the equivalence of our trace class with the usual
      definition `tr √(T* T) < ∞` (`ContinuousLinearMap.mem_traceClass_iff`)
- [x] The trace norm `‖T‖₁ = tr |T|`: triangle inequality, homogeneity, `‖T‖₁ = 0 → T = 0`,
      and `|tr T| ≤ ‖T‖₁`
- [x] Trace class is a left ideal with `‖A T‖₁ ≤ ‖A‖ ‖T‖₁`, and expectation values
      `|tr (A ρ)| ≤ ‖A‖` for density operators
- [x] Completeness of trace-class operators under the trace norm
      (`ContinuousLinearMap.exists_tendsto_traceNorm`), with `‖T‖ ≤ ‖T‖₁`
- [x] The identification of the dual of the trace class with the bounded operators:
      `φ T = tr (A T)` with `‖A‖ = ‖φ‖` and `A` unique
      (`ContinuousLinearMap.exists_eq_trace_mul`), via the density of finite-rank operators

### II.3 Infinite dimensions, physics

- [x] Continuous configuration spaces (ℝ, ℝ³) using Mathlib's measure theory and
      Markov kernels (`ProbabilityTheory.Kernel`): `KernelProcess`, division events, and
      the theorem that on finite spaces they agree with the matrix definitions
      (`Stochastic/Kernel.lean`, book ch. 13)
- [x] The Born representation `Γ = |⟪e i, U t (e j)⟫|²` on countably infinite configuration
      spaces: doubly stochastic, and a `KernelProcess` (`Quantum/BornKernel.lean`)
- [x] Localized Born kernels on continuous spaces (`Quantum/ContinuumBorn.lean`): for any unitary
      on `L²(X, μ)` and localized states `φ_y`, `|(V φ_y)(x)|² dμ(x)` is a Markov kernel; it
      agrees with the countable Born representation, and on an atomless space it is never the
      identity (`ISM.localBornKernel_ne_id`), so `Γ(0)` must be smeared
- [x] The sharp Born representation on `ℝ` does not exist as a limit (`Quantum/SharpLimit`,
      book ch. 16): for the free particle, the Born probabilities at `t > 0` of every set of
      finite length tend to `0` as the initial Gaussian sharpens
      (`ISM.FreeGaussian.tendsto_bornMeasure_freeGroup_gaussState`): the mass escapes to
      infinity. Along the way, the `L²` Fourier transform agrees with the Fourier integral on
      `L¹ ∩ L²` (`MeasureTheory.fourier_toLp_eq_of_integrable`, `ForMathlib/`)
- [x] Where does the Schrödinger equation come from? (`Quantum/SchrodingerEquation`, book
      ch. 5): a Born representation that is a continuous one-parameter unitary group is
      `e^{-itH}` with `H` Hermitian (`ISM.exists_isHermitian_eq_hamiltonianEvolution`; Stone in
      infinite dimensions), and `Γ(t)` then fixes a generic `H` up to its three symmetries. The
      principle is time homogeneity of `Θ`, not a law for `Γ`. Why time homogeneity: moved
      to Stage III
- [x] Worked system: spin-½ in a field (the qubit, `Examples/Qubit.lean`, `H = σₓ`)
- [x] Worked system: the harmonic oscillator in the number representation, `H eₙ = ω (n + ½) eₙ`
      self-adjoint via a diagonal unitary group and Stone (`ISM.exists_oscillator`,
      `Examples/Oscillator.lean`); its Born process is `2π/ω`-periodic in every countable basis
- [x] Worked system: the oscillator in the position representation: the Hermite functions are
      a Hilbert basis of `L²(ℝ)` (`hermiteBasis`, `ForMathlib/Analysis/HermiteBasis.lean`),
      `H hₙ = ω (n + ½) hₙ` is self-adjoint on `L²(ℝ)`, and its localized Born process on `ℝ`
      is Markov and `2π/ω`-periodic, returning to `Γ(0) ≠ id`
      (`Examples/OscillatorPosition.lean`)
- [x] Identify the oscillator's `H` with the differential operator: the Hermite functions are
      eigenfunctions of `-½ d²/dx² + ½ x²` (`hermiteBasis_eigenfunction`), and `H` acts as
      `ω (-½ d²/dx² + ½ x²)` on every `p(x) e^{-x²/2}` (`ISM.exists_oscillator_position_oscDiff`)
- [x] The `p(x) e^{-x²/2}` form a core for the oscillator: `H` is the closure of the
      differential operator on them (`HilbertBasis.hasSum_eigen`)
- [x] The Kato–Rellich theorem (`LinearPMap.isSelfAdjoint_add`,
      `ForMathlib/Analysis/KatoRellich.lean`), with the basic criterion for self-adjointness
- [x] Self-adjoint multiplication operators on `L²(μ)` (`MeasureTheory.exists_isSelfAdjoint_mul`,
      `ForMathlib/Analysis/MultiplicationOperator.lean`)
- [x] The free Hamiltonian `-½Δ` on `L²(V)`, `V` finite-dimensional (e.g. `ℝ³`): self-adjoint,
      domain `H²`, equal to `-½Δ` on Schwartz functions
      (`MeasureTheory.exists_freeHamiltonian_laplacian`, `ForMathlib/Analysis/FreeHamiltonian.lean`)
- [x] Kato's theorem: `-½Δ + W` self-adjoint for `W ∈ L² + L^∞` in dimension `≤ 3`
      (`MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add`,
      `ForMathlib/Analysis/SchrodingerOperator.lean`)
- [x] Worked system: the hydrogen atom `-½Δ - κ/r` is self-adjoint on `L²(ℝ³)`, and its
      localized Born process is Markov (`ISM.exists_hydrogen`, `Examples/Hydrogen.lean`)
- [x] Schwartz functions are a core for `-½Δ` and for `-½Δ + W`
      (`MeasureTheory.exists_schwartz_tendsto_freeHamiltonian`)
- [x] The hydrogen ground state: `e^{-κr}` is an eigenfunction with energy `-κ²/2`
      (`ISM.Hydrogen.exists_hydrogen_ground_state`, `Examples/HydrogenGroundState.lean`)
- [x] The Bohr levels: every `-κ²/2n²` is an eigenvalue, with eigenfunction
      `e^{-κr/n} (x + iy)ⁿ⁻¹` (`ISM.Hydrogen.exists_hydrogen_excited_states`,
      `Examples/HydrogenSpectrum.lean`)
- [x] The bottom of the spectrum: `H ≥ -κ²/2`, by completing the square
      (`ISM.Hydrogen.exists_hydrogen_lower_bound`)
- [x] **Continuous spectrum** (ch. 16). For κ > 0 and E ≥ 0, `H − E` is injective
      with dense proper range, including at zero. Combine Weyl vectors
      (`Examples/HydrogenContinuum`) with the virial theorem by finite dilations
      (`Examples/HydrogenVirial`, `Model.continuous_spectrum`). This is the operator
      definition of continuous spectrum. Absolute continuity is a separate question.
- [x] **Completeness of the hydrogen spectrum** (ch. 16 §5). For κ > 0,
      `ISM.Hydrogen.Model.spectrum` proves the spectrum is exactly
      `{-κ²/(2n²) : n ≥ 1} ∪ [0, ∞)` with spatial multiplicity n².
      `HydrogenNegative` identifies negative spectral points with eigenvalues.
      `HydrogenForms` counts homogeneous forms in x, y, z and r.
      `HydrogenWeights` and `HydrogenTriangular` solve the weak equation
      at every positive scale by correcting lower degrees.
      `HydrogenNormalization` proves weighted orthogonality and domain membership.
      `HydrogenCompleteness` proves totality of both families by Fourier uniqueness and
      supplies `Coulomb.sturmians` to the reduction in `HydrogenSturmians`.
      The Cartesian basis need not have definite angular momentum.
- [x] Identical particles, two of them: unordered pairs as configurations, and the
      two-boson and two-fermion processes are stochastic (`Quantum/IdenticalParticles.lean`,
      book ch. 13)
- [x] `N` identical fermions: the Slater-determinant process is stochastic
      (`ISM.slaterMatrix_mem_colStochastic`)
- [x] `N` identical bosons: the permanent process is stochastic
      (`ISM.boseMatrixN_mem_colStochastic`)
- [x] Why only bosons and fermions, algebraic half (`Quantum/ExchangeSymmetry`, book ch. 14):
      the one-dimensional characters of `Sₙ` are trivial or the sign
      (`ISM.monoidHom_perm_eq_one_or_sign`), so a wavefunction on ordered tuples whose
      relabelings act by phases is symmetric or antisymmetric
      (`ISM.exchange_symmetric_or_antisymmetric`). The topological half (the fundamental group
      of the configuration space is `Sₙ` for `d ≥ 3`, the braid group for `d = 2`; Leinaas and
      Myrheim 1977) is cited, not formalized: moved to Stage III
- [x] Bell, CHSH and the Tsirelson bound, formally verified

### II.4 Quantum computing

**Can a register have a definite bit string at each instant and still exhibit
quantum interference?** Start with one qubit and two Hadamards. Then prove the
output law for a circuit of any size. Use the column convention of ch. 3 throughout.
See [chapter 18](book/en/18-quantum-computing.md)
([español](book/es/18-quantum-computing.md)) for the first results.

- [x] **Two Hadamards** (`Examples/DoubleHadamard`, ch. 1, 6, 10 and 18).
      The coherent transition matrices are `I, J, I` with every entry of `J`
      equal to ½. Gatewise sampling gives `J² = J`. No matrix Δ satisfies
      `Δ J = I` (`no_factor`, `not_division`). An ideal computational-basis
      measurement makes the middle cut divide and gives uniform outputs
      even after discarding the record (`measured`).
- [x] **Unitary circuit prefixes** (`Quantum/Circuit`). Gate lists in execution
      order compose by reversed matrix multiplication (`prefixMatrix_append`).
      The Born process holds its last prefix between gates and after the end.
      `process_nat` gives the output law for every basis input, and `division_iff`
      reduces division at an integer cut to factorization at later integer cuts.
- [x] **Parallel Hadamards** on bit strings. Wire zero comes first. `Circuit.onHead`
      tensors a gate with an operation on the remaining wires. `layer_flat` and
      `layer_square` give uniform mixing and cancellation for all register sizes.
- [x] **Gates and registers** (ch. 18). `Circuit.place`, `onWire` and `pairSplit`
      implement wire selection. `permutation_mul` gives reversible composition.
      `CircuitGates` bundles Pauli X/Y/Z and phase gates with unitarity proofs.
      `HZH` gives the bit flip. For arbitrary phase θ the final return probability
      is `(1 + cos θ)/2` without a record and ½ with one. CNOT is the unitary
      of the classical controlled permutation (`BellCircuit.cnot_eq`).
- [x] **Circuit correspondence with partial readout** (ch. 18). Prepare ancillas
      in zero, include preparation in the first block and sum over hidden outputs
      (`Circuit.readout_apply`, `readout_stochastic`). At each visible entry
      composing full Born tables before marginalizing is exact iff the summed
      interference vanishes (`readout_append`, `readout_exact_iff`).
- [x] **Entanglement and readout** (ch. 11, 18). `BellCircuit.prepare_eq`
      recovers the chapter 11 preparation. For input 00, `output` and `recorded`
      give both joint laws in two bases. The first bit alone stays uniform
      (`first_bit`, `first_bit_recorded`).
- [x] **Adaptive circuits** (`Quantum/AdaptiveCircuit`). `Plan` branches on recorded
      Kraus indices. `evolve_eq` and `complete` use tree induction. `joint` gives
      the record and final outcome, `discard` the stochastic marginal. Coarse
      records can be obtained by summing finer branches. No hidden path law.

**Algorithm milestones** (ch. 18, modules in `Examples/`).

- [x] **Deutsch–Jozsa** (`DeutschJozsa`). One phase query between two layers.
      `constant` and `balanced` give exact zero-string probabilities. The book
      distinguishes deterministic exact from randomized classical queries.
- [x] **Grover search** (`Grover`). `reduce` and `marked` give the probability
      after k iterations on a finite set via the two-class rotation. `cost`
      and `near_peak` bound queries and error. `recorded` covers a uniform
      mixture followed by any unitary without feedback.
- [x] **Quantum Fourier transform and Shor** (ch. 18). For a composite D,
      find a proper divisor. See [Shor, §§3–5](https://arxiv.org/abs/quant-ph/9508027).
      `FourierCircuit` verifies the gate list including reversal. `ModularCircuit`
      verifies reversible modular translations, swaps, clean scratch and the Born
      marginal. `Period` handles exact peaks. `FourierPeaks` bounds nearest bins
      for arbitrary orders and proves a finite continued-fraction cutoff.
      `OrderFinding` proves one-shot order recovery. `ShorReduction` pairs bases
      by CRT and includes the gcd and rejected draws. `Shor.shor` bounds failure
      by exp(−t) after at most 16(d+1)²t independent trials for d input bits.
      `Shor.total_cost` counts exact rotations, controlled modular translations,
      swaps, wire permutations and classical arithmetic operations. Elementary
      synthesis, noise and recursive prime decomposition are outside this model.
- [x] **Quantum simulation** (`Simulation`). `qubit`, `simulate` and `precision`
      give exact qubit slicing and a first-order bound in column TV for any
      finite sum of Hermitian terms. Count one exact exponential per local
      term per slice. Elementary gate synthesis is outside that cost model.
- [x] **Extend the bilingual circuit chapter** with a worked search, cost
      conventions, limitations and exercises (ch. 18).

## Stage III: Extend the theory (open research)

- [ ] Relativity and quantum field theory: what is the configuration space of a field,
      and how is Lorentz invariance guaranteed?
- [→] Locality: the assumptions and tests of Barandes' proposal are now in III.4.
- [ ] Multi-time statistics: the theory leaves multi-time joint probabilities
      unspecified. Should they be fixed, and would fixing them change predictions?
- [ ] Open systems and thermodynamics: link to non-Markovian dynamics and CP-divisibility,
      including how `divisionDefect` relates to the Rivas–Huelga–Plenio measure
- [ ] Which indivisible processes are "physical"? If only a subclass, there may be new physics
- [x] **Divisible at first** (`Stochastic/FiniteHorizon`, `Quantum/InitialDivision`,
      `Examples/InitialDivision`, [ch. 6](book/en/06-indivisible-qubit.md#divisible-at-first)).
      If all off-diagonal `Hᵢⱼ` are nonzero, a Hamiltonian process is divisible on some
      `[0, T]`. For a missing link the sign of `twoStepBalance` decides. The qubit's window
      `[0, π/4]` is known in substance ([Pimenta, §V.3](https://arxiv.org/abs/2505.08785)).
      *Candidate original:* the criterion, after a short literature search.
- [ ] **Balance zero and the size of the window.** Decide the case `twoStepBalance = 0`
      (four sites with one missing link: the next order is positive on paper) and bound `T`
      from below in terms of `H`. Ask the authors of
      [arXiv:2405.05794](https://arxiv.org/abs/2405.05794) and
      [arXiv:2505.08785](https://arxiv.org/abs/2505.08785) about prior work.
- [ ] **Minimal environment for a given matrix** (I.3). Prove that the maximum
      row sum is attainable for deterministic maps by labelling each preimage.
      More generally assign distinct environment labels to nonzero entries
      within each output row, bounding the size by the largest row support.
      Contrast with the bistochastic, non-unistochastic example of ch. 8, where
      every row sums to one. Formalize why two labels are necessary and sufficient. Separately, can a
      continuous dilation starting at identity always use just `N` environment states?
- [→] No autonomous law for Γ: moved to Stage V
- [ ] Time homogeneity: why should the Born representation of physical processes be a
      continuous one-parameter group, which is what yields the Schrödinger equation
      (`Quantum/SchrodingerEquation`)?
- [ ] Topology of identical particles: formalize that the fundamental group of the
      configuration space of `N` identical particles in `ℝᵈ` is `Sₙ` for `d ≥ 3` and the braid
      group for `d = 2` (anyons), after Leinaas and Myrheim (1977). Needs fundamental groups
      that Mathlib does not have yet

### III.0 Predicting from experiments

See the [research note in Spanish](PROPUESTA.md). Run
`python3 scripts/check_predictive_memory.py` for the finite checks below.
All five tests below are verified for their stated experiment classes.
Generating composite predictions from a common autonomous update is open.
Estimating test probabilities from finite data belongs to III.3.

**Target.** Given a preparation and a sequence of laboratory controls, predict
a final record. Allow a finite calibration and specify its cost. Supplying the
answer for each sequence as an input would leave the problem unsolved.
[Barandes](https://arxiv.org/abs/2602.01043) distinguishes the ontology from
its Hilbert-space representation. Here we also ask which mathematical objects
the calculation itself requires.

- [x] **Fix the allowed experiments** (`Stochastic/Experiment`, ch. 13).
      A preparation, any finite word of total controls and a final finite
      readout define one test. `same_run` and `reduced_run` give a well-defined
      evolution on equivalence classes. `necessary` shows that every exact
      predictor must separate distinct classes. Selection is a separate,
      partial operation in the qubit example. Alternative tests are performed
      on fresh preparations.
- [x] **Construct a finite description for the fixed-axis qubit** (ch. 13).
      In `Examples/PredictiveQubit` the probability of zero now and after one
      reference quarter turn suffices (`prepare_tests`, `same_iff`). Every
      single word with binary readout fails on some pair (`one_test`).
      The disk and rotation rule are inputs. The predictor uses real arithmetic
      with signed coefficients. Compare [predictive state representations](https://papers.neurips.cc/paper/1983-predictive-representations-of-state.pdf)
      and [gate set tomography](https://arxiv.org/abs/1310.4492).
- [x] **Test the controlled qubit.** `reversal` and `rational_turn` check
      opposite turning directions and exact inversion. `forget_law` mixes
      future branches, `conditional` requires positive probability, and
      reset prepares either configuration. In `Examples/PredictiveComparison`,
      `column_run` checks the quantum reference on all words. `same_field_iff`
      connects to `QubitMemory` and `enlarged` uses `Quantum/Memory` to show
      that unrestricted unitary continuations defeat the two tests. Deriving
      the disk and rotation law from stochastic principles remains open in V.
- [x] **What does positivity cost?** For the rational rotation (3/5, 4/5)
      from zero, the minimum number of hidden states for the first K exact
      terminal probabilities lies between K−1 and K for K positive. This uses
      one time-homogeneous stochastic matrix and fixed preparation and readout
      (`Predictive.markov_bound`, `clock`). The proof combines Cayley–Hamilton
      and `stochastic_period`, following the spectral method of
      [Wolf and Pérez-García](https://arxiv.org/abs/0901.2542). At fixed m,
      `positive_gap` gives an existential error floor for bounded readouts.
      `denominator` and `fraction` give the exact denominator 5^k. The specified
      input and turn require no fitted parameters. `precision_budget` bounds
      error from two calibrated initial probabilities and per-step rounding.
      Explicit rates for the gap and sampling cost remain open (III.1, III.3).
      Compare sequential records in [Fanizza et al.](https://arxiv.org/abs/2209.11225).
- [x] **Test a composite circuit** (`Examples/FourierMemory`, ch. 13).
      For N a power of two and order dividing N/2, probe inputs 0 and N/2
      before the Hadamards. The full laws agree before Fourier (`same_cut`).
      Exactly the multiples of N/r and the odd bins survive respectively
      (`support_zero`, `support_high`). For modulus 15 and base 2, N = 256
      (`fifteen`). The optimal common stochastic postprocessing has worst-case
      TV error 1/2 (`half_error`, `attain_half`). One extra bit selects the
      two known laws (`bit_iff`). The cost of generating the laws is separate.
      Shor starts at zero. The second input tests the circuit. III.4 and III.6
      now test one signed composition rule with independent Bell settings.

**Success criteria.** Report separately whether a prediction uses only
operational data, whether its state reconstructs all quantum information
accessible to the allowed tests, and what resources it saves. A new physical
prediction requires a further law and a test that separates it from the
reference theory. A proof that a proposed memory cannot suffice also counts.

### III.1 Computational complexity and simulation

**What does a definite configuration buy us computationally?** For 300 qubits
one configuration takes 300 bits, a dense state vector has `2³⁰⁰` complex entries
and a full transition table has `2⁶⁰⁰` real entries. A circuit may specify the
same distribution succinctly. These counts alone give no running-time lower bound.

- [ ] **Define the task** (II.4). Take a uniform circuit family over a specified
      finite gate set, a basis input and an error tolerance `ε`. Separate computing
      an output probability to stated additive accuracy from sampling within
      total variation distance `ε`. Track time, working bits, preprocessing,
      precision and oracle calls in terms of qubits, circuit size and error.
      Include the cost of obtaining transition probabilities. An oracle for the
      final distribution would hide the problem.
- [ ] **Classical baselines.** Compare dense amplitude evolution, sampling each
      gate via `B(G)`, and a stabilizer simulator on the same small circuits.
      Check exact output tables before benchmarking. Use permutation circuits
      for a case where gatewise sampling works and repeated Hadamard pairs for
      a family with indivisible cuts that is easy to simulate. Include entangled
      Clifford circuits as a stronger control
      ([Aaronson and Gottesman](https://arxiv.org/abs/quant-ph/0406196)).
- [ ] **Is indivisibility a computational resource?** Compare `divisionDefect`,
      interference and the Stage V memory needed at each cut. Test sensitivity
      to basis changes, regrouping gates and inserting cancelling gate pairs.
      Seek a simulation upper bound for a restricted family or a counterexample
      to a proposed criterion. State any hardness assumptions explicitly.
      Matching output laws alone gives neither an efficient classical sampler
      nor a proof of quantum advantage.
- [ ] **Reverse direction, simulating ISM on a quantum computer.** Follow
      [Barandes' proposal](https://arxiv.org/abs/2309.03085) using I.3. Given a
      description of `Γ(t ← 0)`, prepare the fixed environment, implement a
      dilation and measure only the system. Prove the requested single-time
      marginal, first for an explicit small process, then for a succinct family.
      Bound data loading, ancillas, gate synthesis and sampling error. Compare
      against a classical sampler with the same input access. A dilation at
      each time leaves the multi-time question in Stage III open.
- [x] **A large defect at low cost** (ch. 18). `Circuit.flat_return_defect`
      gives a middle defect of `1 − 1/N` for a uniform first gate followed by
      its inverse. For two parallel Hadamard layers on n qubits this becomes
      `1 − 1/2ⁿ` (`DoubleHadamard.layers_defect`), even though the layers cancel.
- [ ] **Compare simulation costs.** Contrast the temporal defect with
      [Stahlke's interference cost](https://arxiv.org/abs/1305.2186),
      [Vidal's Schmidt ranks](https://arxiv.org/abs/quant-ph/0301063) and the
      [quasiprobability estimator of Pashayan et al.](https://arxiv.org/abs/1503.07525).
      Report what is bounded in each model, including the requested output and error.

### III.2 Gravity and new predictions

Start with [Chapter 17](book/en/17-gravity.md) ([español](book/es/17-gravity.md)).
The correspondence preserves predictions for a specified quantum experiment.
Any proposed departure needs an explicit additional physical law. A proof of
agreement, or a consistency condition that rules out a coupling, also counts
as progress. This track can start with II.1 while relativistic field theory
remains open.

- [ ] **Fixed geometry.** Derive the clock overlap and both detector probabilities
      for arbitrary proper times and phase in a balanced interferometer
      ([Zych et al.](https://arxiv.org/abs/1105.4531)). Prove visibility loss and
      revival in Lean. Distinguish the held-arm weak-field approximation from
      [Roura's free-fall protocol](https://arxiv.org/abs/1810.06744).
- [ ] **Division and memory.** Use ch. 10 and 13 to specify the allowed readouts
      and later evolutions. Prove conditions for the clock visibility to determine
      the division defect, or exhibit two continuations with equal visibility at
      readout and different defects.
- [ ] **Which histories matter?** Start with the [four-control test](#1-predict-a-record-after-an-intervention)
      and the two-interval source in ch. 17.
      Prove equality of its one-time marginals and compute the probe return law
      for arbitrary stay probability. Identify what the joint source and probe
      dynamics must specify beyond the source marginals.
- [ ] **Backreaction.** In the weak-field limit compare an expectation-value
      source with a proposed configuration-dependent source. Derive the probe
      phase from the potential difference and include the response of the matter.
      Compare with classical correlated noise and with
      [Hu and Verdaguer's stochastic gravity](https://arxiv.org/abs/0802.0658).
      State any extra assumptions on histories and causal propagation.
- [ ] **Relativistic consistency.** For a candidate coupled dynamics, check
      coordinate independence of observables, dependence on the choice of time
      slices, covariant conservation of total stress-energy and no signalling.
      Recover the fixed-background quantum and classical gravity limits. Record
      any obstruction before extrapolating to a theory of quantum gravity.
- [ ] **Test a prediction.** For the same source preparation and clock protocol,
      derive the difference in return probability versus separation and waiting
      time. Specify controls, uncertainty and an exclusion criterion. If the
      difference vanishes or ordinary noise reproduces it, state precisely what
      the protocol cannot distinguish. Apply this method to other Stage III
      proposals as well.

- [ ] **Calibrate the clock first.** Reproduce the deliberately simulated clock
      lag of [Margalit et al.](https://arxiv.org/abs/1505.05765) and the contrast
      relation of [Zhou et al.](https://arxiv.org/abs/1802.09235). Which parameters
      can be calibrated without gravity? Only then compute the relativistic signal
      for the actual paths and clock initialization.
- [ ] **Two masses as a second test** (ch. 11, II.4). In the proposals of
      [Bose et al.](https://arxiv.org/abs/1707.06050) and
      [Marletto and Vedral](https://arxiv.org/abs/1707.06036), compute a spin
      witness from local readout probabilities after four path-dependent phases.
      Remove local phases, then compare coherent coupling to a specified
      [classical measurement channel](https://arxiv.org/abs/1401.0946).
      List assumptions on mediation, locality, initial correlations and direct
      interactions before interpreting entanglement. Compare the scope of
      [Hall and Reginatto](https://arxiv.org/abs/1707.07974) and
      [Galley et al.](https://arxiv.org/abs/2012.01441).
- [ ] **Coupled noise test.** Check the hypotheses of the classical–quantum
      [decoherence–diffusion bound](https://arxiv.org/abs/2203.01982) before
      applying it to a proposed ISM coupling. If applicable, intersect bounds
      from clock contrast and independent source noise. If an assumption fails,
      exhibit the failure explicitly. Indivisibility alone decides neither case.
- [ ] **Change the time slicing.** Start with two spacelike separated local
      instruments. Prove equality of joint records in either order under the
      relevant commutation assumptions. Then ask whether a family of transition
      laws on spacelike surfaces can respect the locality and covariance
      conditions of [Brunetti, Fredenhagen and Verch](https://arxiv.org/abs/math-ph/0112041).
      A finite commutation proof is only the first consistency check.

### III.3 What can a later observation reveal?

Use ch. 4, 10 and 13 to connect three questions that require different data.
Can an earlier observation simulate a later one? Does actually measuring change
the answer? What can a sequence of interventions reveal about memory?

- [ ] **Decision problems.** Regard column `j` as an experiment with unknown input
      `j`. Prove the finite randomization criterion for `factorDefect` with losses
      in `[0,1]` ([Blackwell](https://doi.org/10.1214/aoms/1177729032),
      [Le Cam](https://doi.org/10.1214/aoms/1177700372)). Construct a decision problem witnessing a positive gap. Start
      by guessing the initial bit in II.4. Compare [Le Cam's criterion](https://arxiv.org/abs/1605.03301)
      with [Buscemi and Datta](https://arxiv.org/abs/1408.7062) on divisibility.
- [ ] **Observation versus optimal simulation.** Compare the normalized
      intervention distance in [Poem-Kalogerakis, eq. 17](https://arxiv.org/abs/2612.14608)
      with our optimized distance. Remove the dimension factor, take the worst
      input and prove an upper bound when the measured law factors through
      the same observed configuration. Seek strict inequality. Start with
      a qubit rotation by π/8 followed by another π/8: the final columns are
      uniform, even though reading the intermediate configuration changes them.
- [ ] **Data with error bars.** Write the finite-pair optimization as a linear
      program. Use contraction of total variation to bound the change in the
      optimum by the sum of the errors on the two transition tables. Return
      a certified lower bound from sampled times. An upper bound over continuous
      time also needs a regularity estimate and control beyond the sampled window.
- [ ] **Histories and interventions** (II.4 and III.2). Begin with the
      [two-interval comparison](#1-predict-a-record-after-an-intervention).
      Reconcile the quantifiers
      in [Egri et al.](https://arxiv.org/abs/2602.23491) and
      [Doukas](https://arxiv.org/abs/2602.22095). Compare fitting a single family
      of marginals with requiring one common transition rule for every initial
      configuration. Using [Pollock et al.](https://arxiv.org/abs/1801.09811)
      and [Milz et al.](https://arxiv.org/abs/1712.02589), tabulate the statistics
      of doing nothing, reading and discarding, and measuring then preparing a
      fixed state. Exhibit identical single-time laws with distinct responses.
      Keep [CP-divisibility and operational Markovianity](https://arxiv.org/abs/1901.05223)
      separate from the factorization of configuration matrices.
- [ ] **Thermodynamic test.** Only after specifying interventions, compare two
      processes with the same one-time outputs in a two-step work extraction
      task ([Zambon and Adesso](https://arxiv.org/abs/2411.05559)). Fix the bath,
      allowed operations and cost of record erasure. Test whether the defect
      bounds any work advantage or misses an accessible correlation.

### III.4 Bell, causality and the limits of physical correlations

**Why can nature exceed the classical CHSH bound of 2, yet stop at 2√2 when
no signalling alone allows 4?** Can we derive that boundary directly from
stochastic assumptions? Use one preparation, settings `x,y ∈ {0,1}`, outcomes
`a,b ∈ {−1,+1}`, correlations `Eₓᵧ = ⟨ab⟩` and `S = E₀₀ + E₀₁ + E₁₀ − E₁₁`.

**Starting point.** [Chapter 11](book/en/11-composite-systems.md)
([español](book/es/11-composite-systems.md)) and
[`Quantum/Bell.lean`](IndivisibleStochasticMechanics/Quantum/Bell.lean)
already establish CHSH for finite local models, Tsirelson's bound for a common
unitary preparation and local operations, and its ideal-pointer version. The
Bell pair attains the bound. II.1 also proves no signalling for local operations.
The tasks below test the hypotheses behind those results.

#### From probability tables to the three bounds

- [x] **Bell's assumptions for finite hidden variables** (ch. 19).
      `IntegerBell.classical_bound` starts from normalized local response
      kernels and a common setting-independent distribution μ. Factorization
      conditional on λ gives the table as a mixture of products. Conditional
      means recover `LHVModel` and the bound 2. A definite configuration alone
      supplies neither hypothesis ([Brunner et al.](https://arxiv.org/abs/1303.2849)).
- [ ] **Independence and signalling.** Separate parameter independence
      (each conditional marginal ignores the remote setting) from outcome
      independence (conditional product at fixed settings and λ). Prove that
      together they give Bell factorization, handling zero-probability cases.
      Derive observable no signalling from parameter and measurement independence.
      Give counterexamples to the converses.
- [ ] **Fine's theorem.** For compatible binary pair marginals prove the
      equivalence of all eight one-sided CHSH inequalities, a joint law of
      `A₀,A₁,B₀,B₁` and a mixture of the 16 deterministic local strategies.
      Extract a witness distribution or a violated inequality for a given
      table ([Halliwell](https://arxiv.org/abs/1403.7136)).
- [x] **Popescu–Rohrlich box** (ch. 19). `IntegerBell.pr_law`, `pr_uniform`
      and `pr_score` verify normalization, uniform marginals and S = 4.
      `pr_excluded` rules out the table given any Tsirelson bound, including
      `abs_chsh_stochCorr_le` and the integer bound of III.6.
      See [Popescu and Rohrlich](https://doi.org/10.1007/BF02058098).
- [ ] **General local measurements.** Combine the POVM realization of ch. 9
      with ch. 11. Prove the bound for binary local POVMs on mixed states
      with local ancillas. Include every trial and state how a missing
      detection is assigned an outcome. Treat postselection separately.

#### From partial records to quantitative tests

- [ ] **Horodecki criterion.** For a two-qubit density matrix form the Pauli
      correlation matrix `Tᵢⱼ = tr(ρ (σᵢ ⊗ σⱼ))`. Prove that the maximum
      absolute CHSH value over local spin directions is `2√(u₁ + u₂)`, where
      `u₁,u₂` are the two largest eigenvalues of `TᵀT`. Construct attaining
      settings ([Horodecki, Horodecki and Horodecki](https://doi.org/10.1016/0375-9601(95)00214-N)).
- [ ] **Bell pair with a partial record.** Start from
      `(|00⟩|E₀⟩ + |11⟩|E₁⟩)/√2` with normalized records. Trace out the
      environment, absorb the overlap phase locally and derive
      `Smax = 2√(1 + v²)` for `v = |⟨E₀|E₁⟩|`. Recover 2 for a perfect record
      and 2√2 for indistinguishable records. Compare optimized settings with
      the fixed angles in `BellPair.bellCorr`.
- [ ] **Distance to local models.** Minimize the maximum, over the four setting
      pairs, of total variation between the observed table and a *single*
      local model. Prove `|S| ≤ 2 + 8ε` for distance ε, since each correlation
      changes by at most `2ε`. At Tsirelson saturation this requires
      `ε ≥ (√2 − 1)/4`. Use Fine's vertices for a linear program with III.3
      error bars. Compare the worst-setting convention with the input-weighted
      distance of [Brito, Amaral and Chaves](https://arxiv.org/abs/1709.04260).
- [ ] **Does temporal indivisibility constrain Bell violation?** Specify the
      cut, observed configurations, preparation columns and allowed futures.
      The ch. 10 qubit yields `δ = v/2` for its particular evolution. Test
      `Smax = 2√(1 + 4δ²)` only as a conjecture for a specified bipartite
      family. Compare continuations that agree at readout but differ later.
      A counterexample would delimit the conjecture. Bell distance optimizes
      over local strategies, while `divisionDefect` optimizes over stochastic
      postprocessings and takes a supremum over later times.

#### Causal locality and physical applications

- [x] **Finite bilocality.** III.6.4.B verifies the four-output inequality
      and a sharp threshold in the balanced family. Separate the product
      law for physical preparations from a product of classical instructions.

- [ ] **Barandes' causal locality.** Encode the source, setting choices,
      spacetime regions and records in the time-directed conditional laws of
      [Barandes](https://arxiv.org/abs/2402.16935). Compare their dependencies
      with Bell factorization and observable no signalling. For the ch. 11
      example, identify which assumptions fail or lack a joint law. Failure
      of a division event alone cannot establish causal locality.
- [ ] **Stochastic route to Tsirelson's bound.** Reconstruct the argument of
      [Barandes, Hasan and Kagan, §§3–4](https://arxiv.org/abs/2512.18105).
      Track the step from causal restrictions to `Uₓᵧ = Aₓ ⊗ Bᵧ` after eq. 29.
      State which assumptions ensure a common preparation and compatible
      unitary representations for all settings. Try to derive the bound using
      only stochastic data and Stage V memory. If a step fails, exhibit a
      model satisfying the weaker assumptions and isolate the extra condition.
- [ ] **Contextuality and histories.** Compare Fine's joint extension across
      alternative settings with the temporal extension problem in III.3.
      Specify compatible marginals and interventions in each case. Test any
      proposed implication on a single indivisible qubit and on a Bell pair.
      Distinguish potential outcomes from records obtained in one run.
- [ ] **Gravitational mediation** (III.2, ch. 17). For two initially independent
      masses compute the CHSH value after interaction, separation and local
      readout. Compare it with the entanglement witness under the same noise.
      Specify the mediator, its memory, initial correlations and other allowed
      couplings. A violation excludes the corresponding Bell-local explanation
      under measurement independence. A claim about gravity needs the additional
      mediation assumptions of III.2.
- [ ] **Relativistic consistency.** Apply III.2's change of time slicing to
      spacelike separated choices and records. Compare both orders of the local
      operations for the full joint table and for the proposed causal laws.
      Identify any preferred slicing and distinguish invariance of the observed
      statistics from covariance of the underlying dynamics.

**Book deliverable.** Keep ch. 11 as the introduction. Add a bilingual research
chapter, *Bell, causality and the limits of stochastic reality* /
*Bell, causalidad y los límites de la realidad estocástica*. Include the three
CHSH bounds, a worked partial-record example, a table of assumptions, Lean
references and exercises. Mark conjectures and open steps explicitly.

### III.5 From a grid to detector probabilities

- [ ] **First limit.** Start with a free particle on a ring. Specify a finite
      preparation protocol, a fixed partition into detector bins, a time window
      and an energy cutoff. Give an explicit grid rule and compare probabilities
      on those same bins with the continuum. A grid Schrödinger solver can
      serve as a reference. Test separately whether III.0 can generate the grid
      predictions. Compare [Nakamura and Tadano](https://arxiv.org/abs/1903.10656)
      for a related operator limit on a lattice.
- [ ] **Error budget.** Bound the worst total variation error on the time
      window. Separate preparation, spatial mesh, time step, cutoff and
      arithmetic precision. Include a two-mode interference test. Extend to
      low oscillator levels only after controlling the finite box. The
      continuum spectrum in II.3 supplies a reference for later hydrogen tests.
- [ ] **Physical interpretation.** Vary the discretization and refinement
      rule. A residual at one mesh size may be a numerical artifact. A
      fundamental spacing requires an independently specified physical law
      and a resolution-dependent observable. If a discrete causal structure
      is proposed, test propagation and compatibility with III.4 separately.

### III.6 Discrete physics from first principles

**Research question.** Can a single computable rule generate the memory,
composition and geometry needed by the experiments above? See [chapter 19](book/en/19-integer-walk.md)
([español](book/es/19-integer-walk.md)). Keep a list of assumptions, derived
consequences, reference calculations and potential falsifiers for each model.

- [x] **III.6.1 One particle on a ring.** For a signed integer mixer (a+b,a+s b)
      with s = ±1, normalized nonnegative additive channel weights and universal
      gain force s = −1, gain 2 and w(z) = z² (`IntegerWalk.rigidity`).
      Verify total weight, detector normalization, finite propagation and
      the three-site interference witness. Run `python3 scripts/integer_walk.py`.
      After normalization this is a [Hadamard walk](https://arxiv.org/abs/quant-ph/0010117).
      This conditional result assumes the mixer family and proportional readout.
- [x] **III.6.2 Two ports per party** (III.4, V). In `Examples/IntegerBell` use one
      signed array fixed before the settings, direct readout or the walk mixer
      on either index and joint square weights. Product preparations give
      product outputs. A signed exchange couples them. Prove normalization,
      order independence, no signalling and the relative sign witness
      (`sign_memory`). `tables` gives the sixteen probabilities for (5,2),
      yielding S = 82/29. `strict` and `sharp` prove that 2√2 is the supremum
      over finite integer inputs, never attained. Run
      `python3 scripts/integer_bell.py 5 2`. After normalization this is a
      real two-qubit model. The joint composition rule is an assumption.
- [x] **III.6.3 Generate the source** (`Examples/WalkSource`, ch. 19).
      Starting from one occupied channel, the original mixer plus transport
      generates unequal inputs to the specified coupling. Retain a site label
      and sum all squared weights. `split_site`, `law` and `uniform` check the
      setting-independent mixture, normalization and fair marginals.
      `violation_iff` tests S > 2 directly from the walk. `first_violation`
      proves that three sites and three ticks are simultaneously sufficient
      and necessary for absolute CHSH above 2 under these rules. The score is
      5/2 with no discarded trials. The walk uses 2N integer channels and
      2Nt additions or subtractions. `channel_bound` controls their bit length.
      Run `python3 scripts/walk_source.py --sitios 3 --pasos 3`.
      Whether this walk can approach the supremum of III.6.2 arbitrarily
      closely remains open.
- [x] **III.6.4.A Separation and reversible records** (`Examples/BellFlight`,
      [ch. 19](book/en/19-integer-walk.md#two-rings-and-a-record)).
      Opposite unit shifts preserve all port probabilities at arbitrary
      separation. An ignored copy of Bob's input port changes CHSH from
      5/2 to 5/4. Undoing the only copy before mixing restores the table.
      With independent recording probability r, `local_iff` proves finite
      Bell locality exactly for r ≥ 2/5 for these settings and source.
      The proof constructs all 16 probabilities with four hidden values.
      Run `python3 scripts/bell_flight.py --registro 2/5`. The common
      clock, transport, joint state and independent switch are inputs.
- [x] **III.6.4.B Where is the memory?** (`Examples/BellNetwork`,
      [ch. 19](book/en/19-integer-walk.md#two-sources-and-shared-memory)).
      Compare independent classical instructions, pairwise signed summaries
      and the joint array for the four-output network of
      [Branciard et al.](https://arxiv.org/abs/1112.4502). Two independent
      walk sources give I = J = 9/25 with all trials retained. The finite
      bilocal bound is 1 and the test gives 6/5. A common mode and two
      independent masks reproduce all 64 probabilities without messages.
      Independent instructions suffice exactly from central replacement
      probability 11/36 onward. A sign change preserves every input square
      but changes the readout. Two triples give the joint prediction
      (`pairwise`) for a fixed query. They depend on the settings and outcomes.
      Run `python3 scripts/bell_network.py --ruido 11/36 --tabla`.
- [ ] **Physical records and composition** (III.4, Stage V). Derive or
      challenge the signed product rule for independent preparations.
      Explain how each lab produces a definite record. Specify accessible
      data, causal updates and any communication. Compare a physical
      relational mechanism with a joint state beyond the real measurements
      of III.6.4.B. Establish an operational distinction or equivalence.
- [x] **III.6.4.C Geometry from timed pulses** (`Examples/PulseGeometry`,
      [ch. 20](book/en/20-pulse-geometry.md), [español](book/es/20-pulse-geometry.md)).
      A recorded path probe recovers directed hop distance from its earliest
      positive response. For unit links, equal clock rates and access to
      every site in a strongly connected network, the timestamp table fixes
      relative offsets and adjacency between distinct sites. With waiting,
      local timestamps determine an event order. The input includes sites,
      routing permutations, a common tick and the recording operation.
      `blind` and `hidden` give ambiguities with incomplete access. Coherent
      interference distinguishes two networks at tick four yet can hide
      a shortest path. Run `python3 scripts/pulse_geometry.py --red C`.
- [x] **III.6.4.D Clocks and heterogeneous delays** (`Examples/AffineTiming`,
      [ch. 20](book/en/20-pulse-geometry.md#clocks-running-at-different-rates)).
      With affine clocks and fixed directed integer delays, two exact
      samples per ordered pair determine relative rates, first responses
      and causal accessibility. A forced relay test identifies the minimal
      graph on the observed sites. Five one-way splits give identical data.
      Departure-dependent delays can even imitate rate changes over a window.
      See [Freris et al.](https://cs.nyu.edu/~apanda/classes/sp25/papers/time-sync-limits.pdf)
      and [Goldman](https://nvlpubs.nist.gov/nistpubs/jres/70B/jresv70Bn2p153_A1b.pdf).
      Run `python3 scripts/affine_timing.py --ida 2 --salida 2`.
- [x] **III.6.4.E A monitored walk clock** (`Examples/WalkClock`, ch. 20).
      Apply [monitored subspace recurrence](https://arxiv.org/abs/1302.7286)
      to the four-site integer walk. Free translation after four steps,
      first click at step 2k with probability 2^(-k) for k ≥ 1, and a
      binomial register with independent loss, with or without active reset.
      Compare with inspecting every fourth step. Run `python3 scripts/walk_clock.py`.
- [x] **III.6.4.F Compare clocks** (`Examples/ClockPair`). Independent monitored
      copies on the same step grid. Sum the B count law over the first A tick,
      derive the generating function derivatives, and bound prediction error
      given the centered moments. A growing delay can reproduce the entire
      arrival law. Run `python3 scripts/clock_pair.py`.
- [x] **III.6.4.G Time the controls** (`Examples/TimedProbe`). Sum two geometric
      waits and separate timing loss from an extra discarded measurement.
      `python3 scripts/timed_probe.py` checks all four actions against amplitudes.
      The external grid, independence and link dynamics still require explanation.
- [x] **III.6.4.H Independent tick records** (`Examples/ClockMemory`).
      Prove a product criterion on closed families, the ordered record law,
      free nonfactorization and the exact division criterion for the two-start
      detector mixture. `python3 scripts/clock_memory.py` checks 18,360 word
      probabilities and follows the refined branches with exact fractions.
- [x] **III.6.4.I Exact alphabet size** (`Examples/ClockAlphabet`).
      Eight labels for two sites and four internal rays. Prove the lower bound
      by disjoint response sets and simulate any sequence of two-step blocks
      with position and optional channel measurement. Cross-check 32,576
      terminal responses with `python3 scripts/clock_alphabet.py`.
- [x] **III.6.4.J Memory and precision** (`Examples/ClockError`).
      Prove optimality for stochastic encoders and decoders without a
      shared seed. Check all four constructions in Q(√17) with
      `python3 scripts/clock_error.py`. The alphabet counts internal labels.
- [x] **III.6.4.K Record error** (`Examples/ClockSequence`). Prove the
      event bound for one initial encoding, the conditional reset criterion
      and the exact threshold for independent discrepancy flags. Compare
      complete walk laws by exact enumeration in `scripts/clock_sequence.py`.
- [ ] **Test the primitives** (III.0, III.1). Vary mixing coefficients, channel
      count and readout additivity. Classify counterexamples. Define interventions
      and the transition columns for basis preparations. Reproduce the Fourier
      experiment without supplying the answer tables. Bound integer growth,
      rounding error and cost of locality. Test finite alphabets separately.
- [ ] **Recover matter on a fixed background** (III.5). Seek a tunable family,
      specify scaling, dispersion, detector error and preferred-frame tests.
      Compare the assumptions of [D’Ariano and Perinotti](https://arxiv.org/abs/1306.1934).
      Derive or flag as inputs the causal speed, mass and field statistics.
      Add interacting fields, gauge constraints and scattering observables.
      Test Lorentz symmetry and a common low-energy limit across species.
- [ ] **Let spacetime respond** (III.2). First recover transport in a
      [prescribed metric](https://arxiv.org/abs/1505.07023). Then specify
      dynamical causal relations, clocks made of the same matter and reciprocal
      coupling. Compare with [causal sets](https://arxiv.org/abs/1903.11544).
      Test independence of slicing, conservation, universal free fall, clock
      redshift, the Newtonian limit and the Einstein equations with sources.
      Record every externally supplied geometry or preferred clock.
- [ ] **Confront the same law with data.** Freeze the parameters across sectors.
      Recover quantum and relativistic benchmarks with explicit tolerances.
      Find a residual tied to an independently calibrated scale, robust to the
      numerical regulator, and a measurement that could exclude it. Until then
      unification and physical discreteness are hypotheses.

## Stage IV: Community and infrastructure

- [x] CI: `lake build` on every push and pull request
- [x] Book in Markdown (`book/`) explaining every step, written for a course
- [x] Book published on GitHub Pages (mdBook + KaTeX)
- [x] `CONTRIBUTING.md`: AI-first model (free proofs, trusted definitions)
- [x] Trusted layer `TRUSTED.md`, with CI enforcing that every definition is listed
- [ ] Human review of every ⏳ entry in `TRUSTED.md`, including references
- [x] Manual-review files in `ManualReview/` (one per `TRUSTED.md` entry under review),
      compiled by CI with warnings as errors
- [x] `ForMathlib/` directory for general results to upstream to Mathlib
- [ ] First upstream PR to Mathlib (`Matrix.exists_mem_unitaryGroup_of_orthonormal`)
- [x] CI check that `main` has no warnings and no `sorry` (`lake build --wfail`)
- [ ] Blueprint (leanblueprint) linking each paper statement to its Lean declaration
- [ ] API docs with doc-gen4, published on GitHub Pages
- [ ] Coordinate with [physlib](https://github.com/leanprover-community/physlib) and the
      Lean Zulip, and upstream general results to Mathlib or physlib
- [ ] Label `good first issue` tasks for physicists learning Lean
- [ ] Reach out to Jacob Barandes once the flagship theorem is verified

## Stage V: Without the Hilbert space, and without complex numbers

The finite prediction problem starts in III.0. This stage asks how far that
construction extends to general dynamics and independent systems.

In indivisible stochastic mechanics, everything physical is real: configurations, and the
stochastic matrices `Γ(t)`. Complex numbers only appear in the Hilbert-space representation
`Γ = |Θ|²`. **Working hypothesis (Andrés D'Ambrosio):** the complex numbers play a fictitious,
bookkeeping role, and the theory can be stated, computed and used without them.

What is already known, and what any answer has to respect:

- Barandes argues that the Hilbert-space formalism is a Markovian embedding of an
  indivisible process, and that complex numbers are what make that embedding work
  ([arXiv:2602.01043](https://arxiv.org/abs/2602.01043), *A Deflationary Account of
  Quantum Theory and its Implications for the Complex Numbers*). On that view they belong
  to the representation, not to the ontology. That is close to the hypothesis above.
- Renou et al. showed that quantum theory over the **real** numbers, with the standard
  tensor-product rule for independent sources, makes different predictions in network
  scenarios ([Nature 600, 625 (2021)](https://doi.org/10.1038/s41586-021-04160-4)).
  Experiments favour the complex theory
  ([Chen et al., PRL 128, 040403 (2022)](https://doi.org/10.1103/PhysRevLett.128.040403);
  [Li et al., PRL 128, 040402 (2022)](https://doi.org/10.1103/PhysRevLett.128.040402)).
  The inference depends on the composition rule and the meaning of independent
  sources. [Hoffreumon and Woods](https://arxiv.org/abs/2610.03644) dispute
  which independence assumptions can be tested operationally.
- Real hydrodynamic reformulations (Madelung) are not equivalent to the Schrödinger
  equation without an extra quantization condition
  ([Wallstrom, PRA 49, 1613 (1994)](https://doi.org/10.1103/PhysRevA.49.1613)).

Tasks:

- [x] **No autonomous law for Γ** (`Examples/FieldReversal`, book ch. 13): two runs of the
      qubit, with field `σₓ` and with `-σₓ` before `π/4`, have the same `Γ(t)` on `[0, π/4]`
      and the same evolution `W(t)` after, but `Γ(π/2)` is the swap for one and the identity
      for the other (`Qubit.reversedProcess_spec`). So no `F` gives `|BA|² = F(B, |A|²)`
      (`Qubit.not_exists_law`, and `ISM.not_exists_law` on every space with `≥ 2`
      configurations): some memory beyond `Γ` is necessary. Elementary; the statement is ours.
- [ ] **Gauge freedom:** exactly which data of `Θ` are fixed by the whole family `Γ(t)`
      (phases, changes of basis).
  - [x] *Generic Hamiltonians, given the levels* (`Quantum/Identifiability`, book ch. 12): if
        `H` has nondegenerate Bohr frequencies and eigenvectors with no zero entry, on at least
        three configurations, and `H'` has the levels of `H` up to a shift `c`, then `H'` has
        the same `Γ(t)` at every time iff `H' = D H D† + c`
        (`ISM.forall_normSq_hamiltonianEvolution_eq_iff`); with the levels reflected, iff
        `H' = c - D H̄ D†`. The three symmetries are gauge, shift and `H ↦ -H̄`.
  - [x] *Without the levels, in general position* (`Quantum/IdentifiabilityLevels`, book ch. 12):
        the Bohr frequencies of any `H'` with the same `Γ(t)` are those of `H`
        (`ISM.exists_sub_eq_sub_of_normSq_eq`), and differences that are distinct and add up
        to zero in threes only around triangles fix the levels up to shift and reflection
        (`ISM.exists_equiv_levels_of_frequencies`, an elementary case of Piccard's theorem on
        Golomb rulers; Bekir and Golomb, IEEE Trans. Inf. Theory 53, 2864 (2007)). So `Γ(t)`
        fixes a generic `H` up to gauge, shift and `H ↦ -H̄`, with no hypothesis on `H'`
        (`ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels`). Example: levels
        `0, 1, 4` (`Examples/RulerQutrit`). The statement is ours.
  - [ ] *Bloom's rulers* (open): the homometric pair `{0,1,4,10,12,17}`, `{0,1,8,11,13,17}`
        (Bloom 1977, the only one by Bekir–Golomb) fails the triangle condition. Do the
        eigenvector coefficients of `Γ(t)` still tell the two apart? And formalize the full
        Piccard–Bekir–Golomb theorem, which would cover every level set with distinct
        differences except this pair.
- [x] **Trading ℂ for a hidden bit** (*known*; `Quantum/RealDilation`, book ch. 12): every
      complex unitary `U = A + iB` gives a real orthogonal matrix `[[A, -B], [B, A]]` on
      `n × Bool`, and `Γ` is the marginal of its Born matrix. This is the real representation of quantum theory
      (Stueckelberg, Helv. Phys. Acta 33, 727 (1960); Myrheim, arXiv:quant-ph/9905037), and
      Barandes uses it in the stochastic setting
      ([arXiv:2507.21192](https://arxiv.org/abs/2507.21192) §4.2). Barandes argues that the
      bit's structure `I` (with `I² = −1`) *is* ℂ in disguise
      ([arXiv:2602.01043](https://arxiv.org/abs/2602.01043) §2). Done:
      `ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator` (the marginal of `exp(tA)`,
      `A = realify(-iH)`, for either initial bit), `isUnitaryDilation_exp_realGenerator`, and
      `commute_complexStructure_iff` (real matrices commuting with `J` are exactly the
      realified ones).
- [ ] **Composite systems** (*known, to formalize*): one *shared* rebit suffices to simulate
      any multipartite quantum system, while one bit per subsystem does not (McKague, Mosca,
      Gisin, PRL 102, 020505 (2009), [arXiv:0810.1923](https://arxiv.org/abs/0810.1923)).
      Formalize the shared-bit construction for composite processes and identify
      where it uses a shared resource across sources.
- [ ] **Which independence assumption?** Use the real four-output experiment
      in III.6.4.B as a control. Its bilocality test alone cannot separate
      real and complex composition. Rebuild one phase-sensitive network under
      the standard real tensor product, the shared-rebit construction and an
      alternative composition rule ([Barrios Hita et al.](https://arxiv.org/abs/2503.17307),
      [Hoffreumon and Woods](https://arxiv.org/abs/2504.02808)). Compare product
      source states with [operational independence](https://arxiv.org/abs/2603.19208).
      Specify allowed local observables, any shared structure and which joint
      statistics each construction reproduces before drawing conclusions about ℂ.
- [ ] **Real dilations of families** (candidate original result). Instant by instant, every
      stochastic matrix is the marginal of a *real* orthogonal matrix (our `Option n`
      dilation has real columns `√Γᵢⱼ`), so complex numbers are never needed at a single
      time. The question is for whole families: when is `Γ(t)` the marginal of a real
      orthogonal *one-parameter group* `exp(tA)`, of what minimal dimension, and must `A`
      always commute with a complex structure `J` (`J² = −1`)? A theorem of that form would
      make precise Barandes' claim that any real structure doing the job is isomorphic to ℂ
      ([arXiv:2602.01043](https://arxiv.org/abs/2602.01043) §5, which argues from
      orthostochasticity at size `N` only). Related: in real Hilbert space, Stueckelberg
      obtains an operator playing the role of `i` from an uncertainty principle (1960), and
      Moretti and Oppio obtain the complex structure from Poincaré symmetry
      ([arXiv:1611.09029](https://arxiv.org/abs/1611.09029)).
  - [x] *Sufficient condition, no extra dimension* (elementary; ours in this setting):
        if `H` is gauge-equivalent to a purely imaginary `iS`, then `Γ(t) = |exp(tS)|²`
        with `exp(tS)` real orthogonal on `n` (`ofHamiltonian_Γ_eq_sq_exp_of_gauge`). The
        qubit with `H = σₓ` is the shadow of a plane rotation (`Qubit.process_Γ_eq_sq_exp`).
        Edge-phase gauge freedom is standard in chiral quantum walks
        ([Zimborás et al., arXiv:1208.4049](https://arxiv.org/abs/1208.4049)).
  - [ ] *Necessity* (partly done): for generic `H` whose levels are those of `iS` up to a
        shift, `ISM.forall_normSq_hamiltonianEvolution_eq_iff` answers yes, up to a constant.
        In general (open): if `Γ(t) = |exp(tS)|²` for all `t` with `S` real
        antisymmetric on `n`, must `H` be gauge-equivalent to `iS`, up to a diagonal part
        and complex conjugation? A real diagonal `H` already shows that the diagonal of `H`
        must be allowed. Expanding at `t = 0` matches `|Hᵢⱼ| = |Sᵢⱼ|` at second order, and
        loop phases at higher orders.
  - [x] *Obstruction* (ingredients known; the reading is ours): the **real** triangle
        `Hᵢⱼ = 1` (`i ≠ j`) mixes uniformly at `t = 2π/9` (Ahmadi et al.,
        arXiv:quant-ph/0209106), and the uniform `3 × 3` matrix is not orthostochastic
        (Bengtsson et al., arXiv:math/0402325). So no real orthogonal family on the three
        configurations reproduces it (`Triangle.not_exists_orthogonal_realization`), and `H`
        is not gauge-imaginary although it is real.
  - [ ] *Intermediate dimensions:* the triangle is realized on `3 × Bool` (dimension 6)
        and not on 3. Is dimension 4 or 5 enough, with a real one-parameter group whose
        marginal is `Γ(t)`? What is the minimal dimension in general?
- [ ] **Minimal memory** (open): what is the smallest real structure that, together with
      `Γ(t₁)`, determines the future? Is it less than a complex phase per entry? Closest
      work: Doukas argues that phases act as a compressed record of earlier context, and
      that a revival of distinguishability rules out Markovian realizers, but proves no
      bound ([arXiv:2611.32578](https://arxiv.org/abs/2611.32578),
      [arXiv:2602.22095](https://arxiv.org/abs/2602.22095)).
  - [x] *Arbitrary future dynamics* (`Quantum/Memory`, book ch. 13): `|BA|² = |BA′|²` for
        every unitary `B` iff `A′ = A D` with `D` diagonal of phases
        (`forall_normSq_mul_eq_iff`), iff the states `ρⱼ` conditioned on each initial
        configuration agree (`forall_normSq_mul_eq_iff_bornDensity`). Given the moduli,
        `k − 1` relative phases suffice for a column of support size `k`. Standard mathematics
        (pure-state tomography); the reading is ours.
  - [x] *The qubit with field `σₓ`* (`Examples/QubitMemory`): same future for all `t` iff
        same `Γ` and same `⟨σ_y⟩` in each `ρⱼ`. The sign of `⟨σₓ⟩`, a conserved quantity,
        is never needed, so the memory is strictly smaller than for an arbitrary future
        (`Qubit.exists_same_future_not_phase`).
  - [x] *One fixed future dynamics in general*: for any set `S` of later evolutions, the
        memory is the expectations in each `ρⱼ` of the span of the Heisenberg-evolved
        configuration projectors `U† Pᵢ U` (`ISM.futureObservables`); conserved
        off-diagonal directions are invisible (`ISM.trace_mul_eq_zero_of_commute`).
  - [x] *The triangle*: the future never sees exactly the span of the cyclic shift and its
        inverse (the energy and the circulation); 4 of the 6 off-diagonal real numbers of
        each `ρⱼ` are needed (`ISM.Triangle.forall_normSq_mul_eq_iff`).
  - [x] *Any Hamiltonian*: `X` is invisible iff every Bohr component of `X` has zero
        diagonal (`ISM.forall_trace_mul_eq_zero_iff_bohrComponent`). This is more than
        "conserved with zero diagonal": for a diagonal `H` every coherence is invisible
        (`ISM.exists_invisible_not_commute`).
  - [x] *When do they coincide?* With nondegenerate Bohr frequencies and eigenvectors that
        overlap pairwise on some configuration, invisible ⇔ conserved with zero diagonal
        (`ISM.forall_trace_mul_eq_zero_iff_commute_of_generic`). If moreover the matrix `|V|²`
        of squared moduli of the eigenvectors is invertible, nothing is invisible: a fixed
        generic future needs the full memory, the same conditioned projectors as an
        arbitrary future (`ISM.forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic`,
        `Quantum/GenericMemory`). A qubit in a tilted field (`H₀₁ ≠ 0`, `H₀₀ ≠ H₁₁`) is generic
        (`Examples/TiltedQubitMemory`); `σₓ` fails only the last condition (`|V|²` is all `½`).
  - [ ] *How generic is generic?* (open): show that the three conditions hold for `H` off a
        proper real-algebraic subset (a measure-zero set) of Hermitian matrices.
- [ ] **Memory between gates** (II.4, III.0, III.1). Specialize `futureObservables` to
      the allowed circuit suffixes. Characterize when two prefixes give the same
      readout for every allowed continuation. Start with permutation gates,
      Clifford gates and the unrestricted future of `Quantum/Memory`. Seek a
      real update rule and bound storage at fixed precision and work per gate.
      Count the cost of sharing the hidden rebit across wires. The dimension of
      an observable span alone does not bound the bits needed to encode a
      structured family of reachable states.
- [ ] **Without the Hilbert space:** state and prove the main results of the book
      (interference, collapse, decoherence, Bell) using only real stochastic data plus that
      memory.

---

## Related work

- **Barandes' papers:** arXiv:2302.10778, 2309.03085, 2402.16935, 2507.21192, 2602.01043;
  with Hasan and Kagan, *The CHSH Game, Tsirelson's Bound, and Causal Locality*
  (arXiv:2512.18105)
- **Follow-ups:** S. Calvo, *On the stochastic-quantum correspondence* (arXiv:2601.18720);
  *Quantum Conditional Stochastic Processes* (arXiv:2603.27369);
  J. A. Barandes, *The Born Representation Theorem and the Unistochastic Theorem* (arXiv:2608.04354);
  L. S. Pimenta, *Divisible and indivisible Stochastic-Quantum dynamics* (arXiv:2505.08785);
  J. Doukas, arXiv:2602.22095 and arXiv:2611.32578
- **Non-Markovianity and divisibility:** Rivas, Huelga, Plenio, PRL 105, 050403 (2010)
  (arXiv:0911.4270, the RHP measure); Vacchini et al., NJP 13, 093004 (2011); Benatti,
  Chruściński, Nichele (arXiv:2405.05794); Milz et al., PRX 10, 041049 (2020)
- **Real quantum theory:** Stueckelberg, Helv. Phys. Acta 33, 727 (1960); Myrheim
  (arXiv:quant-ph/9905037); McKague, Mosca, Gisin (arXiv:0810.1923); Aleksandrova, Borish,
  Wootters, *Real-vector-space quantum theory with a universal quantum bit*
  (arXiv:1210.4535); Moretti, Oppio (arXiv:1611.09029); Renou et al., Nature 600, 625 (2021)
- **Other formalization:** A. Horsocrates, *From Distinction to Unistochasticity*, says it
  has theorems checked in Rocq/Coq (not yet verified by us)
- **Numerical:** [isp-lab](https://github.com/mrklaney/isp-lab), a Python lab for divisibility checks
- **Lean physics:** [physlib](https://github.com/leanprover-community/physlib) (PhysLean +
  Lean-QuantumInfo); Lean-Quantum (arXiv:2607.05492); a Lean formalization of a free
  Euclidean QFT (arXiv:2603.15770)
