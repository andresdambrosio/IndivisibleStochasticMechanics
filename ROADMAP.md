# Roadmap

The long-term goal is to show, with machine-checked proofs, that **Indivisible Stochastic
Mechanics (ISM)** can do everything textbook quantum mechanics does. The starting point
is Jacob Barandes' stochastic-quantum correspondence. After that we want to find out
where the stochastic picture is *more* general or *more* useful.

There are two different goals, and we keep them apart:

1. **Conceptual replacement.** The stochastic formulation is empirically equivalent to
   quantum theory. Formalization makes this equivalence precise and checkable.
2. **New physics.** Find out whether, and where, the stochastic picture predicts
   something different or is strictly more expressive. This is open research.

Legend: `[x]` done (in Lean, no `sorry`), `[ ]` to do, `[→]` moved to another stage. The book chapter that explains
each item is in parentheses.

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
      `nonUnistochastic` (issue #5). *Known bounds:* Barandes' Stinespring construction
      needs dimension at most `N³` ([arXiv:2602.01043](https://arxiv.org/abs/2602.01043)
      §5). Unistochasticity is characterized for `N = 3` but open in general for `N ≥ 4`.
      The minimal environment size between `2` and `n − 1` is open (Stage III)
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

"All of quantum mechanics" means, in increasing difficulty:

1. **Finite dimensions, closed systems:** unitary evolution. *(Stage I, done.)*
2. **Finite dimensions, everything else:** density matrices, quantum channels, measurement
   of arbitrary observables (POVMs), composite systems. Mathlib has what we need.
3. **Infinite dimensions:** particles in ℝ³, unbounded observables like position,
   momentum and energy. This **needs new Mathlib infrastructure**, which we build
   ourselves in `ForMathlib/` and upstream. See `ForMathlib/README.md`.
4. **Fields:** QFT. See Stage III.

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
- [x] **Approximate division events** (original to this project): `divisionDefect`, zero iff
      division event; a record with overlaps `≤ ε` gives defect `≤ (N − 1) ε / 2`, attained
      by the qubit (`|cos θ| / 2`) (book ch. 10). Related to `qCor`: Barandes, Hasan and
      Kagan's `qCor(t ← t' ← t₀)` is our interference matrix, and small `qCor` bounds the
      defect (`ofUnitary_divisionDefect_le_of_interference`). The relation to the RHP measure
      of quantum CP-divisibility is moved to Stage III (open systems). Background: Barandes, Hasan and
      Kagan say division events "are often only approximate or effective" and hold up to
      "some given level of precision", but give no measure (PRA 114, 022208 (2026),
      [arXiv:2512.18105](https://arxiv.org/abs/2512.18105) §3.1; their discrepancy `qCor`,
      eqs. 19–20). RHP divisibility measure: Rivas, Huelga, Plenio, PRL 105, 050403 (2010).
      No measure adapted to Barandes' definition was found in the literature (search of
      November 2026)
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
- [x] The continuous spectrum: every `E ≥ 0` is an approximate eigenvalue of hydrogen, so
      `[0, ∞)` is in the spectrum (Weyl sequences; `ISM.Hydrogen.exists_hydrogen_continuum`,
      `Examples/HydrogenContinuum.lean`)
- [ ] Completeness of the hydrogen spectrum: the Bohr levels are all the eigenvalues, with
      degeneracy `n²`, and the spectrum is exactly `{-κ²/2n²} ∪ [0, ∞)`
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

## Stage III: Extend the theory (open research)

- [ ] Relativity and quantum field theory: what is the configuration space of a field,
      and how is Lorentz invariance guaranteed?
- [ ] Locality: a precise, formal statement of Barandes' claim of a causally local account
- [ ] Multi-time statistics: the theory leaves multi-time joint probabilities
      unspecified. Should they be fixed, and would fixing them change predictions?
- [ ] Open systems and thermodynamics: link to non-Markovian dynamics and CP-divisibility,
      including how `divisionDefect` relates to the Rivas–Huelga–Plenio measure
- [ ] Which indivisible processes are "physical"? If only a subclass, there may be new physics
- [ ] Minimal environment: for an `n`-configuration process, what is the smallest
      environment that dilates every `Γ`? We know `n` suffices, and `1` does not for
      `n ≥ 3`
- [→] No autonomous law for Γ: moved to Stage V
- [ ] Time homogeneity: why should the Born representation of physical processes be a
      continuous one-parameter group, which is what yields the Schrödinger equation
      (`Quantum/SchrodingerEquation`)?
- [ ] Topology of identical particles: formalize that the fundamental group of the
      configuration space of `N` identical particles in `ℝᵈ` is `Sₙ` for `d ≥ 3` and the braid
      group for `d = 2` (anyons), after Leinaas and Myrheim (1977). Needs fundamental groups
      that Mathlib does not have yet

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

## Stage V: Without the Hilbert space, and without complex numbers (last)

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
  So "replace ℂ by ℝ in the Hilbert space" does not work. A real reformulation has to
  change something else, for example how composite systems are put together.
- Real hydrodynamic reformulations (Madelung) are not equivalent to the Schrödinger
  equation without an extra quantization condition
  ([Wallstrom, PRA 49, 1613 (1994)](https://doi.org/10.1103/PhysRevA.49.1613)).

Tasks:

- [x] **No autonomous law for Γ** (`Examples/FieldReversal`, book ch. 12): two runs of the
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
      Renou et al. show that the local version is experimentally distinguishable. Formalize
      the shared-bit construction for composite processes.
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
  - [x] *Arbitrary future dynamics* (`Quantum/Memory`, book ch. 12): `|BA|² = |BA′|²` for
        every unitary `B` iff `A′ = A D` with `D` diagonal of phases
        (`forall_normSq_mul_eq_iff`), iff the states `ρⱼ` conditioned on each initial
        configuration agree (`forall_normSq_mul_eq_iff_bornDensity`). So the memory is
        exactly `n − 1` relative phases per initial configuration. Standard mathematics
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
        generic future needs the full memory, the same `n − 1` phases per configuration as an
        arbitrary future (`ISM.forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic`,
        `Quantum/GenericMemory`). A qubit in a tilted field (`H₀₁ ≠ 0`, `H₀₀ ≠ H₁₁`) is generic
        (`Examples/TiltedQubitMemory`); `σₓ` fails only the last condition (`|V|²` is all `½`).
  - [ ] *How generic is generic?* (open): show that the three conditions hold for `H` off a
        proper real-algebraic subset (a measure-zero set) of Hermitian matrices.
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
  *The Born Representation Theorem and the Unistochastic Theorem* (arXiv:2608.04354);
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
