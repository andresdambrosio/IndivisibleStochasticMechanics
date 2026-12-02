/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.Oscillator
public import IndivisibleStochasticMechanics.Quantum.ContinuumBorn
public import IndivisibleStochasticMechanics.ForMathlib.Analysis.HermiteBasis

/-!
# The harmonic oscillator on `L²(ℝ)`

The oscillator in the position representation, in units where the oscillator length
`√(ħ / m ω)` is `1`. The Hermite functions (`hermiteBasis`, Gram–Schmidt of `xⁿ e^{-x²/2}`)
form a Hilbert basis of `L²(ℝ)`, so the diagonal construction of `Examples/Oscillator.lean`
applies: there is a self-adjoint `H` on `L²(ℝ)` with `H hₙ = ω (n + ½) hₙ`
(`ISM.exists_oscillator_position`).

For indivisible stochastic mechanics on the continuum, with configurations `x ∈ ℝ` and states
`φ_y` localized near each `y` (`ISM.localBornKernel`):

* the localized Born kernel `Γ(t)` is a Markov kernel at every time
  (`ISM.isMarkovKernel_oscillator_localBornKernel`);
* it is periodic with the classical period `2π / ω`
  (`ISM.oscillator_localBornKernel_periodic`), because `e^{-i T H} = -1` and Born
  probabilities do not see a global sign (`ISM.localBornKernel_neg`);
* after one period it is back to `Γ(0)`, which is **not** the identity on `ℝ`
  (`ISM.oscillator_localBornKernel_period`): the process returns to the initial spread of the
  localized states, never to exact positions.

## Not here

That this `H` is the differential operator `-½ d²/dx² + ½ x²` (in these units) on its domain,
i.e. that the Hermite functions are its eigenfunctions; the equivalence with the number
representation (Stone–von Neumann).

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

namespace ISM

open MeasureTheory ProbabilityTheory

theorem bornMeasure_neg {X : Type*} [MeasurableSpace X] {μ : Measure X} (ψ : Lp ℂ 2 μ) :
    bornMeasure (-ψ) = bornMeasure ψ := by
  refine withDensity_congr_ae ?_
  filter_upwards [Lp.coeFn_neg ψ] with x hx
  rw [hx, Pi.neg_apply, eNorm_neg]

/-- Born probabilities do not see a global sign of the evolution. -/
theorem localBornKernel_neg {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (φ : X → Lp ℂ 2 μ) (hφ : Continuous φ) :
    localBornKernel (-V) φ hφ = localBornKernel V φ hφ := by
  ext1 y
  rw [localBornKernel_apply, localBornKernel_apply, neg_apply,
    bornMeasure_neg]

/-- **The harmonic oscillator in the position representation**: on `L²(ℝ)` there is a
self-adjoint `H`, generating the unitary group diagonal in the Hermite functions, with
`H hₙ = ω (n + ½) hₙ`. -/
theorem exists_oscillator_position (ω : ℝ) :
    ∃ H : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      IsSelfAdjoint H ∧
      (hermiteBasis.diagGroup (oscEnergy ω)).generator = (-Complex.I) • H ∧
      ∀ n, ∃ hn : hermiteBasis n ∈ H.domain,
        H ⟨hermiteBasis n, hn⟩ = ((ω * (n + 1 / 2) : ℝ) : ℂ) • hermiteBasis n :=
  exists_oscillator hermiteBasis ω

variable (φ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (hφ : Continuous φ)

/-- The oscillator's localized Born process on `ℝ` is a Markov kernel at every time. -/
theorem isMarkovKernel_oscillator_localBornKernel (ω t : ℝ) (h1 : ∀ y, ‖φ y‖ = 1) :
    IsMarkovKernel (localBornKernel (hermiteBasis.diagOp (oscEnergy ω) t) φ hφ) :=
  isMarkovKernel_localBornKernel (hermiteBasis.diagOp_mem_unitary _ _) hφ h1

/-- **The continuum oscillator process is periodic** with the classical period `2π / ω`. -/
theorem oscillator_localBornKernel_periodic {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    localBornKernel (hermiteBasis.diagOp (oscEnergy ω) (t + 2 * Real.pi / ω)) φ hφ =
      localBornKernel (hermiteBasis.diagOp (oscEnergy ω) t) φ hφ := by
  rw [oscillator_add_period hermiteBasis hω, localBornKernel_neg]

/-- After one period the process is back to `Γ(0)`, the spread of the localized states, which
is not the identity kernel on `ℝ`. -/
theorem oscillator_localBornKernel_period {ω : ℝ} (hω : 0 < ω) :
    localBornKernel (hermiteBasis.diagOp (oscEnergy ω) (2 * Real.pi / ω)) φ hφ =
        localBornKernel (hermiteBasis.diagOp (oscEnergy ω) 0) φ hφ ∧
      localBornKernel (hermiteBasis.diagOp (oscEnergy ω) (2 * Real.pi / ω)) φ hφ ≠
        Kernel.id := by
  have h := oscillator_localBornKernel_periodic φ hφ hω 0
  rw [zero_add] at h
  exact ⟨h, localBornKernel_ne_id (fun x => Real.volume_singleton) _ φ hφ⟩

end ISM
