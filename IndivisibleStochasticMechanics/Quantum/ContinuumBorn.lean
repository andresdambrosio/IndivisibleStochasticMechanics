/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.BornKernel

/-!
# Localized Born kernels on continuous configuration spaces

On a countable configuration space the Born representation is
`Γ(t)(x | y) = |⟪δₓ, U t δ_y⟫|²` (`ISM.bornKernel`). On a continuum such as `ℝ` the point
states `δ_y` are not in `L²`, and `|Θ(x, y)|²` for an integral kernel of `U` is not a
probability density in `x`. Here we use **Markov kernels** instead of densities, with states
localized near each configuration:

* `ISM.bornMeasure ψ = |ψ(x)|² dμ(x)`, a probability measure for a unit vector of `L²(X, μ)`
  (`ISM.isProbabilityMeasure_bornMeasure`), depending continuously on `ψ` on every measurable
  set (`ISM.continuous_bornMeasure_apply`);
* for a unitary `V` on `L²(X, μ)` and a continuous family `y ↦ φ_y` of unit vectors, the
  **localized Born kernel** `Γ(A | y) = ∫_A |(V φ_y)(x)|² dμ(x)` (`ISM.localBornKernel`) is a
  Markov kernel (`ISM.isMarkovKernel_localBornKernel`);
* on a countable space with counting measure and exact point states it gives the Born weights
  `|⟪δₓ, V δ_y⟫|²` (`ISM.localBornKernel_pointState_singleton`), and the identity for `V = 1`
  (`ISM.localBornKernel_pointState_one`);
* on a space without atoms (Lebesgue measure on `ℝ`) it puts no mass on any point, so it is
  **never the identity kernel** (`ISM.localBornKernel_ne_id`): exact localization is
  impossible on a continuum, and `Γ(0)` is the spread `|φ_y|² dμ` of the localized states.

## Not here

The sharp limit: localized states `φ_y^ε` concentrating at `y` as `ε → 0`, and whether
`Γ^ε(t)` then has a limit for physical Hamiltonians.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

namespace ISM

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `∫ |ψ|² dμ = ‖ψ‖²` for `ψ ∈ L²(μ)`. -/
theorem lintegral_enorm_sq (ψ : Lp ℂ 2 μ) :
    ∫⁻ x, ‖ψ x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) two_ne_zero
    (Lp.aestronglyMeasurable ψ)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [← h, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ)]

/-- The **Born distribution** `|ψ(x)|² dμ(x)` of a wave function. -/
noncomputable def bornMeasure (ψ : Lp ℂ 2 μ) : Measure X := μ.withDensity fun x => ‖ψ x‖ₑ ^ 2

theorem bornMeasure_apply (ψ : Lp ℂ 2 μ) {A : Set X} (hA : MeasurableSet A) :
    bornMeasure ψ A = ENNReal.ofReal (‖LpToLpRestrictCLM X ℂ ℂ μ 2 A ψ‖ ^ 2) := by
  rw [bornMeasure, withDensity_apply _ hA, ← lintegral_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ A ψ] with x hx
  rw [hx]

theorem bornMeasure_univ (ψ : Lp ℂ 2 μ) : bornMeasure ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [bornMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_enorm_sq]

theorem isProbabilityMeasure_bornMeasure {ψ : Lp ℂ 2 μ} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (bornMeasure ψ) :=
  ⟨by rw [bornMeasure_univ, hψ]; simp⟩

theorem continuous_bornMeasure_apply {A : Set X} (hA : MeasurableSet A) :
    Continuous fun ψ : Lp ℂ 2 μ => bornMeasure ψ A := by
  simp_rw [bornMeasure_apply _ hA]
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

section Kernel

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The **localized Born kernel** of a unitary `V` on `L²(X, μ)`, relative to a continuous family
`y ↦ φ_y` of states localized near each configuration `y`: from `y`, the configuration at the
later time has distribution `|(V φ_y)(x)|² dμ(x)`. -/
noncomputable def localBornKernel (V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (φ : X → Lp ℂ 2 μ)
    (hφ : Continuous φ) : Kernel X X where
  toFun y := bornMeasure (V (φ y))
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hA =>
    ((continuous_bornMeasure_apply hA).comp (V.continuous.comp hφ)).measurable

theorem localBornKernel_apply (V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (φ : X → Lp ℂ 2 μ)
    (hφ : Continuous φ) (y : X) : localBornKernel V φ hφ y = bornMeasure (V (φ y)) := rfl

/-- For a unitary `V` and normalized localized states, the localized Born kernel is a Markov
kernel. -/
theorem isMarkovKernel_localBornKernel {V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hV : V ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) {φ : X → Lp ℂ 2 μ} (hφ : Continuous φ)
    (h1 : ∀ y, ‖φ y‖ = 1) : IsMarkovKernel (localBornKernel V φ hφ) := by
  refine ⟨fun y => isProbabilityMeasure_bornMeasure ?_⟩
  have := (Unitary.linearIsometryEquiv ⟨V, hV⟩).norm_map (φ y)
  rw [← h1 y]; exact this

end Kernel

section Countable

variable [MeasurableSingletonClass X]

/-- On a countable space with counting measure, `ψ(x) = ⟪δₓ, ψ⟫` for the normalized
indicator `δₓ`. -/
theorem inner_indicator_count (x : X) (ψ : Lp ℂ 2 (Measure.count : Measure X)) :
    ⟪indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℂ), ψ⟫_ℂ = ψ x := by
  rw [L2.inner_indicatorConstLp_one, integral_singleton]
  simp

/-- On a countable space with counting measure, the Born distribution of `ψ` gives mass
`|⟪δₓ, ψ⟫|²` to the point `x`. -/
theorem bornMeasure_count_singleton (ψ : Lp ℂ 2 (Measure.count : Measure X)) (x : X) :
    bornMeasure ψ {x} = ENNReal.ofReal
      (‖⟪indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℂ), ψ⟫_ℂ‖ ^ 2) := by
  rw [inner_indicator_count, bornMeasure, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- The normalized point states `δₓ` on a countable space with counting measure. -/
noncomputable def pointState (x : X) : Lp ℂ 2 (Measure.count : Measure X) :=
  indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℂ)

open Classical in
theorem inner_pointState (x y : X) :
    ⟪pointState x, pointState y⟫_ℂ = if x = y then 1 else 0 := by
  rw [pointState, pointState, L2.inner_indicatorConstLp_one_indicatorConstLp_one
    (measurableSet_singleton x) (measurableSet_singleton y) (by simp) (by simp)]
  by_cases h : x = y
  · subst h; simp
  · rw [Set.singleton_inter_eq_empty.mpr (by simpa using h)]; simp [h]

variable [TopologicalSpace X] [DiscreteTopology X] [OpensMeasurableSpace X]

/-- **Consistency with the countable case**: with exact point states, the localized Born kernel
has the Born weights `|⟪δₓ, V δ_y⟫|²` of the countable Born representation. -/
theorem localBornKernel_pointState_singleton (V : Lp ℂ 2 (Measure.count : Measure X) →L[ℂ]
    Lp ℂ 2 (Measure.count : Measure X)) (x y : X) :
    localBornKernel V pointState continuous_of_discreteTopology y {x} =
      ENNReal.ofReal (‖⟪pointState x, V (pointState y)⟫_ℂ‖ ^ 2) :=
  bornMeasure_count_singleton _ x

/-- With exact point states on a countable space, `V = 1` gives the identity kernel. -/
theorem localBornKernel_pointState_one [Countable X] :
    localBornKernel (1 : Lp ℂ 2 (Measure.count : Measure X) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure X)) pointState continuous_of_discreteTopology =
      Kernel.id := by
  classical
  ext1 y
  refine Measure.ext_of_singleton fun x => ?_
  rw [localBornKernel_pointState_singleton, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  change ENNReal.ofReal (‖⟪pointState x, pointState y⟫_ℂ‖ ^ 2) = _
  rw [inner_pointState]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

end Countable

section Atomless

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- **No exact localization on a continuum.** If `μ` gives zero mass to every point (e.g.
Lebesgue measure on `ℝ`), a localized Born kernel
never puts positive mass on a single configuration, so it is never the identity kernel:
`Γ(0) = id` is impossible, and the localized states `φ_y` can only approximate points. -/
theorem localBornKernel_singleton_eq_zero [MeasurableSingletonClass X] (hμ : ∀ x, μ {x} = 0)
    (V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (φ : X → Lp ℂ 2 μ) (hφ : Continuous φ) (x y : X) :
    localBornKernel V φ hφ y {x} = 0 := by
  rw [localBornKernel_apply, bornMeasure, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (hμ x)

theorem localBornKernel_ne_id [MeasurableSingletonClass X] [Nonempty X] (hμ : ∀ x, μ {x} = 0)
    (V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (φ : X → Lp ℂ 2 μ) (hφ : Continuous φ) :
    localBornKernel V φ hφ ≠ Kernel.id := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty X›
  have := localBornKernel_singleton_eq_zero hμ V φ hφ y y
  rw [h, Kernel.id_apply, Measure.dirac_apply_of_mem rfl] at this
  exact one_ne_zero this

end Atomless

end ISM
