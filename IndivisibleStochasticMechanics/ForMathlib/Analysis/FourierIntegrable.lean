/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The `L²` Fourier transform of an integrable function

Candidate for upstreaming to Mathlib, which identifies the `L²` Fourier transform with the
Fourier integral only on Schwartz functions (`SchwartzMap.toLp_fourier_eq`). Here: if `f` is
integrable and square integrable, and its Fourier integral `𝓕 f` is square integrable, then
the `L²` Fourier transform of `f` is `𝓕 f` (`MeasureTheory.fourier_toLp_eq_of_integrable`).
The inverse transform is `MeasureTheory.Lp.fourierInv_ae_eq_integral`
(`ForMathlib/Analysis/SchrodingerOperator`).

The proof compares tempered distributions: the `L²` transform agrees with the distributional
one (`Lp.fourier_toTemperedDistribution_eq`), the distributional one of `f` is `𝓕 f` by the
multiplication formula `∫ 𝓕 f · g = ∫ f · 𝓕 g`
(`VectorFourier.integral_fourierIntegral_smul_eq_flip`), and `L²` functions are determined by
their distributions (`Lp.ker_toTemperedDistributionCLM_eq_bot`). The statement is standard
(Plancherel); the formalization is ours.
-/

@[expose] public section

open MeasureTheory FourierTransform SchwartzMap
open scoped InnerProductSpace

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The `L²` Fourier transform agrees with the Fourier integral on `L¹ ∩ L²`. -/
theorem fourier_toLp_eq_of_integrable {f : V → ℂ} (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hF2 : MemLp (𝓕 f) 2 volume) : 𝓕 (hf2.toLp f) = hF2.toLp (𝓕 f) := by
  have hinj := LinearMap.ker_eq_bot.1
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure V)) (p := 2))
  apply hinj
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext g
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have h1 : ∫ x, (𝓕 (g : V → ℂ)) x • (hf2.toLp f) x = ∫ x, (𝓕 (g : V → ℂ)) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]
  have h2 : ∫ x, g x • (hF2.toLp (𝓕 f)) x = ∫ x, g x • (𝓕 f) x := by
    refine integral_congr_ae ?_
    filter_upwards [hF2.coeFn_toLp] with x hx
    rw [hx]
  rw [SchwartzMap.fourier_coe, h1, h2]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner hf
    (g.integrable (μ := volume))
  simp only [smul_eq_mul] at this ⊢
  rw [show (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 f x * g x from by simp_rw [mul_comm]]
  rw [show (∫ x, 𝓕 (g : V → ℂ) x * f x) = ∫ x, f x * 𝓕 (g : V → ℂ) x from by
    simp_rw [mul_comm]]
  have hflip : (innerₗ V).flip = innerₗ V := LinearMap.ext₂ fun x y => real_inner_comm x y
  rw [hflip] at this
  exact this.symm

end MeasureTheory
