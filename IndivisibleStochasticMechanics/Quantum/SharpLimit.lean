/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.FreeHamiltonian
public import IndivisibleStochasticMechanics.ForMathlib.Analysis.FourierIntegrable
public import IndivisibleStochasticMechanics.ForMathlib.Analysis.SchrodingerOperator
public import IndivisibleStochasticMechanics.Quantum.ContinuumBorn

/-!
# No sharp Born representation on `ℝ`

On a countable configuration space, the Born representation of an indivisible process is
`Γ(t)(x | y) = |⟪δₓ, U t δ_y⟫|²`. On `ℝ` the point states `δ_y` are not in `L²`, so
`Quantum/ContinuumBorn` uses states `φ_y` localized near `y`, and shows that the resulting
kernel is never the identity at `t = 0`. Does a **sharp** Born representation exist as the
limit of localized ones, when `φ_y` concentrates at `y`?

For the free particle `H₀ = -½ d²/dx²` the answer is no. Take the Gaussian state
`φ_β ∝ e^{-πβx²}` centred at `0`, of width `1/√(4πβ)`, and let `β → ∞`. Its free evolution
is again a Gaussian (`ISM.FreeGaussian.freeGroup_gaussLp`), now of width growing like
`√β · t`: with `B = 1/β + 2πit`, `e^{-itH₀} e^{-πβx²} = β^{-1/2} B^{-1/2} e^{-πx²/B}`. So
`|e^{-itH₀} φ_β|² ≤ 1/(π t √(2β))` everywhere (`ISM.FreeGaussian.norm_sq_freeGroup_gaussLp_le`),
and the Born probability of any set `A` of finite length is at most `|A|/(π t √(2β))`
(`ISM.FreeGaussian.bornMeasure_freeGroup_gaussState_le`), which tends to `0`
(`ISM.FreeGaussian.tendsto_bornMeasure_freeGroup_gaussState`). Each `Γ_β(t)(· | 0)` is a
probability measure, yet every bounded set loses all its mass: the probability escapes to
infinity, and no Markov kernel is the limit. A sharper initial configuration means a broader
momentum distribution, hence faster spreading: the uncertainty principle at work.

So on a continuum the localized states cannot be removed: `Γ(0)` must stay smeared, as
`ISM.localBornKernel_ne_id` already shows at `t = 0`. The free spreading of Gaussian packets is
textbook; its use as a no-go for the sharp limit of localized Born kernels is ours.

The computation follows the Fourier transform through: Mathlib's Gaussian Fourier transform
(`fourier_gaussian_pi`), the phase `e^{-2π² i t ξ²}` of the free evolution, and the inverse
transform, using `MeasureTheory.fourier_toLp_eq_of_integrable` to pass between the `L²`
transform and the integral.

## Main results

* `ISM.FreeGaussian.freeGroup_gaussLp`: the free evolution of a Gaussian.
* `ISM.FreeGaussian.norm_sq_freeGroup_gaussLp_le`: the evolved density is at most
  `1/(2πβt)`.
* `ISM.FreeGaussian.tendsto_bornMeasure_freeGroup_gaussState`: no sharp limit.
-/

@[expose] public section

open Complex MeasureTheory FourierTransform
open scoped Real

namespace ISM.FreeGaussian


/-- The Gaussian `e^{-π b x²}` with a complex width parameter. -/
noncomputable def gauss (b : ℂ) (x : ℝ) : ℂ := cexp (-π * b * x ^ 2)

theorem norm_gauss (b : ℂ) (x : ℝ) : ‖gauss b x‖ = Real.exp (-π * b.re * x ^ 2) := by
  rw [gauss, Complex.norm_exp]
  congr 1
  simp [sq]

theorem integrable_gauss {b : ℂ} (hb : 0 < b.re) : Integrable (gauss b) := by
  have h : 0 < ((π : ℂ) * b).re := by simpa using mul_pos Real.pi_pos hb
  refine (integrable_cexp_neg_mul_sq h).congr (ae_of_all _ fun x => ?_)
  simp only [gauss]
  ring_nf

theorem memLp_gauss {b : ℂ} (hb : 0 < b.re) : MemLp (gauss b) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (integrable_gauss hb).aestronglyMeasurable]
  have h : 0 < 2 * π * b.re := by positivity
  refine (integrable_exp_neg_mul_sq h).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_gauss]
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem fourier_gauss {b : ℂ} (hb : 0 < b.re) :
    𝓕 (gauss b) = fun ξ => 1 / b ^ (1 / 2 : ℂ) * gauss (1 / b) ξ := by
  have := fourier_gaussian_pi hb
  show (𝓕 fun x : ℝ => cexp (-π * b * x ^ 2)) = _
  rw [this]
  funext ξ
  simp only [gauss]
  congr 2
  ring

theorem fourier_const_mul_gauss {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    𝓕 (fun x => c * gauss b x) = fun ξ => c * (1 / b ^ (1 / 2 : ℂ) * gauss (1 / b) ξ) := by
  have e : (fun x => c * gauss b x) = c • gauss b := rfl
  rw [e]
  show VectorFourier.fourierIntegral _ _ _ (c • gauss b) = _
  rw [VectorFourier.fourierIntegral_const_smul]
  show c • 𝓕 (gauss b) = _
  rw [fourier_gauss hb]
  rfl

theorem gauss_neg (b : ℂ) (x : ℝ) : gauss b (-x) = gauss b x := by
  simp [gauss]

theorem fourierInv_const_mul_gauss {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    𝓕⁻ (fun x => c * gauss b x) = fun x => c * (1 / b ^ (1 / 2 : ℂ) * gauss (1 / b) x) := by
  funext x
  rw [Real.fourierInv_eq_fourier_neg, fourier_const_mul_gauss hb]
  simp only [gauss_neg]

theorem re_one_div_pos {b : ℂ} (hb : 0 < b.re) : 0 < (1 / b).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos hb (Complex.normSq_pos.2 fun h => by simp [h] at hb)

/-- The free evolution multiplies `e^{-π ξ²/β}` by the phase `e^{-2π² i t ξ²}`. -/
theorem phase_mul_gauss (β t : ℝ) (c : ℂ) (ξ : ℝ) :
    HilbertBasis.phase (kineticSymbol (V := ℝ)) t ξ * (c * gauss (1 / β) ξ) =
      c * gauss (1 / β + 2 * π * t * I) ξ := by
  simp only [HilbertBasis.phase, kineticSymbol, gauss, Real.norm_eq_abs, sq_abs]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

/-- The Gaussian `e^{-π b x²}` as a vector of `L²(ℝ)`. -/
noncomputable def gaussLp {b : ℂ} (hb : 0 < b.re) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_gauss hb).toLp _

/-- **The free evolution of a Gaussian.** With `B = 1/β + 2π i t`,
`e^{-itH₀} e^{-πβx²} = β^{-1/2} B^{-1/2} e^{-πx²/B}`. -/
theorem freeGroup_gaussLp {β : ℝ} (hβ : 0 < β) (t : NNReal) :
    freeGroup (V := ℝ) t (gaussLp (b := β) (by simpa using hβ)) =ᵐ[volume] fun x =>
      1 / (β : ℂ) ^ (1 / 2 : ℂ) * (1 / (1 / β + 2 * π * t * I) ^ (1 / 2 : ℂ) *
        gauss (1 / (1 / β + 2 * π * t * I)) x) := by
  have hb : 0 < (β : ℂ).re := by simpa using hβ
  set B : ℂ := 1 / β + 2 * π * t * I with hBdef
  have hB : 0 < B.re := by
    have := re_one_div_pos hb
    simpa [hBdef] using this
  set c : ℂ := 1 / (β : ℂ) ^ (1 / 2 : ℂ) with hc
  have memF : MemLp (𝓕 (gauss β)) 2 volume := by
    rw [fourier_gauss hb]
    exact (memLp_gauss (re_one_div_pos hb)).const_mul _
  set G : ℝ → ℂ := fun ξ => c * gauss B ξ with hG
  have hG2 : MemLp G 2 volume := (memLp_gauss hB).const_mul c
  have hG1 : Integrable G := (integrable_gauss hB).const_mul c
  have h1 : fourierL2 (gaussLp (b := β) hb) = memF.toLp (𝓕 (gauss β)) :=
    fourier_toLp_eq_of_integrable (integrable_gauss hb) (memLp_gauss hb) memF
  have h2 : phaseMul aestronglyMeasurable_kineticSymbol (t : ℝ) (memF.toLp (𝓕 (gauss β))) =
      hG2.toLp G := by
    refine Lp.ext ?_
    filter_upwards [coeFn_phaseMul aestronglyMeasurable_kineticSymbol (t : ℝ)
      (memF.toLp (𝓕 (gauss β))), memF.coeFn_toLp, hG2.coeFn_toLp] with ξ e1 e2 e3
    rw [e1, e3, e2, fourier_gauss hb]
    exact phase_mul_gauss β t c ξ
  have h3 : (fourierL2.symm (hG2.toLp G) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ G := by
    have h := Lp.fourierInv_ae_eq_integral (hG2.toLp G) (hG1.congr hG2.coeFn_toLp.symm)
    have hfun : 𝓕⁻ ((hG2.toLp G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) = 𝓕⁻ G := by
      funext x
      rw [Real.fourierInv_eq, Real.fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hG2.coeFn_toLp] with v hv
      rw [hv]
    rw [hfun] at h
    exact h
  have e : freeGroup (V := ℝ) t (gaussLp (b := β) hb) = fourierL2.symm (hG2.toLp G) := by
    rw [freeGroup, StronglyContSemigroup.conj_apply, phaseGroup_apply, h1, h2]
  rw [e]
  filter_upwards [h3] with x hx
  rw [hx, hG, fourierInv_const_mul_gauss hB]

/-- `|e^{-itH₀} e^{-πβx²}|² ≤ 1 / (2πβt)` for `t > 0`: the packet spreads. -/
theorem norm_sq_freeGroup_gaussLp_le {β : ℝ} (hβ : 0 < β) {t : NNReal} (ht : 0 < t) :
    ∀ᵐ x ∂volume, ‖freeGroup (V := ℝ) t (gaussLp (b := β) (by simpa using hβ)) x‖ ^ 2 ≤
      1 / (2 * π * β * t) := by
  have hb : 0 < (β : ℂ).re := by simpa using hβ
  set B : ℂ := 1 / β + 2 * π * t * I with hBdef
  have hB : 0 < B.re := by
    have := re_one_div_pos hb
    simpa [hBdef] using this
  have hBim : B.im = 2 * π * t := by simp [hBdef]
  have hBn : 2 * π * t ≤ ‖B‖ := by
    rw [← hBim]; exact (le_abs_self _).trans (Complex.abs_im_le_norm B)
  have ht' : (0 : ℝ) < t := ht
  have hpos : 0 < 2 * π * (t : ℝ) := by positivity
  filter_upwards [freeGroup_gaussLp hβ t] with x hx
  rw [hx]
  have h1 : ‖1 / (β : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = 1 / β := by
    rw [norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hβ, div_pow, one_pow]
    norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  have h2 : ‖1 / B ^ (1 / 2 : ℂ)‖ ^ 2 = 1 / ‖B‖ := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_cpow_real, div_pow, one_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h3 : ‖gauss (1 / B) x‖ ^ 2 ≤ 1 := by
    rw [norm_gauss]
    have : -π * (1 / B).re * x ^ 2 ≤ 0 := by
      have := re_one_div_pos hB
      have : 0 ≤ π * (1 / B).re * x ^ 2 := by positivity
      linarith
    have h := Real.exp_le_one_iff.2 this
    nlinarith [Real.exp_pos (-π * (1 / B).re * x ^ 2)]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h1, h2]
  have hBpos : 0 < ‖B‖ := lt_of_lt_of_le hpos hBn
  calc 1 / β * (1 / ‖B‖ * ‖gauss (1 / B) x‖ ^ 2) ≤ 1 / β * (1 / ‖B‖ * 1) := by
        gcongr
    _ = 1 / (β * ‖B‖) := by field_simp
    _ ≤ 1 / (β * (2 * π * t)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hBn hβ.le
    _ = 1 / (2 * π * β * t) := by ring_nf

/-- `‖e^{-πβx²}‖²_{L²} = 1/√(2β)`. -/
theorem norm_sq_gaussLp {β : ℝ} (hβ : 0 < β) :
    ‖gaussLp (b := β) (by simpa using hβ)‖ ^ 2 = 1 / Real.sqrt (2 * β) := by
  have hb : 0 < (β : ℂ).re := by simpa using hβ
  have hint : Integrable (fun x : ℝ => Real.exp (-(2 * π * β) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h := ISM.lintegral_enorm_sq (gaussLp (b := β) hb)
  have e : ∫⁻ x, ‖(gaussLp (b := β) hb) x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x : ℝ, Real.exp (-(2 * π * β) * x ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (Real.exp_pos _).le)]
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_gauss hb).coeFn_toLp] with x hx
    rw [show (gaussLp (b := β) hb) x = gauss β x from hx, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_gauss, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    simp only [Complex.ofReal_re]
    ring
  rw [e, integral_gaussian] at h
  have h' := (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (sq_nonneg _)).1 h
  rw [← h']
  rw [show π / (2 * π * β) = (2 * β)⁻¹ by field_simp, Real.sqrt_inv, one_div]

/-- The normalized Gaussian state of width `1/√(4πβ)` centred at `0`. -/
noncomputable def gaussState (β : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if hβ : 0 < β then
    ((‖gaussLp (b := β) (by simpa using hβ)‖⁻¹ : ℝ) : ℂ) • gaussLp (b := β) (by simpa using hβ)
  else 0

theorem norm_gaussState {β : ℝ} (hβ : 0 < β) : ‖gaussState β‖ = 1 := by
  have hb : 0 < (β : ℂ).re := by simpa using hβ
  have hne : ‖gaussLp (b := β) hb‖ ≠ 0 := by
    intro h0
    have := norm_sq_gaussLp hβ
    rw [h0] at this
    have : 0 < 1 / Real.sqrt (2 * β) := by positivity
    linarith
  simp only [gaussState, hβ, ↓reduceDIte]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ hne]

/-- **The sharp limit fails on `ℝ`.** For the free particle at any time `t > 0`, the Born
probability that the Gaussian state concentrated at `0` (width `→ 0` as `β → ∞`) is found in a
set `A` of finite length is at most `|A| / (π t √(2β))`, which tends to `0`: as the initial
state sharpens, all of the probability escapes to infinity. -/
theorem bornMeasure_freeGroup_gaussState_le {β : ℝ} (hβ : 0 < β) {t : NNReal} (ht : 0 < t)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ISM.bornMeasure (freeGroup (V := ℝ) t (gaussState β)) A ≤
      ENNReal.ofReal (1 / (π * t * Real.sqrt (2 * β))) * volume A := by
  have hb : 0 < (β : ℂ).re := by simpa using hβ
  set ψ := gaussLp (b := β) hb
  set c : ℂ := ((‖ψ‖⁻¹ : ℝ) : ℂ)
  have hs : gaussState β = c • ψ := by simp only [gaussState, hβ, ↓reduceDIte]; rfl
  have ht' : (0 : ℝ) < t := ht
  have hsq : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.2 (by positivity)
  rw [ISM.bornMeasure, withDensity_apply _ hA, hs, map_smul, ← setLIntegral_const]
  refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
  filter_upwards [Lp.coeFn_smul c (freeGroup (V := ℝ) t ψ),
    norm_sq_freeGroup_gaussLp_le hβ ht] with x hx hb' _
  rw [hx, Pi.smul_apply, smul_eq_mul, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : ‖c‖ ^ 2 = Real.sqrt (2 * β) := by
    rw [show c = ((‖ψ‖⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_pow, norm_sq_gaussLp hβ, one_div, inv_inv]
  rw [norm_mul, mul_pow, hc]
  calc Real.sqrt (2 * β) * ‖(freeGroup (V := ℝ) t ψ) x‖ ^ 2
      ≤ Real.sqrt (2 * β) * (1 / (2 * π * β * t)) := by gcongr
    _ = 1 / (π * t * Real.sqrt (2 * β)) := by
      have h2 : Real.sqrt (2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by positivity)
      field_simp
      nlinarith [h2]

/-- The Born probabilities of every set of finite length tend to `0`. -/
theorem tendsto_bornMeasure_freeGroup_gaussState {t : NNReal} (ht : 0 < t) {A : Set ℝ}
    (hA : MeasurableSet A) (hfin : volume A ≠ ⊤) :
    Filter.Tendsto (fun β => ISM.bornMeasure (freeGroup (V := ℝ) t (gaussState β)) A)
      Filter.atTop (nhds 0) := by
  have ht' : (0 : ℝ) < t := ht
  have hK : Filter.Tendsto (fun β : ℝ => 1 / (π * t * Real.sqrt (2 * β))) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun β : ℝ => π * t * Real.sqrt (2 * β)) Filter.atTop
        Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
      exact Real.tendsto_sqrt_atTop.comp (Filter.tendsto_id.const_mul_atTop two_pos)
    exact h1.inv_tendsto_atTop.congr fun β => by simp only [Pi.inv_apply, one_div]
  have hU : Filter.Tendsto (fun β : ℝ => ENNReal.ofReal (1 / (π * t * Real.sqrt (2 * β))) *
      volume A) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hK) (Or.inr hfin)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
  exact bornMeasure_freeGroup_gaussState_le hβ ht hA

end ISM.FreeGaussian
