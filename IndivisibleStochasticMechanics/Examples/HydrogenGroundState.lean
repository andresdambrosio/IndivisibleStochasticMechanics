/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.Hydrogen
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The ground state of hydrogen

For `κ > 0` (`κ = Z` in atomic units), `e^{-κr}` is an eigenfunction of the hydrogen Hamiltonian
`H = -½ Δ - κ/r` on `L²(ℝ³)` with eigenvalue `-κ²/2`, the ground-state energy `-Z²/2` hartree
(`ISM.Hydrogen.exists_hydrogen_ground_state`).

`e^{-κr}` is not smooth at the origin, so it is not a Schwartz function. The proof has four steps:

* smooth it to `e^{-κ√(r² + ε²)}` (`ISM.Hydrogen.gsε`), compute its line derivatives, and
  integrate by parts twice against a Schwartz function `χ`, using Mathlib's
  `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`. Summing over an
  orthonormal basis gives `∫ gε Δχ = ∫ (Δ gε) χ` (`ISM.Hydrogen.integral_gsε_mul_laplacian`);
* let `ε → 0` by dominated convergence. The bound `|Δ gε| ≤ κ² + (d + 1) κ / r` is integrable
  against `χ` in dimension `d ≥ 2`. This gives `∫ e^{-κr} Δχ = ∫ e^{-κr} (κ² - (d - 1) κ/r) χ`
  (`ISM.Hydrogen.integral_gs_mul_laplacian`). In `ℝ³` the `2κ/r` cancels the Coulomb term;
* hence `⟪e^{-κr}, H φ⟫ = -κ²/2 ⟪e^{-κr}, φ⟫` for Schwartz `φ`, and for all `φ` in the domain
  because Schwartz functions are a core;
* so `e^{-κr}` is in the domain of `H† = H`, with `H e^{-κr} = -κ²/2 · e^{-κr}`.

## Not here

The excited states `-κ²/2n²` and the bound `H ≥ -κ²/2` are in
`Examples/HydrogenSpectrum.lean`, the continuous spectrum `[0, ∞)` in
`Examples/HydrogenContinuum.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace SchwartzMap LineDeriv Laplacian

namespace ISM.Hydrogen

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The smoothed radius `√(‖x‖² + ε²)`. -/
noncomputable def sr (ε : ℝ) (x : V) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

omit [InnerProductSpace ℝ V] in
theorem sr_pos {ε : ℝ} (hε : 0 < ε) (x : V) : 0 < sr ε x :=
  Real.sqrt_pos.mpr (by positivity)

omit [InnerProductSpace ℝ V] in
theorem sr_sq {ε : ℝ} (x : V) : sr ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem hasFDerivAt_sr {ε : ℝ} (hε : 0 < ε) (x : V) :
    HasFDerivAt (sr ε) ((sr ε x)⁻¹ • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : V => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, sr]
  have : 0 < √(‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [nsmul_eq_mul]; push_cast
  field_simp

/-- The smoothed ground state `e^{-κ √(‖x‖² + ε²)}`. -/
noncomputable def gsε (κ ε : ℝ) (x : V) : ℝ := Real.exp (-κ * sr ε x)

/-- Its radial derivative factor `-κ e / s`. -/
noncomputable def gsG (κ ε : ℝ) (x : V) : ℝ := -κ * gsε κ ε x * (sr ε x)⁻¹

theorem hasFDerivAt_gsε (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : V) :
    HasFDerivAt (gsε κ ε) (gsG κ ε x • innerSL ℝ x) x := by
  have := ((hasFDerivAt_sr hε x).const_mul (-κ)).exp
  refine this.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, gsG, gsε]
  ring

theorem hasFDerivAt_gsG (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : V) :
    HasFDerivAt (gsG κ ε)
      ((κ * gsε κ ε x * (κ / sr ε x ^ 2 + 1 / sr ε x ^ 3)) • innerSL ℝ x) x := by
  have hs := sr_pos hε x
  have h := ((hasFDerivAt_gsε κ hε x).const_mul (-κ)).mul
    ((hasDerivAt_inv hs.ne').comp_hasFDerivAt x (hasFDerivAt_sr hε x))
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, gsG, Function.comp_apply]
  field_simp
  ring

omit [InnerProductSpace ℝ V] in
theorem norm_le_sr (ε : ℝ) (x : V) : ‖x‖ ≤ sr ε x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

omit [InnerProductSpace ℝ V] in
theorem le_sr (ε : ℝ) (x : V) : ε ≤ sr ε x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

omit [InnerProductSpace ℝ V] in
theorem gsε_nonneg (κ ε : ℝ) (x : V) : 0 ≤ gsε κ ε x := (Real.exp_pos _).le

omit [InnerProductSpace ℝ V] in
theorem gsε_le_one {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (x : V) : gsε κ ε x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sr_pos hε x])

/-- The line derivative `∂ᵥ gsε = gsG ⟪x, v⟫`. -/
noncomputable def dgs (κ ε : ℝ) (v x : V) : ℝ := gsG κ ε x * ⟪x, v⟫

/-- The second line derivative `∂ᵥ ∂ᵥ gsε`. -/
noncomputable def ddgs (κ ε : ℝ) (v x : V) : ℝ :=
  κ * gsε κ ε x * (κ / sr ε x ^ 2 + 1 / sr ε x ^ 3) * ⟪x, v⟫ ^ 2 + gsG κ ε x * ⟪v, v⟫

theorem hasLineDerivAt_gsε (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (v x : V) :
    HasLineDerivAt ℝ (gsε κ ε) (dgs κ ε v x) x v := by
  have := (hasFDerivAt_gsε κ hε x).hasLineDerivAt v
  simpa [dgs] using this

theorem hasLineDerivAt_dgs (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (v x : V) :
    HasLineDerivAt ℝ (dgs κ ε v) (ddgs κ ε v x) x v := by
  have hi : HasFDerivAt (fun y : V => ⟪y, v⟫) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [real_inner_comm])
  have := ((hasFDerivAt_gsG κ hε x).mul hi).hasLineDerivAt v
  convert this using 1
  · rfl
  · rw [add_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, ddgs]
    ring

theorem abs_dgs_le {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (v x : V) :
    |dgs κ ε v x| ≤ κ * ‖v‖ := by
  have hs := sr_pos hε x
  have h1 := gsε_le_one hκ hε x
  have h0 := gsε_nonneg κ ε x
  have hx := norm_le_sr ε x
  rw [dgs, gsG, abs_mul]
  have hi : |⟪x, v⟫| ≤ sr ε x * ‖v‖ :=
    (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hg : |-κ * gsε κ ε x * (sr ε x)⁻¹| ≤ κ * (sr ε x)⁻¹ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hκ, abs_of_nonneg h0,
      abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hs.le)
  calc _ ≤ κ * (sr ε x)⁻¹ * (sr ε x * ‖v‖) :=
        mul_le_mul hg hi (abs_nonneg _) (by positivity)
    _ = κ * ‖v‖ := by field_simp

theorem abs_ddgs_le {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) (v x : V) :
    |ddgs κ ε v x| ≤ (κ ^ 2 + 2 * κ / ε) * ‖v‖ ^ 2 := by
  have hs := sr_pos hε x
  have h1 := gsε_le_one hκ hε x
  have h0 := gsε_nonneg κ ε x
  have hx := norm_le_sr ε x
  have he := le_sr ε x
  have hi : ⟪x, v⟫ ^ 2 ≤ sr ε x ^ 2 * ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm x v
    have h2 : |⟪x, v⟫| ≤ sr ε x * ‖v‖ :=
      this.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (sr ε x * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hinv : (sr ε x)⁻¹ ≤ 1 / ε := by
    rw [one_div]; exact inv_anti₀ hε he
  rw [ddgs, gsG, hvv]
  set s := sr ε x
  set g := gsε κ ε x
  have e1 : κ * g * (κ / s ^ 2 + 1 / s ^ 3) * ⟪x, v⟫ ^ 2 ≤
      κ * g * (κ / s ^ 2 + 1 / s ^ 3) * (s ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  have e2 : κ * g * (κ / s ^ 2 + 1 / s ^ 3) * (s ^ 2 * ‖v‖ ^ 2) =
      κ * g * (κ + s⁻¹) * ‖v‖ ^ 2 := by field_simp
  have e3 : 0 ≤ κ * g * (κ / s ^ 2 + 1 / s ^ 3) * ⟪x, v⟫ ^ 2 := by positivity
  have e4 : κ * g * (κ + s⁻¹) ≤ κ * (κ + 1 / ε) := by
    have : g * (κ + s⁻¹) ≤ 1 * (κ + 1 / ε) :=
      mul_le_mul h1 (by linarith) (by positivity) zero_le_one
    nlinarith
  have e5 : κ * g * s⁻¹ ≤ κ * (1 / ε) := by
    have : g * s⁻¹ ≤ 1 * (1 / ε) := mul_le_mul h1 hinv (by positivity) zero_le_one
    nlinarith
  have hv := sq_nonneg ‖v‖
  have p4 := mul_le_mul_of_nonneg_right e4 hv
  have p5 := mul_le_mul_of_nonneg_right e5 hv
  have p6 : 0 ≤ κ * g * s⁻¹ * ‖v‖ ^ 2 := by positivity
  have p7 : 0 ≤ κ ^ 2 * ‖v‖ ^ 2 := by positivity
  have p8 : 0 ≤ κ / ε * ‖v‖ ^ 2 := by positivity
  have q1 : κ * (κ + 1 / ε) * ‖v‖ ^ 2 = κ ^ 2 * ‖v‖ ^ 2 + κ / ε * ‖v‖ ^ 2 := by ring
  have q2 : κ * (1 / ε) * ‖v‖ ^ 2 = κ / ε * ‖v‖ ^ 2 := by ring
  have q3 : (κ ^ 2 + 2 * κ / ε) * ‖v‖ ^ 2 = κ ^ 2 * ‖v‖ ^ 2 + 2 * (κ / ε * ‖v‖ ^ 2) := by ring
  have q4 : -κ * g * s⁻¹ * ‖v‖ ^ 2 = -(κ * g * s⁻¹ * ‖v‖ ^ 2) := by ring
  rw [abs_le, q3, q4]
  constructor <;> linarith

theorem continuous_gsε (κ : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (gsε κ ε : V → ℝ) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_gsε κ hε x).continuousAt

theorem continuous_gsG (κ : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (gsG κ ε : V → ℝ) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_gsG κ hε x).continuousAt

theorem continuous_sr {ε : ℝ} (hε : 0 < ε) : Continuous (sr ε : V → ℝ) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_sr hε x).continuousAt

theorem continuous_dgs (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (v : V) : Continuous (dgs κ ε v) :=
  (continuous_gsG κ hε).mul (continuous_id.inner continuous_const)

theorem continuous_ddgs (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (v : V) : Continuous (ddgs κ ε v) := by
  have hs : Continuous (sr ε : V → ℝ) := continuous_sr hε
  have h2 : ∀ x : V, sr ε x ^ 2 ≠ 0 := fun x => pow_ne_zero _ (sr_pos hε x).ne'
  have h3 : ∀ x : V, sr ε x ^ 3 ≠ 0 := fun x => pow_ne_zero _ (sr_pos hε x).ne'
  unfold ddgs
  exact ((continuous_const.mul (continuous_gsε κ hε)).mul
    ((continuous_const.div (hs.pow 2) h2).add (continuous_const.div (hs.pow 3) h3))).mul
    ((continuous_id.inner continuous_const).pow 2) |>.add
    ((continuous_gsG κ hε).mul continuous_const)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_real_mul_schwartz {c : V → ℝ} (hc : Continuous c) {C : ℝ}
    (hC : ∀ x, |c x| ≤ C) (u : 𝓢(V, ℂ)) :
    Integrable (fun x => (c x : ℂ) * u x) volume :=
  (u.integrable.norm.const_mul C).mono'
    ((Complex.continuous_ofReal.comp hc).mul u.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem hasLineDerivAt_ofReal {f : V → ℝ} {f' : ℝ} {x v : V} (h : HasLineDerivAt ℝ f f' x v) :
    HasLineDerivAt ℝ (fun y => (f y : ℂ)) (f' : ℂ) x v :=
  HasDerivAt.ofReal_comp h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem hasLineDerivAt_schwartz (u : 𝓢(V, ℂ)) (v x : V) :
    HasLineDerivAt ℝ u (∂_{v} u x) x v :=
  (u.differentiableAt.hasFDerivAt).hasLineDerivAt v

/-- Two integrations by parts against the smoothed ground state. -/
theorem integral_gsε_mul_lineDeriv_lineDeriv {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(V, ℂ)) (v : V) :
    ∫ x, (gsε κ ε x : ℂ) * ∂_{v} (∂_{v} χ) x = ∫ x, (ddgs κ ε v x : ℂ) * χ x := by
  have hg1 : ∀ x : V, |gsε κ ε x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (gsε_nonneg κ ε x)]; exact gsε_le_one hκ hε x
  set χ1 : 𝓢(V, ℂ) := ∂_{v} χ
  set χ2 : 𝓢(V, ℂ) := ∂_{v} χ1
  have h1 : ∫ x, (gsε κ ε x : ℂ) * χ2 x = -∫ x, (dgs κ ε v x : ℂ) * χ1 x := by
    have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure V)) (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
      (f := fun x => (gsε κ ε x : ℂ)) (f' := fun x => (dgs κ ε v x : ℂ))
      (g := fun x => χ1 x) (g' := fun x => χ2 x)
      (integrable_real_mul_schwartz (continuous_dgs κ hε v) (abs_dgs_le hκ hε v) χ1)
      (integrable_real_mul_schwartz (continuous_gsε κ hε) hg1 χ2)
      (integrable_real_mul_schwartz (continuous_gsε κ hε) hg1 χ1)
      (fun x _ => hasLineDerivAt_ofReal (hasLineDerivAt_gsε κ hε v x))
      (fun x _ => hasLineDerivAt_schwartz χ1 v x)
    simpa using this
  have h2 : ∫ x, (dgs κ ε v x : ℂ) * χ1 x = -∫ x, (ddgs κ ε v x : ℂ) * χ x := by
    have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure V)) (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
      (f := fun x => (dgs κ ε v x : ℂ)) (f' := fun x => (ddgs κ ε v x : ℂ))
      (g := fun x => χ x) (g' := fun x => χ1 x)
      (integrable_real_mul_schwartz (continuous_ddgs κ hε v) (abs_ddgs_le hκ hε v) χ)
      (integrable_real_mul_schwartz (continuous_dgs κ hε v) (abs_dgs_le hκ hε v) χ1)
      (integrable_real_mul_schwartz (continuous_dgs κ hε v) (abs_dgs_le hκ hε v) χ)
      (fun x _ => hasLineDerivAt_ofReal (hasLineDerivAt_dgs κ hε v x))
      (fun x _ => hasLineDerivAt_schwartz χ v x)
    simpa using this
  rw [h1, h2, neg_neg]

/-- The Laplacian of the smoothed ground state. -/
noncomputable def lapGs (κ ε : ℝ) (x : V) : ℝ :=
  gsε κ ε x * (κ ^ 2 * ‖x‖ ^ 2 / sr ε x ^ 2 + κ * ‖x‖ ^ 2 / sr ε x ^ 3 -
    Module.finrank ℝ V * κ / sr ε x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem sum_ddgs (κ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : V) :
    ∑ i, ddgs κ ε (stdOrthonormalBasis ℝ V i) x = lapGs κ ε x := by
  set b := stdOrthonormalBasis ℝ V
  have h1 : ∑ i, ⟪x, b i⟫ ^ 2 = ‖x‖ ^ 2 := b.sum_sq_inner_left x
  have h2 : ∀ i, ⟪b i, b i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  simp only [ddgs, h2, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, h1,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_fin, lapGs, gsG]
  have hs : 0 < sr ε x := sr_pos hε x
  field_simp
  ring

/-- **Green's identity** for the smoothed ground state: `∫ gε Δχ = ∫ (Δ gε) χ`. -/
theorem integral_gsε_mul_laplacian {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(V, ℂ)) :
    ∫ x, (gsε κ ε x : ℂ) * Δ χ x = ∫ x, (lapGs κ ε x : ℂ) * χ x := by
  set b := stdOrthonormalBasis ℝ V
  have hg1 : ∀ x : V, |gsε κ ε x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (gsε_nonneg κ ε x)]; exact gsε_le_one hκ hε x
  have hΔ : ∀ x, Δ χ x = ∑ i, ∂_{b i} (∂_{b i} χ) x := fun x => by
    rw [SchwartzMap.laplacian_eq_sum b χ, _root_.sum_apply]
  simp_rw [hΔ, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ =>
    integrable_real_mul_schwartz (continuous_gsε κ hε) hg1 _]
  simp_rw [integral_gsε_mul_lineDeriv_lineDeriv hκ hε]
  rw [← integral_finsetSum _ fun i _ =>
    integrable_real_mul_schwartz (continuous_ddgs κ hε _) (abs_ddgs_le hκ hε _) _]
  congr 1; ext x
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_ddgs κ hε]

/-- `‖χ‖ / ‖x‖` is integrable in dimension at least two. -/
theorem integrable_schwartz_div_norm (hd : 2 ≤ Module.finrank ℝ V) (χ : 𝓢(V, ℂ)) :
    Integrable (fun x => ‖χ x‖ / ‖x‖) volume := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖χ x‖ ≤ C :=
    ⟨‖χ.toBoundedContinuousFunction‖, fun x =>
      χ.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  have hm : AEStronglyMeasurable (fun x => ‖χ x‖ / ‖x‖) volume :=
    (χ.continuous.norm.measurable.div measurable_norm).aestronglyMeasurable
  have h1 : IntegrableOn (fun x => ‖χ x‖ / ‖x‖) (Metric.ball 0 1) volume :=
    integrableOn_ball_of_norm_le_rpow (by omega) (α := 1) (C := C)
      (by exact_mod_cast (show 1 < Module.finrank ℝ V by omega))
      (Eventually.of_forall fun x => by
        rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hC x) (inv_nonneg.mpr (norm_nonneg _))) hm
  have h2 : IntegrableOn (fun x => ‖χ x‖ / ‖x‖) (Metric.ball (0 : V) 1)ᶜ volume := by
    refine (χ.integrable.norm.integrableOn).mono' hm.restrict ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl]
    refine Eventually.of_forall fun x hx => ?_
    have : 1 ≤ ‖x‖ := by simpa using hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (norm_nonneg _) this
  have := h1.union h2
  rwa [Set.union_compl_self, integrableOn_univ] at this

/-- The ground state `e^{-κ‖x‖}`. -/
noncomputable def gs (κ : ℝ) (x : V) : ℝ := Real.exp (-κ * ‖x‖)

/-- Its pointwise Laplacian away from the origin, `e^{-κr} (κ² - (d - 1) κ / r)`. -/
noncomputable def lapG (κ : ℝ) (x : V) : ℝ :=
  gs κ x * (κ ^ 2 - (Module.finrank ℝ V - 1) * κ / ‖x‖)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
theorem tendsto_sr (x : V) :
    Tendsto (fun n : ℕ => sr (1 / ((n : ℝ) + 1)) x) atTop (𝓝 ‖x‖) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Continuous fun e : ℝ => Real.sqrt (‖x‖ ^ 2 + e ^ 2) := by fun_prop
  have := (hc.tendsto 0).comp h
  simpa [Function.comp_def, sr, Real.sqrt_sq (norm_nonneg x)] using this

omit [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
theorem tendsto_gsε (κ : ℝ) (x : V) :
    Tendsto (fun n : ℕ => gsε κ (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (gs κ x)) :=
  (Real.continuous_exp.tendsto _).comp ((tendsto_sr x).const_mul (-κ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_lapGs (κ : ℝ) {x : V} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => lapGs κ (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (lapG κ x)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs := tendsto_sr x
  have h := (tendsto_gsε κ x).mul
    ((((hs.pow 2).inv₀ (by positivity)).const_mul (κ ^ 2 * ‖x‖ ^ 2)).add
      (((hs.pow 3).inv₀ (by positivity)).const_mul (κ * ‖x‖ ^ 2)) |>.sub
      ((hs.inv₀ hr.ne').const_mul (Module.finrank ℝ V * κ)))
  have e : gs κ x * (κ ^ 2 * ‖x‖ ^ 2 * (‖x‖ ^ 2)⁻¹ + κ * ‖x‖ ^ 2 * (‖x‖ ^ 3)⁻¹ -
      Module.finrank ℝ V * κ * ‖x‖⁻¹) = lapG κ x := by
    rw [lapG]; field_simp; ring
  rw [e] at h
  refine h.congr fun n => ?_
  rw [lapGs]; field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem abs_lapGs_le {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) {x : V} (hx : x ≠ 0) :
    |lapGs κ ε x| ≤ κ ^ 2 + (Module.finrank ℝ V + 1) * κ / ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs := sr_pos hε x
  have hxs := norm_le_sr ε x
  have h1 := gsε_le_one hκ hε x
  have h0 := gsε_nonneg κ ε x
  set s := sr ε x
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hA0 : 0 ≤ κ ^ 2 * ‖x‖ ^ 2 / s ^ 2 := by positivity
  have hA : κ ^ 2 * ‖x‖ ^ 2 / s ^ 2 ≤ κ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hxs 2) (by positivity)
  have hB0 : 0 ≤ κ * ‖x‖ ^ 2 / s ^ 3 := by positivity
  have hB : κ * ‖x‖ ^ 2 / s ^ 3 ≤ κ / ‖x‖ := by
    rw [div_le_div_iff₀ (by positivity) hr]
    have : ‖x‖ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr.le hxs 3
    nlinarith [mul_le_mul_of_nonneg_left this hκ]
  have hC0 : 0 ≤ d * κ / s := by positivity
  have hC : d * κ / s ≤ d * κ / ‖x‖ := div_le_div_of_nonneg_left (by positivity) hr hxs
  have hsum : |κ ^ 2 * ‖x‖ ^ 2 / s ^ 2 + κ * ‖x‖ ^ 2 / s ^ 3 - d * κ / s| ≤
      κ ^ 2 + (d + 1) * κ / ‖x‖ := by
    have e : (d + 1) * κ / ‖x‖ = d * κ / ‖x‖ + κ / ‖x‖ := by ring
    rw [abs_le, e]; constructor <;> linarith
  rw [lapGs, abs_mul, abs_of_nonneg h0]
  calc gsε κ ε x * _ ≤ 1 * (κ ^ 2 + (d + 1) * κ / ‖x‖) :=
        mul_le_mul h1 hsum (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

omit [FiniteDimensional ℝ V] in
theorem measurable_lapGs (κ ε : ℝ) :
    Measurable (lapGs κ ε : V → ℝ) := by
  unfold lapGs gsε sr; fun_prop

/-- **Green's identity for the ground state** `e^{-κr}`, in dimension at least two:
`∫ e^{-κr} Δχ = ∫ e^{-κr} (κ² - (d - 1) κ / r) χ` for every Schwartz `χ`. -/
theorem integral_gs_mul_laplacian {κ : ℝ} (hκ : 0 ≤ κ) (hd : 2 ≤ Module.finrank ℝ V)
    (χ : 𝓢(V, ℂ)) :
    ∫ x, (gs κ x : ℂ) * Δ χ x = ∫ x, (lapG κ x : ℂ) * χ x := by
  have : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (show 0 < Module.finrank ℝ V by omega)
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have h0 : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
    rw [ae_iff]; simp
  -- left side
  have hL : Tendsto (fun n => ∫ x, (gsε κ (ε n) x : ℂ) * Δ χ x) atTop
      (𝓝 (∫ x, (gs κ x : ℂ) * Δ χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖Δ χ x‖)
      (fun n => ((Complex.continuous_ofReal.comp (continuous_gsε κ (hε n))).mul
        (Δ χ).continuous).aestronglyMeasurable) (Δ χ).integrable.norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gsε_nonneg κ _ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (gsε_le_one hκ (hε n) x)
    · exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_gsε κ x)).mul_const _
  -- right side
  have hR : Tendsto (fun n => ∫ x, (lapGs κ (ε n) x : ℂ) * χ x) atTop
      (𝓝 (∫ x, (lapG κ x : ℂ) * χ x)) := by
    set c : ℝ := ((Module.finrank ℝ V : ℝ) + 1) * κ
    set bnd : V → ℝ := fun x => κ ^ 2 * ‖χ x‖ + c * (‖χ x‖ / ‖x‖)
    have hbnd : Integrable bnd volume :=
      (χ.integrable.norm.const_mul (κ ^ 2)).add
        ((integrable_schwartz_div_norm hd χ).const_mul c)
    have hmeas : ∀ n, AEStronglyMeasurable
        (fun x => (lapGs κ (ε n) x : ℂ) * χ x) (volume : Measure V) := fun n =>
      ((Complex.measurable_ofReal.comp (measurable_lapGs κ (ε n))).aestronglyMeasurable).mul
        χ.continuous.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence bnd hmeas hbnd (fun n => ?_) ?_
    · filter_upwards [h0] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := mul_le_mul_of_nonneg_right (abs_lapGs_le hκ (hε n) hx) (norm_nonneg (χ x))
      refine hb.trans (le_of_eq ?_)
      simp only [bnd, c]; ring
    · filter_upwards [h0] with x hx
      exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_lapGs κ hx)).mul_const _
  have e : ∀ n, ∫ x, (gsε κ (ε n) x : ℂ) * Δ χ x = ∫ x, (lapGs κ (ε n) x : ℂ) * χ x :=
    fun n => integral_gsε_mul_laplacian hκ (hε n) χ
  simp_rw [e] at hL
  exact tendsto_nhds_unique hL hR

/-- `e^{-b‖x‖}` is integrable in dimension at most three. -/
theorem integrable_exp_neg_mul_norm (hd : Module.finrank ℝ V ≤ 3) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V => Real.exp (-b * ‖x‖)) volume := by
  have hi := integrable_one_add_norm (E := V) (μ := volume) (r := 4)
    (by exact_mod_cast (show Module.finrank ℝ V < 4 by omega))
  refine (hi.const_mul (24 * Real.exp b / b ^ 4)).mono'
    (by fun_prop : Continuous fun x : V => Real.exp (-b * ‖x‖)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 : 0 < 1 + ‖x‖ := by positivity
  have hx := Real.pow_div_factorial_le_exp (b * (1 + ‖x‖)) (by positivity) 4
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg h1.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e : Real.exp (-b * ‖x‖) = Real.exp b * Real.exp (-(b * (1 + ‖x‖))) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, Real.exp_neg]
  have hpos : 0 < (b * (1 + ‖x‖)) ^ 4 := by positivity
  have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num)] at hx
  have hE := Real.exp_pos (b * (1 + ‖x‖))
  rw [mul_pow] at hpos hx
  field_simp
  nlinarith [Real.exp_pos b, mul_le_mul_of_nonneg_left hx (Real.exp_pos b).le]

/-- Three-dimensional Euclidean space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
theorem continuous_gs (κ : ℝ) : Continuous (gs κ : V → ℝ) := by unfold gs; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
theorem abs_gs_le {κ : ℝ} (hκ : 0 ≤ κ) (x : V) : |gs κ x| ≤ 1 := by
  rw [gs, abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])

/-- The hydrogen ground state `e^{-κr}` is in `L²(ℝ³)`. -/
theorem memLp_gs {κ : ℝ} (hκ : 0 < κ) : MemLp (fun x : ℝ³ => (gs κ x : ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ³ => gs κ x) volume :=
    (continuous_gs κ).aestronglyMeasurable
  have h : MemLp (fun x : ℝ³ => gs κ x) 2 volume := by
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    refine (integrable_exp_neg_mul_norm (V := ℝ³) (by simp) (show 0 < 2 * κ by positivity)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [gs, sq, ← Real.exp_add]; ring_nf
  exact h.ofReal

open scoped InnerProductSpace in
/-- The weak eigenvalue equation against Schwartz functions:
`⟪e^{-κr}, H φ⟫ = -κ²/2 ⟪e^{-κr}, φ⟫`. -/
theorem inner_gs_hydrogen_schwartz {κ : ℝ} (hκ : 0 < κ)
    (H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³))
    (hs0 : ∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³))
    (hact : ∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x)
    (φ : 𝓢(ℝ³, ℂ)) (hφ : φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain) :
    ⟪(memLp_gs hκ).toLp _, H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ =
      ((-(κ ^ 2 / 2) : ℝ) : ℂ) * ⟪(memLp_gs hκ).toLp _, φ.toLp 2 (volume : Measure ℝ³)⟫_ℂ := by
  obtain ⟨h0, hH0⟩ := hs0 φ
  set ψ₀ := (memLp_gs hκ).toLp (fun x : ℝ³ => (gs κ x : ℂ))
  have hg := continuous_gs (V := ℝ³) κ
  have hg1 := abs_gs_le (V := ℝ³) hκ.le
  -- the three integrals
  set I1 := ∫ x, (gs κ x : ℂ) * Δ φ x
  set I2 := ∫ x, ((gs κ x / ‖x‖ : ℝ) : ℂ) * φ x
  set I3 := ∫ x, (gs κ x : ℂ) * φ x
  have i1 : Integrable (fun x => (gs κ x : ℂ) * Δ φ x) volume :=
    integrable_real_mul_schwartz hg hg1 _
  have i3 : Integrable (fun x => (gs κ x : ℂ) * φ x) volume :=
    integrable_real_mul_schwartz hg hg1 _
  have i2 : Integrable (fun x : ℝ³ => ((gs κ x / ‖x‖ : ℝ) : ℂ) * φ x) volume := by
    refine (integrable_schwartz_div_norm (by simp) φ).mono'
      ((Complex.measurable_ofReal.comp ((continuous_gs κ).measurable.div
        measurable_norm)).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hg1 x))
      (norm_nonneg _)
  -- Green's identity
  have hG : I1 = (κ ^ 2 : ℂ) * I3 - 2 * κ * I2 := by
    have := integral_gs_mul_laplacian (V := ℝ³) hκ.le (by simp) φ
    simp only [I1, I2, I3]
    rw [this, ← integral_const_mul, ← integral_const_mul, ← integral_sub (i3.const_mul _)
      ((i2.const_mul _))]
    congr 1; ext x
    simp only [lapG, finrank_euclideanSpace, Fintype.card_fin]
    push_cast; ring
  -- the two inner products
  have hL : ⟪ψ₀, H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ = -(1 / 2 : ℂ) * I1 - κ * I2 := by
    simp only [I1, I2]
    rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul, ← integral_sub
      (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_gs hκ).coeFn_toLp, hact _ hφ h0,
      (-(1 / 2 : ℂ) • Δ φ).coeFn_toLp 2 (volume : Measure ℝ³),
      φ.coeFn_toLp 2 (volume : Measure ℝ³)] with x e1 e2 e3 e4
    rw [RCLike.inner_apply', e1, e2, hH0, e3, e4, Complex.conj_ofReal]
    simp only [smul_apply, smul_eq_mul]
    push_cast; ring
  have hR : ⟪ψ₀, φ.toLp 2 (volume : Measure ℝ³)⟫_ℂ = I3 := by
    simp only [I3]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_gs hκ).coeFn_toLp, φ.coeFn_toLp 2 (volume : Measure ℝ³)]
      with x e1 e4
    rw [RCLike.inner_apply', e1, e4, Complex.conj_ofReal]
  rw [hL, hR, hG]
  push_cast; ring

open scoped InnerProductSpace LinearPMap in
/-- **The hydrogen ground state.** For `κ > 0`, `e^{-κr}` is in the domain of the hydrogen
Hamiltonian `H = -½ Δ - κ/r` on `L²(ℝ³)`, and `H e^{-κr} = -κ²/2 · e^{-κr}`: the ground-state
energy of hydrogen, `-Z²/2` hartree. -/
theorem exists_hydrogen_ground_state {κ : ℝ} (hκ : 0 < κ) :
    ∃ H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³),
      IsSelfAdjoint H₀ ∧
      (∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³)) ∧
      IsSelfAdjoint H ∧ (∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain) ∧
      (∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x) ∧
      ∃ h : (memLp_gs hκ).toLp _ ∈ H.domain,
        H ⟨(memLp_gs hκ).toLp _, h⟩ = ((-(κ ^ 2 / 2) : ℝ) : ℂ) • (memLp_gs hκ).toLp _ := by
  obtain ⟨H₀, H, h0, -, hs0, hH, hdH, hact, hcore⟩ := exists_hydrogen κ
  set ψ₀ := (memLp_gs hκ).toLp (fun x : ℝ³ => (gs κ x : ℂ))
  set E : ℂ := ((-(κ ^ 2 / 2) : ℝ) : ℂ)
  have hweak : ∀ x : H.domain, ⟪ψ₀, H x⟫_ℂ = E * ⟪ψ₀, (x : Lp ℂ 2 (volume : Measure ℝ³))⟫_ℂ := by
    intro x
    obtain ⟨φ, hφ, t1, t2⟩ := hcore x x.2
    have l1 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ψ₀)) t2
    have l2 := (Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ψ₀)) t1).const_mul E
    have e : ∀ n, ⟪ψ₀, H ⟨(φ n).toLp 2 (volume : Measure ℝ³), hφ n⟩⟫_ℂ =
        E * ⟪ψ₀, (φ n).toLp 2 (volume : Measure ℝ³)⟫_ℂ := fun n =>
      inner_gs_hydrogen_schwartz hκ H₀ H hs0 hact (φ n) (hφ n)
    simp_rw [e] at l1
    exact tendsto_nhds_unique l1 l2
  have hall : ∀ x : H.domain, ⟪E • ψ₀, (x : Lp ℂ 2 (volume : Measure ℝ³))⟫_ℂ = ⟪ψ₀, H x⟫_ℂ :=
    fun x => by rw [inner_smul_left, hweak, Complex.conj_ofReal]
  have hadj : ψ₀ ∈ H†.domain := LinearPMap.mem_adjoint_domain_of_exists ψ₀ ⟨E • ψ₀, hall⟩
  have hHa : H† = H := LinearPMap.isSelfAdjoint_def.mp hH
  have hmem : ψ₀ ∈ H.domain := by rw [← hHa]; exact hadj
  refine ⟨H₀, H, h0, hs0, hH, hdH, hact, hmem, ?_⟩
  have hv := LinearPMap.adjoint_apply_eq hH.dense_domain ⟨ψ₀, hadj⟩ hall
  rw [← hv]
  exact ((LinearPMap.ext_iff.mp hHa).2 (x := ψ₀) (hf := hadj) (hg := hmem)).symm

end ISM.Hydrogen
