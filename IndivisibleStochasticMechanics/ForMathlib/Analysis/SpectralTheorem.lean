/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.Cayley
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The spectral theorem for unbounded self-adjoint operators: functional calculus

Candidate for upstreaming to Mathlib. Second step of von Neumann's proof (J. von Neumann,
*Allgemeine Eigenwerttheorie Hermitescher Funktionaloperatoren*, Math. Ann. 102, 49 (1930)).
For a self-adjoint `H` with Cayley transform `U` (`ForMathlib/Analysis/Cayley.lean`), and
`f ∈ C₀(ℝ, ℂ)`, we set

`f(H) = g(U)`, `g(z) = f(i (1 + z)/(1 - z))` on the unit circle, `g(1) = 0`,

using Mathlib's continuous functional calculus for the normal operator `U`. The function `g` is
continuous on the circle because `f` vanishes at infinity and `i (1 + z)/(1 - z) → ±∞` as
`z → 1` (`Complex.continuousOn_circleFun`).

## Main results

* `IsSelfAdjoint.fc`: the functional calculus `f ↦ f(H)` on `C₀(ℝ, ℂ)`.
* `fc_add`, `fc_mul`, `fc_smul`, `fc_star`: it is a `*`-homomorphism.
* `norm_fc_le`: `‖f(H)‖ ≤ ‖f‖∞`.
* `fc_resolvent_spec`: for `f(x) = 1/(x + i)` (`Complex.resolventFun`), `f(H) = (H + i)⁻¹`,
  which ties the calculus to `H`.

## Spectral measures

For each `x`, `f ↦ ⟪x, f(H) x⟫` is a positive functional on `C_c(ℝ, ℝ)`, so the
Riesz–Markov–Kakutani theorem (Mathlib's `RealRMK.rieszMeasure`) gives a finite measure `μₓ` on
`ℝ`, the **spectral measure** (`IsSelfAdjoint.spectralMeasure`), with

* `⟪x, f(H) x⟫ = ∫ f dμₓ` (`IsSelfAdjoint.inner_fc_eq_integral`), the spectral theorem in
  measure form;
* `μₓ(ℝ) ≤ ‖x‖²` (`IsSelfAdjoint.spectralMeasure_univ_le`).

The bounded Borel calculus and the projection-valued measure are not here yet.
-/

@[expose] public section

open scoped ZeroAtInfty
open Filter Topology Metric

namespace Complex

/-- The inverse Cayley map on the unit circle, `z ↦ i (1 + z)/(1 - z)`, in real form. -/
noncomputable def invCayley (z : ℂ) : ℝ := -z.im / (1 - z.re)

theorem re_sq_add_im_sq_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [mem_sphere_zero_iff_norm.mp hz, Complex.normSq_apply] at h
  nlinarith

theorem re_lt_one_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (h1 : z ≠ 1) :
    z.re < 1 := by
  have h := re_sq_add_im_sq_of_mem_sphere hz
  rcases lt_or_eq_of_le (show z.re ≤ 1 by nlinarith [sq_nonneg z.im]) with h' | h'
  · exact h'
  · exfalso; apply h1
    have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
    exact Complex.ext (by simpa using h') (by simpa using him)

theorem invCayley_sq {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (h1 : z ≠ 1) :
    invCayley z ^ 2 = (1 + z.re) / (1 - z.re) := by
  have h := re_sq_add_im_sq_of_mem_sphere hz
  have hlt := re_lt_one_of_mem_sphere hz h1
  have hne : 1 - z.re ≠ 0 := by linarith
  rw [invCayley, div_pow, neg_sq, div_eq_div_iff (pow_ne_zero 2 hne) hne]
  nlinarith

theorem tendsto_one_sub_re :
    Tendsto (fun z : ℂ => 1 - z.re) (𝓝[sphere (0 : ℂ) 1 \ {1}] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun z : ℂ => 1 - z.re := continuous_const.sub Complex.continuous_re
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_pos.mpr (re_lt_one_of_mem_sphere hz.1 hz.2)

/-- As `z → 1` along the circle, `invCayley z → ±∞`. -/
theorem tendsto_invCayley :
    Tendsto invCayley (𝓝[sphere (0 : ℂ) 1 \ {1}] 1) (cocompact ℝ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ => (1 + z.re) / (1 - z.re))
      (𝓝[sphere (0 : ℂ) 1 \ {1}] 1) atTop := by
    have hnum : Tendsto (fun z : ℂ => 1 + z.re) (𝓝[sphere (0 : ℂ) 1 \ {1}] 1) (𝓝 2) := by
      have : Continuous fun z : ℂ => 1 + z.re := continuous_const.add Complex.continuous_re
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := sphere (0 : ℂ) 1 \ {1}))
      convert h using 2; norm_num
    have := Filter.Tendsto.pos_mul_atTop two_pos hnum
      (tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_re)
    simpa [div_eq_mul_inv] using this
  have h2 : Tendsto (fun z => Real.sqrt (invCayley z ^ 2)) (𝓝[sphere (0 : ℂ) 1 \ {1}] 1)
      atTop := by
    refine Real.tendsto_sqrt_atTop.comp (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (invCayley_sq hz.1 hz.2).symm
  refine h2.congr fun z => ?_
  rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

theorem continuousAt_invCayley {z : ℂ} (hz : z.re ≠ 1) : ContinuousAt invCayley z := by
  unfold invCayley
  exact (Complex.continuous_im.neg.continuousAt).div
    (continuous_const.sub Complex.continuous_re).continuousAt (sub_ne_zero.mpr (Ne.symm hz))

/-- A function `f ∈ C₀(ℝ)` transported to the unit circle: `f ∘ invCayley`, and `0` at `1`. -/
noncomputable def circleFun (f : C₀(ℝ, ℂ)) (z : ℂ) : ℂ :=
  if z = 1 then 0 else f (invCayley z)

theorem continuousOn_circleFun (f : C₀(ℝ, ℂ)) :
    ContinuousOn (circleFun f) (sphere (0 : ℂ) 1) := by
  intro z hz
  by_cases h1 : z = 1
  · subst h1
    rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt]
    have hf := (f.zero_at_infty').comp tendsto_invCayley
    have h0 : circleFun f 1 = 0 := by simp [circleFun]
    rw [h0]
    refine hf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have : w ≠ 1 := hw.2
    simp [circleFun, this]
  · have hre : z.re ≠ 1 := (re_lt_one_of_mem_sphere hz h1).ne
    have hc : ContinuousAt (fun w => f (invCayley w)) z :=
      f.continuous.continuousAt.comp (continuousAt_invCayley hre)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds h1] with w hw
    simp [circleFun, hw]

end Complex

namespace Complex

theorem circleFun_add (f g : C₀(ℝ, ℂ)) (z : ℂ) :
    circleFun (f + g) z = circleFun f z + circleFun g z := by
  unfold circleFun; split_ifs <;> simp

theorem circleFun_mul (f g : C₀(ℝ, ℂ)) (z : ℂ) :
    circleFun (f * g) z = circleFun f z * circleFun g z := by
  unfold circleFun; split_ifs <;> simp

theorem circleFun_smul (c : ℂ) (f : C₀(ℝ, ℂ)) (z : ℂ) :
    circleFun (c • f) z = c * circleFun f z := by
  unfold circleFun; split_ifs <;> simp

theorem circleFun_star (f : C₀(ℝ, ℂ)) (z : ℂ) :
    circleFun (star f) z = star (circleFun f z) := by
  unfold circleFun; split_ifs <;> simp

theorem norm_circleFun_le (f : C₀(ℝ, ℂ)) (z : ℂ) : ‖circleFun f z‖ ≤ ‖f‖ := by
  unfold circleFun; split_ifs
  · simp
  · exact f.toBCF.norm_coe_le_norm _

theorem ofReal_add_I_ne_zero (x : ℝ) : (x : ℂ) + I ≠ 0 := fun h => by
  simpa using congrArg Complex.im h

/-- The function `x ↦ 1 / (x + i)`, as an element of `C₀(ℝ, ℂ)`. -/
noncomputable def resolventFun : C₀(ℝ, ℂ) where
  toFun x := ((x : ℂ) + I)⁻¹
  continuous_toFun := (continuous_ofReal.add continuous_const).inv₀ ofReal_add_I_ne_zero
  zero_at_infty' := by
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun x => ?_) tendsto_norm_cobounded_atTop
    calc ‖x‖ = ‖((x : ℂ) + I).re‖ := by simp
      _ ≤ ‖(x : ℂ) + I‖ := by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _

@[simp] theorem resolventFun_apply (x : ℝ) : resolventFun x = ((x : ℂ) + I)⁻¹ := rfl

/-- On the circle, `1 / (invCayley z + i) = (1 - z) / (2 i)`. -/
theorem inv_invCayley_add_I {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (h1 : z ≠ 1) :
    ((invCayley z : ℂ) + I)⁻¹ = (2 * I)⁻¹ * (1 - z) := by
  have h := re_sq_add_im_sq_of_mem_sphere hz
  have hlt := re_lt_one_of_mem_sphere hz h1
  have hne : 1 - z.re ≠ 0 := by linarith
  set x := invCayley z with hxdef
  have hx : x * (1 - z.re) = -z.im := by
    rw [hxdef, invCayley]; field_simp
  have key : ((x : ℂ) + I) * (1 - z) = 2 * I := by
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, I_re, add_zero, sub_re, one_re, add_im,
        ofReal_im, I_im, zero_add, sub_im, one_im, zero_sub]
      norm_num
      linear_combination hx
    · simp only [mul_im, add_re, ofReal_re, I_re, add_zero, sub_im, one_im, zero_sub, add_im,
        ofReal_im, I_im, zero_add, sub_re, one_re]
      norm_num
      have : ((1 - z.re) - x * z.im) * (1 - z.re) = 2 * (1 - z.re) := by
        linear_combination (-z.im) * hx + h
      have := mul_right_cancel₀ hne this
      linarith
  have hx0 : (x : ℂ) + I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  have h2 : (2 * I : ℂ) ≠ 0 := by simp
  field_simp
  linear_combination (-1) * key

end Complex

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E}

open Complex

theorem isStarNormal_cayley (hH : IsSelfAdjoint H) : IsStarNormal hH.cayley :=
  isStarNormal_of_mem_unitary hH.cayley_mem_unitary

theorem spectrum_cayley_subset (hH : IsSelfAdjoint H) :
    spectrum ℂ hH.cayley ⊆ sphere (0 : ℂ) 1 :=
  spectrum.subset_circle_of_unitary hH.cayley_mem_unitary

theorem continuousOn_circleFun_spectrum (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ)) :
    ContinuousOn (circleFun f) (spectrum ℂ hH.cayley) :=
  (continuousOn_circleFun f).mono hH.spectrum_cayley_subset

/-- The **functional calculus** `f(H)` of a self-adjoint operator, for `f ∈ C₀(ℝ)`:
`f(H) = g(U)` with `U` the Cayley transform and `g = f ∘ invCayley` on the circle. -/
noncomputable def fc (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ)) : E →L[ℂ] E :=
  cfc (circleFun f) hH.cayley

theorem fc_add (hH : IsSelfAdjoint H) (f g : C₀(ℝ, ℂ)) :
    hH.fc (f + g) = hH.fc f + hH.fc g := by
  have := hH.isStarNormal_cayley
  rw [fc, funext (circleFun_add f g)]
  exact cfc_add _ _ (hf := hH.continuousOn_circleFun_spectrum f)
    (hg := hH.continuousOn_circleFun_spectrum g)

theorem fc_mul (hH : IsSelfAdjoint H) (f g : C₀(ℝ, ℂ)) :
    hH.fc (f * g) = hH.fc f * hH.fc g := by
  have := hH.isStarNormal_cayley
  rw [fc, funext (circleFun_mul f g)]
  exact cfc_mul _ _ _ (hf := hH.continuousOn_circleFun_spectrum f)
    (hg := hH.continuousOn_circleFun_spectrum g)

theorem fc_smul (hH : IsSelfAdjoint H) (c : ℂ) (f : C₀(ℝ, ℂ)) :
    hH.fc (c • f) = c • hH.fc f := by
  have := hH.isStarNormal_cayley
  rw [fc, funext (circleFun_smul c f)]
  exact cfc_const_mul c _ _ (hf := hH.continuousOn_circleFun_spectrum f)

theorem fc_star (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ)) :
    hH.fc (star f) = star (hH.fc f) := by
  rw [fc, funext (circleFun_star f)]
  exact cfc_star _ _

/-- `‖f(H)‖ ≤ ‖f‖∞`. -/
theorem norm_fc_le (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ)) : ‖hH.fc f‖ ≤ ‖f‖ := by
  have := hH.isStarNormal_cayley
  exact norm_cfc_le (norm_nonneg _) fun z _ => norm_circleFun_le f z

/-- `f(H)` for `f(x) = 1/(x + i)` is `(1 - U)/(2 i)`. -/
theorem fc_eq_of_resolvent (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ))
    (hf : ∀ x : ℝ, f x = ((x : ℂ) + I)⁻¹) :
    hH.fc f = (2 * I)⁻¹ • (1 - hH.cayley) := by
  have := hH.isStarNormal_cayley
  have hc : (spectrum ℂ hH.cayley).EqOn (circleFun f) (fun z => (2 * I)⁻¹ * (1 - z)) := by
    intro z hz
    simp only [circleFun]
    split_ifs with h1
    · simp [h1]
    · rw [hf, inv_invCayley_add_I (hH.spectrum_cayley_subset hz) h1]
  have e1 : cfc (fun z : ℂ => (2 * I)⁻¹ * (1 - z)) hH.cayley =
      (2 * I)⁻¹ • cfc (fun z : ℂ => 1 - z) hH.cayley := cfc_const_mul _ _ _
  have e2 : cfc (fun z : ℂ => 1 - z) hH.cayley =
      cfc (fun _ : ℂ => (1 : ℂ)) hH.cayley - cfc (fun z : ℂ => z) hH.cayley :=
    cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun z : ℂ => z) hH.cayley
  have e3 : cfc (fun _ : ℂ => (1 : ℂ)) hH.cayley = 1 := cfc_const_one ℂ hH.cayley
  have e4 : cfc (fun z : ℂ => z) hH.cayley = hH.cayley := cfc_id' ℂ hH.cayley
  rw [fc, cfc_congr hc, e1, e2, e3, e4]

/-- **`f(H)` for `f(x) = 1/(x + i)` is the resolvent `(H + i)⁻¹`**: it maps into the domain
and `(H + i) f(H) y = y`. This ties the functional calculus to `H`. -/
theorem fc_resolvent_spec (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ))
    (hf : ∀ x : ℝ, f x = ((x : ℂ) + I)⁻¹) (y : E) :
    ∃ x : H.domain, hH.fc f y = x ∧ H x + I • (x : E) = y := by
  obtain ⟨x, hx, hy⟩ := hH.cayleyR_spec y
  refine ⟨I⁻¹ • x, ?_, ?_⟩
  · rw [hH.fc_eq_of_resolvent f hf]
    simp only [cayley, smul_apply, hx, sub_sub_cancel, Submodule.coe_smul, smul_smul]
    congr 1
    field_simp
  · rw [LinearPMap.map_smul, Submodule.coe_smul, ← hy]
    rw [Complex.inv_I]
    simp only [neg_smul, smul_neg, smul_smul, Complex.I_mul_I]
    module

end IsSelfAdjoint

open scoped CompactlySupported ComplexOrder InnerProductSpace
open MeasureTheory

namespace CompactlySupportedContinuousMap

/-- A real compactly supported function, as a complex function vanishing at infinity. -/
noncomputable def ofRealC₀ (f : C_c(ℝ, ℝ)) : C₀(ℝ, ℂ) where
  toFun x := (f x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous
  zero_at_infty' := by
    have h : Tendsto f (cocompact ℝ) (𝓝 0) := f.hasCompactSupport.is_zero_at_infty
    have := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at this
    exact this

@[simp] theorem ofRealC₀_apply (f : C_c(ℝ, ℝ)) (x : ℝ) : ofRealC₀ f x = (f x : ℂ) := rfl

theorem ofRealC₀_add (f g : C_c(ℝ, ℝ)) : ofRealC₀ (f + g) = ofRealC₀ f + ofRealC₀ g := by
  ext x; simp

theorem ofRealC₀_smul (r : ℝ) (f : C_c(ℝ, ℝ)) :
    ofRealC₀ (r • f) = (r : ℂ) • ofRealC₀ f := by
  ext x; simp

theorem star_ofRealC₀ (f : C_c(ℝ, ℝ)) : star (ofRealC₀ f) = ofRealC₀ f := by
  ext x; simp

end CompactlySupportedContinuousMap

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E}

open Complex CompactlySupportedContinuousMap

/-- `f(H) ≥ 0` when `f ≥ 0`. -/
theorem fc_nonneg (hH : IsSelfAdjoint H) (f : C₀(ℝ, ℂ)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ hH.fc f := by
  have := hH.isStarNormal_cayley
  refine cfc_nonneg fun z _ => ?_
  unfold circleFun
  split_ifs
  · exact le_rfl
  · exact hf _

/-- For real `f`, `f(H)` is self-adjoint. -/
theorem isSelfAdjoint_fc_ofReal (hH : IsSelfAdjoint H) (f : C_c(ℝ, ℝ)) :
    _root_.IsSelfAdjoint (hH.fc (ofRealC₀ f)) := by
  rw [_root_.IsSelfAdjoint, ← hH.fc_star, star_ofRealC₀]

/-- The positive functional `f ↦ ⟪x, f(H) x⟫` on `C_c(ℝ, ℝ)`. -/
noncomputable def spectralFunctional (hH : IsSelfAdjoint H) (x : E) : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (⟪x, hH.fc (ofRealC₀ f) x⟫_ℂ).re
      map_add' := fun f g => by
        rw [ofRealC₀_add, hH.fc_add, _root_.add_apply, inner_add_right,
          Complex.add_re]
      map_smul' := fun r f => by
        rw [ofRealC₀_smul, hH.fc_smul, _root_.smul_apply, inner_smul_right,
          Complex.re_ofReal_mul]
        rfl }
    (fun f hf => by
      have hpos : 0 ≤ hH.fc (ofRealC₀ f) :=
        hH.fc_nonneg _ fun t => Complex.zero_le_real.mpr (hf t)
      have := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).2 x
      change 0 ≤ (⟪x, hH.fc (ofRealC₀ f) x⟫_ℂ).re
      have e : (⟪x, hH.fc (ofRealC₀ f) x⟫_ℂ).re = (⟪hH.fc (ofRealC₀ f) x, x⟫_ℂ).re := by
        rw [← inner_conj_symm (𝕜 := ℂ) x (hH.fc (ofRealC₀ f) x), Complex.conj_re]
      rw [e]; exact this)

/-- The **spectral measure** `μₓ` of `H` at the vector `x`. -/
noncomputable def spectralMeasure (hH : IsSelfAdjoint H) (x : E) : Measure ℝ :=
  RealRMK.rieszMeasure (hH.spectralFunctional x)

/-- **Spectral theorem (measure form)**: `⟪x, f(H) x⟫ = ∫ f dμₓ` for `f ∈ C_c(ℝ)`. -/
theorem inner_fc_eq_integral (hH : IsSelfAdjoint H) (x : E) (f : C_c(ℝ, ℝ)) :
    ⟪x, hH.fc (ofRealC₀ f) x⟫_ℂ = ((∫ t, f t ∂(hH.spectralMeasure x) : ℝ) : ℂ) := by
  rw [spectralMeasure, RealRMK.integral_rieszMeasure]
  have him : (⟪x, hH.fc (ofRealC₀ f) x⟫_ℂ).im = 0 := by
    have h := (hH.isSelfAdjoint_fc_ofReal f)
    have e : ⟪hH.fc (ofRealC₀ f) x, x⟫_ℂ = ⟪x, hH.fc (ofRealC₀ f) x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        h.star_eq]
    have := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) (hH.fc (ofRealC₀ f) x) x).trans e)
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext (by rfl) (by simpa using him)

instance (hH : IsSelfAdjoint H) (x : E) : (hH.spectralMeasure x).Regular :=
  RealRMK.regular_rieszMeasure _

/-- The total mass of `μₓ` is at most `‖x‖²`. -/
theorem spectralMeasure_univ_le (hH : IsSelfAdjoint H) (x : E) :
    hH.spectralMeasure x Set.univ ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K _ => iSup_le fun hK => ?_
  obtain ⟨f, hf1, -, hcs, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  set g : C_c(ℝ, ℝ) := ⟨f, hcs⟩
  refine (RealRMK.rieszMeasure_le_of_eq_one (hH.spectralFunctional x) (f := g)
    (fun t => (hf01 t).1) hK fun t ht => hf1 ht).trans (ENNReal.ofReal_le_ofReal ?_)
  change (⟪x, hH.fc (ofRealC₀ g) x⟫_ℂ).re ≤ ‖x‖ ^ 2
  have hn : ‖ofRealC₀ g‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => ?_
    change ‖((f t : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 t).1]
    exact (hf01 t).2
  have hA : ‖hH.fc (ofRealC₀ g)‖ ≤ 1 := (hH.norm_fc_le _).trans hn
  calc (⟪x, hH.fc (ofRealC₀ g) x⟫_ℂ).re ≤ ‖⟪x, hH.fc (ofRealC₀ g) x⟫_ℂ‖ :=
        Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖hH.fc (ofRealC₀ g) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖hH.fc (ofRealC₀ g)‖ * ‖x‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖x‖ * (1 * ‖x‖) := by gcongr
    _ = ‖x‖ ^ 2 := by ring

instance (hH : IsSelfAdjoint H) (x : E) : IsFiniteMeasure (hH.spectralMeasure x) :=
  ⟨(hH.spectralMeasure_univ_le x).trans_lt ENNReal.ofReal_lt_top⟩

end IsSelfAdjoint
