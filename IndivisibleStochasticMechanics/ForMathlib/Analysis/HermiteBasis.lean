/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The Hermite basis of `L²(ℝ)`

Candidate for upstreaming to Mathlib.

The functions `xⁿ e^{-x²/2}` (`gaussMomentLp`) are linearly independent in `L²(ℝ)`
(`linearIndependent_gaussMomentLp`) and their span is dense (`orthogonal_span_gaussMomentLp`).
Gram–Schmidt then gives a Hilbert basis `hermiteBasis : HilbertBasis ℕ ℂ (L²(ℝ))` whose
`n`-th vector spans, together with the earlier ones, exactly the functions `p(x) e^{-x²/2}` with
`deg p ≤ n` (`span_hermiteBasis_Iic`): these are the Hermite functions.

Density is the classical argument (see e.g. Reed–Simon, *Methods of Modern Mathematical
Physics* I, ch. V): if `F ∈ L²` is orthogonal to every `xⁿ e^{-x²/2}`, then
expanding `e^{ixt}` in its power series (the interchange is justified by the integrable bound
`e^{-x²/2 + |t||x|} |F(x)|`) shows that the Fourier transform of `e^{-x²/2} F` vanishes
(`integral_gauss_mul_exp_eq_zero`); Fourier uniqueness, which we deduce from the uniqueness of
characteristic functions of finite measures (`Measure.ext_of_charFun`) applied to the positive
and negative parts, gives `F = 0` (`ae_eq_zero_of_moments`).
-/

@[expose] public section

open MeasureTheory Complex InnerProductSpace
open scoped ENNReal Nat


/-- **Fourier uniqueness for integrable real functions**: if `∫ g(x) e^{i x t} dx = 0` for every
`t`, then `g = 0` almost everywhere. -/
theorem ae_eq_zero_of_integral_mul_exp_eq_zero {g : ℝ → ℝ} (hg : Integrable g)
    (h : ∀ t : ℝ, ∫ x, (g x : ℂ) * exp (x * t * I) = 0) : g =ᵐ[volume] 0 := by
  set p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  set q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (-g x)
  have hp : AEMeasurable p := hg.aemeasurable.ennreal_ofReal
  have hq : AEMeasurable q := hg.aemeasurable.neg.ennreal_ofReal
  have : IsFiniteMeasure (volume.withDensity p) :=
    isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  have : IsFiniteMeasure (volume.withDensity q) :=
    isFiniteMeasure_withDensity_ofReal hg.neg.hasFiniteIntegral
  have key : ∀ (f : ℝ → ℝ), Integrable f → ∀ t : ℝ,
      charFun (volume.withDensity fun x => ENNReal.ofReal (f x)) t =
        ∫ x, ((max (f x) 0 : ℝ) : ℂ) * exp (x * t * I) := by
    intro f hf t
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
      hf.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul, RCLike.inner_apply, conj_trivial]
    push_cast; ring_nf
  have hint : ∀ (f : ℝ → ℝ), Integrable f → ∀ t : ℝ,
      Integrable fun x => ((max (f x) 0 : ℝ) : ℂ) * exp (x * t * I) := by
    intro f hf t
    refine (hf.pos_part.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [← ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hgn : Integrable (fun x => -g x) := hg.neg
  have hc : charFun (volume.withDensity p) = charFun (volume.withDensity q) := by
    funext t
    rw [key g hg, key (fun x => -g x) hgn, ← sub_eq_zero, ← integral_sub (hint g hg t)
      (hint _ hgn t), ← h t]
    congr 1; funext x
    rw [← sub_mul]; congr 1
    rcases le_total 0 (g x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hpq := (withDensity_eq_iff_of_sigmaFinite hp hq).mp (Measure.ext_of_charFun hc)
  filter_upwards [hpq] with x hx
  simp only [p, q] at hx
  rcases lt_trichotomy (g x) 0 with h1 | h1 | h1
  · rw [ENNReal.ofReal_of_nonpos h1.le] at hx
    exact absurd hx.symm (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · simpa using h1
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -g x ≤ 0)] at hx
    exact absurd hx (ENNReal.ofReal_pos.mpr h1).ne'

/-- `e^{-x²/2 + c|x|}` is square integrable. -/
theorem memLp_two_gauss_exp_abs (c : ℝ) :
    MemLp (fun x : ℝ => ((Real.exp (-x ^ 2 / 2 + c * |x|) : ℝ) : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hi : Integrable (fun x : ℝ => Real.exp (2 * c ^ 2) * Real.exp (-(1 / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have e : ‖((Real.exp (-x ^ 2 / 2 + c * |x|) : ℝ) : ℂ)‖ ^ 2 =
      Real.exp (2 * (-x ^ 2 / 2 + c * |x|)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    norm_num
  rw [Real.norm_of_nonneg (sq_nonneg _), e, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : 2 * c * |x| ≤ x ^ 2 / 2 + 2 * c ^ 2 := by
    nlinarith [sq_nonneg (|x| / 2 - c), sq_abs x]
  nlinarith [h1]

/-- **Vanishing moments force a vanishing Fourier transform**: if `F ∈ L²(ℝ)` is orthogonal to
all `xⁿ e^{-x²/2}`, then `∫ e^{-x²/2} F(x) e^{i x t} dx = 0` for every `t`. -/
theorem integral_gauss_mul_exp_eq_zero {F : ℝ → ℂ} (hF : MemLp F 2 volume)
    (h : ∀ n : ℕ, ∫ x : ℝ, (x : ℂ) ^ n * (Real.exp (-x ^ 2 / 2) : ℂ) * F x = 0)
    (t : ℝ) :
    ∫ x : ℝ, (Real.exp (-x ^ 2 / 2) : ℂ) * F x * exp (x * t * I) = 0 := by
  set G : ℝ → ℂ := fun x => (Real.exp (-x ^ 2 / 2) : ℂ)
  set f : ℕ → ℝ → ℂ := fun n x => (I * t) ^ n / n ! * ((x : ℂ) ^ n * G x * F x)
  have hpt : ∀ x : ℝ, G x * F x * exp (x * t * I) = ∑' n, f n x := by
    intro x
    rw [exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [f]; rw [mul_pow, mul_pow]; ring
  have hdom : Integrable fun x : ℝ =>
      ((Real.exp (-x ^ 2 / 2 + |t| * |x|) : ℝ) : ℂ) * F x :=
    (memLp_two_gauss_exp_abs |t|).integrable_mul hF
  have hmeas : ∀ n, AEStronglyMeasurable (f n) volume := fun n =>
    (by fun_prop : Continuous fun x : ℝ =>
      (I * t) ^ n / n ! * ((x : ℂ) ^ n * G x)).aestronglyMeasurable.mul
      hF.aestronglyMeasurable |>.congr (Filter.Eventually.of_forall fun x => by simp [f, mul_assoc])
  have hnorm : ∀ n x, ‖f n x‖ₑ = ENNReal.ofReal ((|t| * |x|) ^ n / n ! *
      Real.exp (-x ^ 2 / 2) * ‖F x‖) := by
    intro n x
    rw [← ofReal_norm]
    congr 1
    simp only [f, G, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _)]
    ring
  have hf' : ∑' n, ∫⁻ x, ‖f n x‖ₑ ≠ ∞ := by
    simp_rw [hnorm]
    have hae : ∀ n, AEMeasurable (fun x : ℝ =>
        ENNReal.ofReal ((|t| * |x|) ^ n / n ! * Real.exp (-x ^ 2 / 2) * ‖F x‖)) := fun n =>
      ((by fun_prop : Measurable fun x : ℝ =>
        (|t| * |x|) ^ n / n ! * Real.exp (-x ^ 2 / 2)).aemeasurable.mul
          hF.aestronglyMeasurable.norm.aemeasurable).ennreal_ofReal
    rw [← lintegral_tsum hae]
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hdom.2)
    set c := Real.exp (-x ^ 2 / 2) * ‖F x‖
    have hc : 0 ≤ c := by positivity
    simp_rw [mul_assoc]
    have hs : ∑' n : ℕ, (|t| * |x|) ^ n / n ! = Real.exp (|t| * |x|) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) hc)
      ((Real.summable_pow_div_factorial (|t| * |x|)).mul_right c), tsum_mul_right, hs,
      ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_add]
    congr 1; simp only [c]; ring
  rw [show (fun x : ℝ => G x * F x * exp (x * t * I)) = fun x => ∑' n, f n x from funext hpt,
    integral_tsum hmeas hf']
  refine (tsum_congr fun n => ?_).trans tsum_zero
  show ∫ x : ℝ, (I * t) ^ n / n ! * ((x : ℂ) ^ n * G x * F x) = 0
  rw [integral_const_mul, h, mul_zero]

/-- Conjugating a Fourier integral flips the frequency. -/
theorem integral_conj_mul_exp {g : ℝ → ℂ} (t : ℝ) :
    ∫ x : ℝ, (starRingEnd ℂ (g x)) * exp (x * t * I) =
      starRingEnd ℂ (∫ x : ℝ, g x * exp (x * ((-t : ℝ) : ℂ) * I)) := by
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, ← Complex.exp_conj, conj_ofReal, conj_I, ofReal_neg, map_neg]
  ring_nf

/-- Fourier uniqueness for integrable complex functions. -/
theorem ae_eq_zero_of_integral_mul_exp_eq_zero' {g : ℝ → ℂ} (hg : Integrable g)
    (h : ∀ t : ℝ, ∫ x, g x * exp (x * t * I) = 0) : g =ᵐ[volume] 0 := by
  have hint : ∀ (u : ℝ → ℂ), Integrable u → ∀ t : ℝ,
      Integrable fun x => u x * exp (x * t * I) :=
    fun u hu t => hu.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [← ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hc : ∀ t : ℝ, ∫ x : ℝ, (starRingEnd ℂ (g x)) * exp (x * t * I) = 0 := fun t => by
    rw [integral_conj_mul_exp, h, map_zero]
  have hcg : Integrable fun x => starRingEnd ℂ (g x) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have hre : (fun x => (g x).re) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_mul_exp_eq_zero hg.re fun t => ?_
    have e : ∀ x : ℝ, ((g x).re : ℂ) * exp (x * t * I) =
        (2 : ℂ)⁻¹ * (g x * exp (x * t * I) + starRingEnd ℂ (g x) * exp (x * t * I)) := by
      intro x; rw [Complex.re_eq_add_conj]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_add (hint g hg t) (hint _ hcg t), h, hc, add_zero, mul_zero]
  have him : (fun x => (g x).im) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_mul_exp_eq_zero hg.im fun t => ?_
    have e : ∀ x : ℝ, ((g x).im : ℂ) * exp (x * t * I) =
        (2 * I)⁻¹ * (g x * exp (x * t * I) - starRingEnd ℂ (g x) * exp (x * t * I)) := by
      intro x; rw [Complex.im_eq_sub_conj]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub (hint g hg t) (hint _ hcg t), h, hc, sub_zero, mul_zero]
  filter_upwards [hre, him] with x h1 h2
  exact Complex.ext h1 h2

/-- **Density of `xⁿ e^{-x²/2}`, the analytic core**: a square-integrable `F` orthogonal to every
`xⁿ e^{-x²/2}` vanishes almost everywhere. -/
theorem ae_eq_zero_of_moments {F : ℝ → ℂ} (hF : MemLp F 2 volume)
    (h : ∀ n : ℕ, ∫ x : ℝ, (x : ℂ) ^ n * (Real.exp (-x ^ 2 / 2) : ℂ) * F x = 0) :
    F =ᵐ[volume] 0 := by
  have hG : MemLp (fun x : ℝ => ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) 2 volume := by
    simpa using memLp_two_gauss_exp_abs 0
  have hg : Integrable fun x : ℝ => ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) * F x :=
    hG.integrable_mul hF
  have h0 := ae_eq_zero_of_integral_mul_exp_eq_zero' hg (integral_gauss_mul_exp_eq_zero hF h)
  filter_upwards [h0] with x hx
  have hne : ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  exact (mul_eq_zero.mp hx).resolve_left hne

/-- The functions `xⁿ e^{-x²/2}`. -/
noncomputable def gaussMoment (n : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ n * (Real.exp (-x ^ 2 / 2) : ℂ)

theorem memLp_gaussMoment (n : ℕ) : MemLp (gaussMoment n) 2 volume := by
  refine ((memLp_two_gauss_exp_abs 1).const_mul (n ! : ℂ)).mono (by
    unfold gaussMoment; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussMoment, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, abs_of_pos (Real.exp_pos _), one_mul]
  rw [Real.exp_add]
  have := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
  rw [div_le_iff₀ (by positivity)] at this
  calc |x| ^ n * Real.exp (-x ^ 2 / 2) ≤ (Real.exp |x| * n !) * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = _ := by ring

/-- The functions `xⁿ e^{-x²/2}` as vectors of `L²(ℝ)`. -/
noncomputable def gaussMomentLp (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_gaussMoment n).toLp _

theorem inner_gaussMomentLp (n : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (gaussMomentLp n) F =
      ∫ x : ℝ, (x : ℂ) ^ n * (Real.exp (-x ^ 2 / 2) : ℂ) * F x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_gaussMoment n).coeFn_toLp] with x hx
  rw [gaussMomentLp, hx, gaussMoment]
  simp only [RCLike.inner_apply, map_mul, map_pow, conj_ofReal]
  ring

theorem orthogonal_span_gaussMomentLp :
    (Submodule.span ℂ (Set.range gaussMomentLp))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun F hF => ?_
  have h : ∀ n, inner ℂ (gaussMomentLp n) F = 0 := fun n =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self n)) hF
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_moments (Lp.memLp F) fun n => ?_
  rw [← inner_gaussMomentLp, h]

theorem coeFn_sum_smul_gaussMomentLp (s : Finset ℕ) (g : ℕ → ℂ) :
    ⇑(∑ i ∈ s, g i • gaussMomentLp i) =ᵐ[volume]
      fun x => ∑ i ∈ s, g i * gaussMoment i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a • gaussMomentLp a) (∑ i ∈ s, g i • gaussMomentLp i),
      Lp.coeFn_smul (g a) (gaussMomentLp a), (memLp_gaussMoment a).coeFn_toLp, ih]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h4, Finset.sum_insert ha, Pi.smul_apply, gaussMomentLp, h3,
      smul_eq_mul]

theorem linearIndependent_gaussMomentLp : LinearIndependent ℂ gaussMomentLp := by
  rw [linearIndependent_iff']
  intro s g hs i hi
  set p : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
  have hae : ∀ᵐ x : ℝ ∂volume, p.eval (x : ℂ) = 0 := by
    have hz : ⇑(∑ i ∈ s, g i • gaussMomentLp i) =ᵐ[volume] 0 := by
      rw [hs]; exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [coeFn_sum_smul_gaussMomentLp s g, hz] with x h1 h2
    rw [h1, Pi.zero_apply] at h2
    have hne : ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have : (∑ j ∈ s, g j * (x : ℂ) ^ j) * (Real.exp (-x ^ 2 / 2) : ℂ) = 0 := by
      rw [Finset.sum_mul]; simpa [gaussMoment, mul_assoc] using h2
    simpa [p, Polynomial.eval_finsetSum] using (mul_eq_zero.mp this).resolve_right hne
  have hinf : {x : ℝ | p.eval (x : ℂ) = 0}.Infinite := by
    intro hfin
    have h0 : volume {x : ℝ | ¬ p.eval (x : ℂ) = 0} = 0 := ae_iff.mp hae
    have hu := measure_union_null (hfin.measure_zero volume) h0
    rw [show {x : ℝ | p.eval (x : ℂ) = 0} ∪ {x : ℝ | ¬ p.eval (x : ℂ) = 0} = Set.univ
      from Set.union_compl_self _, Real.volume_univ] at hu
    exact ENNReal.top_ne_zero hu
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((hinf.image Complex.ofReal_injective.injOn).mono (by
      rintro _ ⟨x, hx, rfl⟩; exact hx))
  have := congrArg (fun q : Polynomial ℂ => q.coeff i) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using this

/-- **The Hermite basis of `L²(ℝ)`**: Gram–Schmidt applied to `xⁿ e^{-x²/2}`. -/
noncomputable def hermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (gramSchmidtNormed_orthonormal linearIndependent_gaussMomentLp)
    (by rw [span_gramSchmidtNormed_range, span_gramSchmidt]; exact orthogonal_span_gaussMomentLp)

theorem coe_hermiteBasis : ⇑hermiteBasis = gramSchmidtNormed ℂ gaussMomentLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The first `n + 1` Hermite functions span the functions `p(x) e^{-x²/2}` with `deg p ≤ n`. -/
theorem span_hermiteBasis_Iic (n : ℕ) :
    Submodule.span ℂ (hermiteBasis '' Set.Iic n) =
      Submodule.span ℂ (gaussMomentLp '' Set.Iic n) := by
  rw [coe_hermiteBasis, span_gramSchmidtNormed, span_gramSchmidt_Iic]
