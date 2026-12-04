/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.PointSpectrum

/-!
# Multiplication operators on `L²`

Candidate for upstreaming to Mathlib.

For a real measurable `f`, multiplication by `f` on its maximal domain `{ψ | f ψ ∈ L²(μ)}` is
self-adjoint (`MeasureTheory.exists_isSelfAdjoint_mul`). As for operators with pure point
spectrum, no adjoint is computed by hand: the phases `e^{-i t f}` (`MeasureTheory.phaseMul`)
form a strongly continuous unitary group (`MeasureTheory.phaseGroup`), Stone's theorem
(converse half) makes `i` times its generator self-adjoint, and the generator is identified
exactly:

* if `f ψ ∈ L²`, dominated convergence (`MeasureTheory.Lp.tendsto_of_dominated`, with the bound
  `|e^{-iθ} - 1| ≤ |θ|`) gives `A ψ = -i f ψ` (`MeasureTheory.mem_generator_phaseGroup`);
* conversely, on the domain, an `L²`-convergent sequence of difference quotients has an a.e.
  convergent subsequence, whose pointwise limit is `-i f ψ`
  (`MeasureTheory.generator_phaseGroup_ae`), so `f ψ ∈ L²`.

This gives, by conjugation with the Fourier transform, the free Hamiltonian `-½ Δ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lintegral_enorm_sq (ψ : Lp ℂ 2 μ) :
    ∫⁻ x, ‖ψ x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) two_ne_zero
    (Lp.aestronglyMeasurable ψ)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [← h, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ)]

/-- **Dominated convergence in `L²`**: pointwise convergence with a square-integrable bound on
the differences gives convergence in `L²`. -/
theorem tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Lp ℂ 2 μ} {f : ι → α → ℂ} (hF : ∀ i, F i =ᵐ[μ] f i) {G : Lp ℂ 2 μ} {g : α → ℝ}
    (hg : MemLp g 2 μ) (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x - G x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (G x))) :
    Tendsto F l (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun i => ∫⁻ x, ‖f i x - G x‖ₑ ^ 2 ∂μ) l (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂μ := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ 2)
      (Eventually.of_forall fun i =>
        (((Lp.aestronglyMeasurable (F i)).congr (hF i)).sub
          (Lp.aestronglyMeasurable _)).eNorm.pow_const 2)
      ?_ ?_ ?_
    · filter_upwards [hb] with i hi
      filter_upwards [hi] with x hx
      gcongr
      exact eNorm_le_iff_norm_le.mpr
        (hx.trans (le_abs_self _) |>.trans_eq (Real.norm_eq_abs _).symm)
    · have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) two_ne_zero
        hg.aestronglyMeasurable
      simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
      rw [← h]
      exact ENNReal.pow_ne_top hg.eLpNorm_lt_top.ne
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun i => f i x - G x) l (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hx
      have h2 := (continuous_eNorm.tendsto (0 : ℂ)).comp h1
      rw [eNorm_zero] at h2
      have h3 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h2
      simpa [Function.comp_def] using h3
  have e : ∀ i, ∫⁻ x, ‖f i x - G x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖F i - G‖ ^ 2) := fun i => by
    rw [← lintegral_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F i) G, hF i] with x hs hf
    rw [hs, Pi.sub_apply, hf]
  simp_rw [e] at hsq
  have h2 : Tendsto (fun i => ‖F i - G‖ ^ 2) l (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsq
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3

theorem memLp_mul_of_bdd {u : α → ℂ} (hu : AEStronglyMeasurable u μ) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) (ψ : Lp ℂ 2 μ) : MemLp (fun x => u x * ψ x) 2 μ := by
  refine ((Lp.memLp ψ).const_mul C).mono (hu.mul (Lp.aestronglyMeasurable ψ))
    (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Multiplication by a bounded measurable function, as a bounded operator on `L²`. -/
noncomputable def mulBdd {u : α → ℂ} (hu : AEStronglyMeasurable u μ) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_mul_of_bdd hu hC ψ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        filter_upwards [Lp.coeFn_add φ ψ] with x hx
        rw [hx]; simp [mul_add]
      map_smul' := fun c ψ => by
        rw [← MemLp.toLp_const_smul]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    C fun ψ => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul_of_bdd hu hC ψ).coeFn_toLp] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem coeFn_mulBdd {u : α → ℂ} (hu : AEStronglyMeasurable u μ) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) (ψ : Lp ℂ 2 μ) : mulBdd hu hC ψ =ᵐ[μ] fun x => u x * ψ x :=
  (memLp_mul_of_bdd hu hC ψ).coeFn_toLp

theorem norm_mulBdd_of_norm_eq_one {u : α → ℂ} (hu : AEStronglyMeasurable u μ)
    (h1 : ∀ x, ‖u x‖ = 1) (ψ : Lp ℂ 2 μ) :
    ‖mulBdd hu (fun x => (h1 x).le) ψ‖ = ‖ψ‖ := by
  refine le_antisymm ?_ ?_
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (f := mulBdd hu (fun x => (h1 x).le) ψ)
      (g := ψ) (by filter_upwards [coeFn_mulBdd hu (fun x => (h1 x).le) ψ] with x hx
                   simp [hx, h1])
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (g := mulBdd hu (fun x => (h1 x).le) ψ)
      (f := ψ) (by filter_upwards [coeFn_mulBdd hu (fun x => (h1 x).le) ψ] with x hx
                   simp [hx, h1])

end MeasureTheory.Lp

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

/-- The unitaries `e^{-i t f}`: multiplication by a phase. -/
noncomputable def phaseMul (hf : AEStronglyMeasurable f μ) (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Lp.mulBdd (u := HilbertBasis.phase f t) (by
      unfold HilbertBasis.phase
      exact (Complex.continuous_exp.comp_aestronglyMeasurable
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hf.const_mul t).neg)).mul aestronglyMeasurable_const))))
    (fun x => (HilbertBasis.norm_phase f t x).le)

theorem coeFn_phaseMul (hf : AEStronglyMeasurable f μ) (t : ℝ) (ψ : Lp ℂ 2 μ) :
    phaseMul hf t ψ =ᵐ[μ] fun x => HilbertBasis.phase f t x * ψ x :=
  Lp.coeFn_mulBdd _ _ ψ

theorem phaseMul_zero (hf : AEStronglyMeasurable f μ) : phaseMul hf 0 = 1 := by
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseMul hf 0 ψ] with x hx
  rw [hx, HilbertBasis.phase_zero, one_mul]; rfl

theorem phaseMul_add (hf : AEStronglyMeasurable f μ) (s t : ℝ) :
    phaseMul hf (s + t) = phaseMul hf s * phaseMul hf t := by
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseMul hf (s + t) ψ, coeFn_phaseMul hf s (phaseMul hf t ψ),
    coeFn_phaseMul hf t ψ] with x h1 h2 h3
  change _ = (phaseMul hf s (phaseMul hf t ψ) : α → ℂ) x
  rw [h1, h2, h3, HilbertBasis.phase_add, mul_assoc]

theorem phaseMul_mem_unitary (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    phaseMul hf t ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearMap := (phaseMul hf t).toLinearMap
      norm_map' := Lp.norm_mulBdd_of_norm_eq_one _ (HilbertBasis.norm_phase f t) }
  have hs : Function.Surjective L := fun ψ => ⟨phaseMul hf (-t) ψ, by
    change phaseMul hf t (phaseMul hf (-t) ψ) = ψ
    have := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => T ψ) (phaseMul_add hf t (-t))
    rw [add_neg_cancel, phaseMul_zero] at this
    exact this.symm⟩
  exact (Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective L hs)).2

/-- The strongly continuous unitary group `t ↦ e^{-i t f}` on `L²(μ)`. -/
noncomputable def phaseGroup (hf : AEStronglyMeasurable f μ) :
    StronglyContSemigroup ℂ (Lp ℂ 2 μ) where
  toFun t := phaseMul hf t
  map_zero' := by simpa using phaseMul_zero hf
  map_add' s t := by simpa using phaseMul_add hf s t
  tendsto_zero' ψ := by
    refine Lp.tendsto_of_dominated (l := 𝓝 (0 : ℝ≥0)) (fun t => coeFn_phaseMul hf t ψ)
      (g := fun x => 2 * ‖ψ x‖) ((Lp.memLp ψ).norm.const_mul 2)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · calc ‖HilbertBasis.phase f t x * ψ x - ψ x‖ ≤ ‖HilbertBasis.phase f t x * ψ x‖ + ‖ψ x‖ :=
            norm_sub_le _ _
        _ = 2 * ‖ψ x‖ := by rw [norm_mul, HilbertBasis.norm_phase]; ring
    · have hc : Continuous fun t : ℝ≥0 => HilbertBasis.phase f t x := by
        unfold HilbertBasis.phase; fun_prop
      have := (hc.tendsto 0).mul_const (ψ x)
      simpa [HilbertBasis.phase_zero] using this

theorem phaseGroup_apply (hf : AEStronglyMeasurable f μ) (t : ℝ≥0) :
    phaseGroup hf t = phaseMul hf t := rfl

/-- If `f ψ ∈ L²`, then `ψ` is in the domain of the generator and `A ψ = -i f ψ`. -/
theorem mem_generator_phaseGroup (hf : AEStronglyMeasurable f μ) {ψ : Lp ℂ 2 μ}
    (hψ : MemLp (fun x => (f x : ℂ) * ψ x) 2 μ) :
    ∃ h : ψ ∈ (phaseGroup hf).generator.domain,
      (phaseGroup hf).generator ⟨ψ, h⟩ = (-Complex.I) • hψ.toLp _ := by
  refine StronglyContSemigroup.mem_domain_of_tendsto _ ?_
  set G := (-Complex.I) • hψ.toLp _
  have hG : G =ᵐ[μ] fun x => -Complex.I * ((f x : ℂ) * ψ x) := by
    filter_upwards [Lp.coeFn_smul (-Complex.I) (hψ.toLp _), hψ.coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  refine Lp.tendsto_of_dominated (l := 𝓝[>] (0 : ℝ≥0)) (f := fun h x =>
      ((h : ℝ) : ℂ)⁻¹ * (HilbertBasis.phase f h x - 1) * ψ x)
    (fun h => ?_) (g := fun x => 2 * ‖(f x : ℂ) * ψ x‖) (hψ.norm.const_mul 2) ?_ ?_
  · filter_upwards [Lp.coeFn_smul (((h : ℝ) : ℂ)⁻¹) (phaseGroup hf h ψ - ψ),
      Lp.coeFn_sub (phaseGroup hf h ψ) ψ, coeFn_phaseMul hf h ψ] with x h1 h2 h3
    rw [show (phaseGroup hf).quot h ψ = ((h : ℝ) : ℂ)⁻¹ • (phaseGroup hf h ψ - ψ) from rfl,
      h1, Pi.smul_apply, h2, Pi.sub_apply, phaseGroup_apply, h3,
      smul_eq_mul]
    ring
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [hG] with x hx
    rw [hx]
    have hh' : (0 : ℝ) < h := hh
    have hb : ‖HilbertBasis.phase f h x - 1‖ ≤ h * |f x| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(h * f x))
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hh'] at this
      convert this using 3
      simp only [HilbertBasis.phase]; ring_nf
    calc ‖((h : ℝ) : ℂ)⁻¹ * (HilbertBasis.phase f h x - 1) * ψ x -
          -Complex.I * ((f x : ℂ) * ψ x)‖
        ≤ ‖((h : ℝ) : ℂ)⁻¹ * (HilbertBasis.phase f h x - 1) * ψ x‖ +
          ‖-Complex.I * ((f x : ℂ) * ψ x)‖ := norm_sub_le _ _
      _ ≤ |f x| * ‖ψ x‖ + ‖(f x : ℂ) * ψ x‖ := by
          gcongr
          · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh'.le]
            gcongr
            rw [inv_mul_le_iff₀ hh']; exact hb
          · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      _ = 2 * ‖(f x : ℂ) * ψ x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  · filter_upwards [hG] with x hx
    rw [hx, ← mul_assoc]
    exact (HilbertBasis.tendsto_phase_quot f x).mul_const (ψ x)

/-- On the domain of the generator, `A ψ = -i f ψ` almost everywhere. -/
theorem generator_phaseGroup_ae (hf : AEStronglyMeasurable f μ) {ψ : Lp ℂ 2 μ}
    (hψ : ψ ∈ (phaseGroup hf).generator.domain) :
    (phaseGroup hf).generator ⟨ψ, hψ⟩ =ᵐ[μ] fun x => -Complex.I * ((f x : ℂ) * ψ x) := by
  set A := (phaseGroup hf).generator ⟨ψ, hψ⟩
  set h : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹
  have hh : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => ((h n : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by simp [h, one_div]
      exact NNReal.tendsto_coe.mp (by rw [NNReal.coe_zero]; exact h1)
    · simp [h]
  have hL : Tendsto (fun n => (phaseGroup hf).quot (h n) ψ) atTop (𝓝 A) :=
    ((phaseGroup hf).tendsto_generator ⟨ψ, hψ⟩).comp hh
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂μ, ∀ n, ((phaseGroup hf).quot (h n) ψ : Lp ℂ 2 μ) x =
      ((h n : ℝ) : ℂ)⁻¹ * (HilbertBasis.phase f (h n) x - 1) * ψ x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_smul (((h n : ℝ) : ℂ)⁻¹) (phaseGroup hf (h n) ψ - ψ),
      Lp.coeFn_sub (phaseGroup hf (h n) ψ) ψ, coeFn_phaseMul hf (h n) ψ] with x h1 h2 h3
    rw [show (phaseGroup hf).quot (h n) ψ = ((h n : ℝ) : ℂ)⁻¹ • (phaseGroup hf (h n) ψ - ψ)
      from rfl, h1, Pi.smul_apply, h2, Pi.sub_apply, phaseGroup_apply, h3, smul_eq_mul]
    ring
  filter_upwards [hae, hrep] with x hx hr
  simp_rw [hr] at hx
  have hlim := ((HilbertBasis.tendsto_phase_quot f x).comp
    (hh.comp hns.tendsto_atTop)).mul_const (ψ x)
  rw [← mul_assoc]
  exact tendsto_nhds_unique hx hlim

/-- The domain of the generator is exactly `{ψ | f ψ ∈ L²}`. -/
theorem mem_generator_phaseGroup_iff (hf : AEStronglyMeasurable f μ) (ψ : Lp ℂ 2 μ) :
    ψ ∈ (phaseGroup hf).generator.domain ↔ MemLp (fun x => (f x : ℂ) * ψ x) 2 μ := by
  refine ⟨fun h => ?_, fun h => (mem_generator_phaseGroup hf h).1⟩
  refine ((Lp.memLp ((phaseGroup hf).generator ⟨ψ, h⟩)).const_mul Complex.I).ae_eq ?_
  filter_upwards [generator_phaseGroup_ae hf h] with x hx
  rw [hx, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- **Multiplication operators are self-adjoint**: for a real measurable `f`, multiplication by
`f` on its maximal domain `{ψ | f ψ ∈ L²}` is a self-adjoint operator on `L²(μ)`. -/
theorem exists_isSelfAdjoint_mul (hf : AEStronglyMeasurable f μ) :
    ∃ H : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ, IsSelfAdjoint H ∧
      (∀ ψ, ψ ∈ H.domain ↔ MemLp (fun x => (f x : ℂ) * ψ x) 2 μ) ∧
      ∀ ψ (hψ : ψ ∈ H.domain), H ⟨ψ, hψ⟩ =ᵐ[μ] fun x => (f x : ℂ) * ψ x := by
  refine ⟨Complex.I • (phaseGroup hf).generator,
    (phaseGroup hf).isSelfAdjoint_smul_generator (fun t => phaseMul_mem_unitary hf t),
    fun ψ => mem_generator_phaseGroup_iff hf ψ, fun ψ hψ => ?_⟩
  have hA := generator_phaseGroup_ae hf (ψ := ψ) hψ
  rw [LinearPMap.smul_apply]
  filter_upwards [Lp.coeFn_smul Complex.I ((phaseGroup hf).generator ⟨ψ, hψ⟩), hA]
    with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
    one_mul]

end MeasureTheory
