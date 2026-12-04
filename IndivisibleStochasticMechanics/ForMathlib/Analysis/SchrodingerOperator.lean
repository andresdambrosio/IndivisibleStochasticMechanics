/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.FreeHamiltonian
public import IndivisibleStochasticMechanics.ForMathlib.Analysis.KatoRellich

/-!
# Schrödinger operators `-½ Δ + W`: Kato's theorem

Candidate for upstreaming to Mathlib.

In dimension at most three, a real potential `W = W₁ + W₂` with `W₁ ∈ L²` and `W₂` bounded is
a small perturbation of the free Hamiltonian `H₀ = -½ Δ`, so `H₀ + W` is self-adjoint on the
domain of `H₀` (`MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add`; T. Kato, *Trans. Amer.
Math. Soc.* 70 (1951); Reed–Simon II, Thm. X.15). The proof follows Reed–Simon:

* `MeasureTheory.Lp.fourierInv_ae_eq_integral`: on `L¹ ∩ L²` the `L²` inverse Fourier transform
  is the Fourier integral, via tempered distributions;
* `MeasureTheory.integrable_of_memLp_kinetic`: if `φ, ‖ξ‖² φ ∈ L²` then `φ ∈ L¹`, by
  Cauchy–Schwarz against `(γ + 2π²‖ξ‖²)⁻¹ ∈ L²` (this is where `dim ≤ 3` enters);
* `MeasureTheory.ae_norm_le_of_memLp_kinetic`: hence functions in the domain of `H₀` are
  bounded, `‖ψ‖_∞ ≤ ‖(γ + K)⁻¹‖₂ (γ ‖ψ‖ + ‖H₀ ψ‖)`;
* `‖(γ + K)⁻¹‖₂ → 0` as `γ → ∞` (`MeasureTheory.tendsto_norm_inv_gamma_add`), so
  `‖W ψ‖ ≤ a ‖H₀ ψ‖ + b ‖ψ‖` with `a < 1`, and the Kato–Rellich theorem applies.
-/

@[expose] public section

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal NNReal SchwartzMap ContDiff

namespace MeasureTheory.Lp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Self-adjointness of the inverse Fourier integral against Schwartz functions. -/
theorem integral_fourierInv_schwartz_smul (u : SchwartzMap V ℂ) {φ : V → ℂ}
    (hφ : Integrable φ) :
    ∫ x, (𝓕⁻ u) x • φ x = ∫ ξ, u ξ • 𝓕⁻ φ ξ := by
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y; simp [real_inner_comm]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ V)
    Real.continuous_fourierChar (by simpa using (continuous_inner (𝕜 := ℝ) (E := V)))
    (u.integrable (μ := volume)) hφ
  rw [hflip] at this
  rw [SchwartzMap.fourierInv_coe]
  exact this

/-- **The `L²` and integral inverse Fourier transforms agree on `L¹ ∩ L²`.** -/
theorem fourierInv_ae_eq_integral (φ : Lp ℂ 2 (volume : Measure V)) (hφ : Integrable φ) :
    (𝓕⁻ φ : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] 𝓕⁻ (φ : V → ℂ) := by
  have hc : Continuous (𝓕⁻ (φ : V → ℂ)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (hφ.comp_neg)
  have hb : ∀ ξ, ‖𝓕⁻ (φ : V → ℂ) ξ‖ ≤ ∫ v, ‖φ v‖ := fun ξ => by
    rw [Real.fourierInv_eq_fourier_neg]; exact Real.norm_fourier_le_integral_norm _ _
  have hli : LocallyIntegrable (𝓕⁻ (φ : V → ℂ)) volume :=
    hc.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hli fun g g_smooth g_cpt => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp g_smooth
  set u := hg₁.toSchwartzMap hg₂
  have hu : ∀ x, (u x : ℂ) = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, g x • (𝓕⁻ φ : Lp ℂ 2 (volume : Measure V)) x =
      ((𝓕⁻ φ : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) u := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1
  have e2 : ∫ x, g x • 𝓕⁻ (φ : V → ℂ) x = ∫ ξ, u ξ • 𝓕⁻ (φ : V → ℂ) ξ := by
    congr 1
  rw [e1, e2, ← fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, integral_fourierInv_schwartz_smul u hφ]

end MeasureTheory.Lp

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem kineticSymbol_nonneg (ξ : V) : 0 ≤ kineticSymbol ξ := by
  unfold kineticSymbol; positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem one_add_sq_le_one_add_kineticSymbol (ξ : V) : 1 + ‖ξ‖ ^ 2 ≤ 1 + kineticSymbol ξ := by
  unfold kineticSymbol
  have : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [sq_nonneg ‖ξ‖]

/-- In dimension at most three, `(1 + ‖ξ‖²)⁻¹ ∈ L²`. -/
theorem memLp_two_inv_one_add_sq (hd : Module.finrank ℝ V ≤ 3) :
    MemLp (fun ξ : V => (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ : V => (1 + ‖ξ‖ ^ 2)⁻¹) volume :=
    (Continuous.inv₀ (f := fun ξ : V => 1 + ‖ξ‖ ^ 2) (by fun_prop)
      fun ξ => by positivity).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have hi := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 4)
    (by exact_mod_cast (show Module.finrank ℝ V < 4 by omega))
  refine hi.congr (Eventually.of_forall fun ξ => ?_)
  have hp : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only
  rw [show (-4 / 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, inv_pow]
  norm_num

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The weight `(γ + 2π²‖ξ‖²)⁻¹`, bounded by `(1 + ‖ξ‖²)⁻¹` for `γ ≥ 1`. -/
theorem norm_inv_gamma_add_le {γ : ℝ} (hγ : 1 ≤ γ) (ξ : V) :
    ‖((γ + kineticSymbol ξ)⁻¹ : ℂ)‖ ≤ (1 + ‖ξ‖ ^ 2)⁻¹ := by
  have h1 := one_add_sq_le_one_add_kineticSymbol ξ
  have h0 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hpos : 0 < γ + kineticSymbol ξ := by linarith [kineticSymbol_nonneg ξ]
  rw [show ((γ : ℂ) + (kineticSymbol ξ : ℂ))⁻¹ = (((γ + kineticSymbol ξ)⁻¹ : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_anti₀ h0 (by linarith)

theorem memLp_inv_gamma_add (hd : Module.finrank ℝ V ≤ 3) {γ : ℝ} (hγ : 1 ≤ γ) :
    MemLp (fun ξ : V => ((γ + kineticSymbol ξ)⁻¹ : ℂ)) 2 volume :=
  (memLp_two_inv_one_add_sq hd).mono'
    ((Continuous.inv₀ (f := fun ξ : V => (γ : ℂ) + (kineticSymbol ξ : ℂ))
      (by unfold kineticSymbol; fun_prop) fun ξ => by
        exact_mod_cast (show γ + kineticSymbol ξ ≠ 0 by
          linarith [kineticSymbol_nonneg ξ])).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => norm_inv_gamma_add_le hγ ξ)

/-- **`L¹` bound from the kinetic energy.** In dimension at most three, if `φ ∈ L²` and
`‖ξ‖² φ ∈ L²`, then `φ ∈ L¹`, with `‖φ‖₁ ≤ ‖(γ + K)⁻¹‖₂ (γ ‖φ‖₂ + ‖K φ‖₂)`. -/
theorem integrable_of_memLp_kinetic (hd : Module.finrank ℝ V ≤ 3) {γ : ℝ} (hγ : 1 ≤ γ)
    (φ : Lp ℂ 2 (volume : Measure V))
    (hK : MemLp (fun ξ => (kineticSymbol ξ : ℂ) * φ ξ) 2 volume) :
    Integrable (φ : V → ℂ) ∧ ∫ ξ, ‖φ ξ‖ ≤
      ‖(memLp_inv_gamma_add hd hγ).toLp _‖ * (γ * ‖φ‖ + ‖hK.toLp _‖) := by
  have hw := memLp_inv_gamma_add hd hγ
  have hne : ∀ ξ : V, (γ : ℂ) + (kineticSymbol ξ : ℂ) ≠ 0 := fun ξ => by
    exact_mod_cast (show γ + kineticSymbol ξ ≠ 0 by linarith [kineticSymbol_nonneg ξ])
  set u : V → ℂ := fun ξ => ((γ : ℂ) + kineticSymbol ξ) * φ ξ
  have hu : MemLp u 2 volume := by
    refine (((Lp.memLp φ).const_mul (γ : ℂ)).add hK).ae_eq
      (Eventually.of_forall fun ξ => ?_)
    simp [u, add_mul]
  have hφ : (φ : V → ℂ) = fun ξ => ((γ : ℂ) + kineticSymbol ξ)⁻¹ * u ξ := by
    ext ξ; simp only [u]; rw [← mul_assoc, inv_mul_cancel₀ (hne ξ), one_mul]
  have hint : Integrable (φ : V → ℂ) := by
    rw [hφ]; exact hw.integrable_mul hu
  refine ⟨hint, ?_⟩
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun ξ : V => ((γ : ℂ) + kineticSymbol ξ)⁻¹) (g := u)
    (by simpa using hw) (by simpa using hu)
  have hn : ∀ {f : V → ℂ} (hf : MemLp f 2 volume),
      (∫ a, ‖f a‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖hf.toLp f‖ := fun {f} hf => by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [hn hw, hn hu] at hH
  have hu' : ‖hu.toLp u‖ ≤ γ * ‖φ‖ + ‖hK.toLp _‖ := by
    have e : hu.toLp u = (γ : ℂ) • φ + hK.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [hu.coeFn_toLp, Lp.coeFn_add ((γ : ℂ) • φ) (hK.toLp _),
        Lp.coeFn_smul (γ : ℂ) φ, hK.coeFn_toLp] with ξ h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul]
      simp only [u]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc ∫ ξ, ‖φ ξ‖ = ∫ ξ, ‖((γ : ℂ) + kineticSymbol ξ)⁻¹‖ * ‖u ξ‖ := by
        congr 1; ext ξ; rw [← norm_mul]; exact congrArg (‖·‖) (congrFun hφ ξ)
    _ ≤ _ := hH
    _ ≤ _ := mul_le_mul_of_nonneg_left hu' (norm_nonneg _)

/-- **Sobolev-type sup bound.** In dimension at most three, an `L²` function `ψ` with
`‖ξ‖² ψ̂ ∈ L²` is essentially bounded: `|ψ| ≤ ‖(γ + K)⁻¹‖₂ (γ ‖ψ‖ + ‖K ψ̂‖)` a.e.
(Reed–Simon II, proof of Thm. X.15). -/
theorem ae_norm_le_of_memLp_kinetic (hd : Module.finrank ℝ V ≤ 3) {γ : ℝ} (hγ : 1 ≤ γ)
    (ψ : Lp ℂ 2 (volume : Measure V))
    (hK : MemLp (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ) 2 volume) :
    ∀ᵐ x ∂volume, ‖ψ x‖ ≤
      ‖(memLp_inv_gamma_add hd hγ).toLp _‖ * (γ * ‖ψ‖ + ‖hK.toLp _‖) := by
  obtain ⟨hint, hle⟩ := integrable_of_memLp_kinetic hd hγ (fourierL2 ψ) hK
  have hnorm : ‖fourierL2 ψ‖ = ‖ψ‖ := Lp.norm_fourier_eq ψ
  have hinv : ψ = 𝓕⁻ (fourierL2 ψ) := (fourierL2.symm_apply_apply ψ).symm
  have hae := Lp.fourierInv_ae_eq_integral (fourierL2 ψ) hint
  rw [← hinv] at hae
  filter_upwards [hae] with x hx
  rw [hx, ← hnorm]
  refine le_trans ?_ hle
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- The weights `(γ + K)⁻¹` have `L²` norm tending to zero as `γ → ∞`. -/
theorem tendsto_norm_inv_gamma_add (hd : Module.finrank ℝ V ≤ 3) :
    Tendsto (fun n : ℕ => ‖(memLp_inv_gamma_add hd
      (show (1 : ℝ) ≤ n + 1 by linarith [n.cast_nonneg (α := ℝ)])).toLp _‖) atTop (𝓝 0) := by
  have h := Lp.tendsto_of_dominated (l := atTop) (μ := (volume : Measure V))
    (F := fun n : ℕ => (memLp_inv_gamma_add hd
      (show (1 : ℝ) ≤ n + 1 by linarith [n.cast_nonneg (α := ℝ)])).toLp _)
    (f := fun (n : ℕ) (ξ : V) => (((n + 1 : ℝ) : ℂ) + kineticSymbol ξ)⁻¹)
    (fun n => MemLp.coeFn_toLp _) (G := 0) (memLp_two_inv_one_add_sq hd)
    (Eventually.of_forall fun n => ?_) ?_
  · have := (continuous_norm.tendsto (0 : Lp ℂ 2 (volume : Measure V))).comp h
    rw [norm_zero] at this
    exact this
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure V)] with ξ hξ
    rw [hξ, Pi.zero_apply, sub_zero]
    exact norm_inv_gamma_add_le (by linarith [n.cast_nonneg (α := ℝ)]) ξ
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure V)] with ξ hξ
    rw [hξ, Pi.zero_apply]
    have hr : Tendsto (fun n : ℕ => ((n + 1 : ℝ) + kineticSymbol ξ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have := (tendsto_inv_atTop_zero.comp hr)
    have := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa [Function.comp_def] using this

open SchwartzMap Laplacian in
/-- **Kato's theorem** (Reed–Simon II, Thm. X.15): in dimension at most three, for a real
potential `W = W₁ + W₂` with `W₁ ∈ L²` and `W₂` bounded, `H₀ + W` is self-adjoint on the
domain of the free Hamiltonian `H₀ = -½ Δ`. -/
theorem exists_isSelfAdjoint_freeHamiltonian_add (hd : Module.finrank ℝ V ≤ 3)
    {W₁ W₂ : V → ℝ} (h1 : MemLp W₁ 2 volume) (h2m : AEStronglyMeasurable W₂ volume) {C : ℝ}
    (h2 : ∀ᵐ x ∂volume, |W₂ x| ≤ C) :
    ∃ H₀ H : Lp ℂ 2 (volume : Measure V) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure V),
      IsSelfAdjoint H₀ ∧
      (∀ ψ, ψ ∈ H₀.domain ↔
        MemLp (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ) 2 volume) ∧
      (∀ φ : 𝓢(V, ℂ), ∃ h : φ.toLp 2 (volume : Measure V) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure V), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure V)) ∧
      IsSelfAdjoint H ∧ (∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain) ∧
      ∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x + ((W₁ x + W₂ x : ℝ) : ℂ) * ψ x := by
  obtain ⟨H₀, hH₀, -, hdom0, hact0⟩ := exists_freeHamiltonian (V := V)
  have hWm : AEStronglyMeasurable (fun x => W₁ x + W₂ x) volume :=
    h1.aestronglyMeasurable.add h2m
  obtain ⟨B, hB, hdomB, hactB⟩ := exists_isSelfAdjoint_mul (μ := (volume : Measure V)) hWm
  have hC : 0 ≤ C := by
    obtain ⟨x, hx⟩ := h2.exists
    exact (abs_nonneg _).trans hx
  set c₁ := ‖h1.toLp W₁‖
  -- choose `γ` with `‖(γ + K)⁻¹‖ ‖W₁‖ ≤ 1/2`
  obtain ⟨n, hn⟩ := (((tendsto_norm_inv_gamma_add hd).mul_const c₁).eventually
    (gt_mem_nhds (show (0 : ℝ) * c₁ < 1 / 2 by norm_num))).exists
  set γ : ℝ := n + 1
  have hγ : (1 : ℝ) ≤ γ := by simp only [γ]; linarith [n.cast_nonneg (α := ℝ)]
  set c := ‖(memLp_inv_gamma_add hd hγ).toLp _‖
  have hc : c * c₁ < 1 / 2 := hn
  have hc0 : 0 ≤ c := norm_nonneg _
  -- the pointwise bound on the domain of `H₀`
  have key : ∀ ψ (h0 : ψ ∈ H₀.domain), ∀ᵐ x ∂volume,
      ‖((W₁ x + W₂ x : ℝ) : ℂ) * ψ x‖ ≤
        c * (γ * ‖ψ‖ + ‖H₀ ⟨ψ, h0⟩‖) * ‖W₁ x‖ + C * ‖ψ x‖ := by
    intro ψ h0
    have hK := (hdom0 ψ).mp h0
    have hKn : ‖hK.toLp _‖ = ‖H₀ ⟨ψ, h0⟩‖ := by
      have e : hK.toLp _ = fourierL2 (H₀ ⟨ψ, h0⟩) := by
        refine Lp.ext ?_
        filter_upwards [hK.coeFn_toLp, hact0 ψ h0] with ξ h1 h2
        rw [h1, h2]
      rw [e]; exact Lp.norm_fourier_eq _
    filter_upwards [ae_norm_le_of_memLp_kinetic hd hγ ψ hK, h2] with x hx hW2
    rw [hKn] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hM : 0 ≤ c * (γ * ‖ψ‖ + ‖H₀ ⟨ψ, h0⟩‖) := by positivity
    calc |W₁ x + W₂ x| * ‖ψ x‖ ≤ (|W₁ x| + |W₂ x|) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)
      _ ≤ |W₁ x| * (c * (γ * ‖ψ‖ + ‖H₀ ⟨ψ, h0⟩‖)) + C * ‖ψ x‖ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hW2 (norm_nonneg _))
      _ = _ := by rw [Real.norm_eq_abs]; ring
  have hmeas : ∀ ψ : Lp ℂ 2 (volume : Measure V),
      AEStronglyMeasurable (fun x => ((W₁ x + W₂ x : ℝ) : ℂ) * ψ x) volume := fun ψ =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hWm).mul (Lp.aestronglyMeasurable ψ)
  have hg : ∀ (M : ℝ) (ψ : Lp ℂ 2 (volume : Measure V)),
      MemLp (fun x => M * ‖W₁ x‖ + C * ‖ψ x‖) 2 volume := fun M ψ =>
    (h1.norm.const_mul M).add ((Lp.memLp ψ).norm.const_mul C)
  have hdom : H₀.domain ≤ B.domain := fun ψ h0 =>
    (hdomB ψ).mpr ((hg _ ψ).mono' (hmeas ψ) (key ψ h0))
  have hgn : ∀ (M : ℝ) (hM : 0 ≤ M) (ψ : Lp ℂ 2 (volume : Measure V)),
      ‖(hg M ψ).toLp _‖ ≤ M * c₁ + C * ‖ψ‖ := by
    intro M hM ψ
    have e : (hg M ψ).toLp _ = M • h1.norm.toLp _ + C • (Lp.memLp ψ).norm.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [(hg M ψ).coeFn_toLp, Lp.coeFn_add (M • h1.norm.toLp _)
        (C • (Lp.memLp ψ).norm.toLp _), Lp.coeFn_smul M (h1.norm.toLp _),
        Lp.coeFn_smul C ((Lp.memLp ψ).norm.toLp _), h1.norm.coeFn_toLp,
        (Lp.memLp ψ).norm.coeFn_toLp] with x e1 e2 e3 e4 e5 e6
      rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply, e5, e6, smul_eq_mul,
        smul_eq_mul]
    have n1 : ‖h1.norm.toLp _‖ = c₁ := by
      simp only [c₁, Lp.norm_toLp, eLpNorm_norm W₁ h1.aestronglyMeasurable]
    have n2 : ‖(Lp.memLp ψ).norm.toLp _‖ = ‖ψ‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable ψ), Lp.norm_def]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, n1, n2, Real.norm_of_nonneg hM, Real.norm_of_nonneg hC]
  refine ⟨H₀, H₀ + B, hH₀, hdom0, freeHamiltonian_schwartz H₀ hdom0 hact0, ?_, ?_, ?_⟩
  · refine LinearPMap.isSelfAdjoint_add hH₀ (fun x y => hB.inner_map_eq x y) hdom
      (a := c * c₁) (b := c * c₁ * γ + C) (by positivity) (by linarith) (by positivity)
      fun ψ => ?_
    have hM : 0 ≤ c * (γ * ‖(ψ : Lp ℂ 2 (volume : Measure V))‖ + ‖H₀ ψ‖) := by positivity
    set M := c * (γ * ‖(ψ : Lp ℂ 2 (volume : Measure V))‖ + ‖H₀ ψ‖)
    have h3 : ‖B ⟨ψ, hdom ψ.2⟩‖ ≤ ‖(hg M (ψ : Lp ℂ 2 (volume : Measure V))).toLp _‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hactB ψ (hdom ψ.2), (hg M ψ).coeFn_toLp, key ψ ψ.2] with x e1 e2 e3
      rw [e1, e2, Real.norm_of_nonneg (by positivity)]
      exact e3
    refine h3.trans ((hgn _ hM _).trans (le_of_eq ?_))
    ring
  · intro ψ
    rw [LinearPMap.add_domain]
    exact ⟨fun h => h.1, fun h => ⟨h, hdom h⟩⟩
  · intro ψ h h0
    rw [LinearPMap.add_apply]
    filter_upwards [Lp.coeFn_add (H₀ ⟨ψ, h.1⟩) (B ⟨ψ, h.2⟩), hactB ψ h.2] with x e1 e2
    rw [e1, Pi.add_apply, e2]

end MeasureTheory
