/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.MultiplicationOperator
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The free Hamiltonian `-½ Δ`

Candidate for upstreaming to Mathlib.

On `L²(V)`, `V` a finite-dimensional real inner product space (for instance `ℝ³`), the free
Hamiltonian `-½ Δ` is the Fourier conjugate of multiplication by `2π² ‖ξ‖²`
(`MeasureTheory.kineticSymbol`, for the Fourier convention `e^{-2πi⟪x, ξ⟫}`). We build it from its
unitary group: the phase group of the symbol (`MeasureTheory.phaseGroup`) conjugated by the
Fourier–Plancherel unitary (`StronglyContSemigroup.conj`, `MeasureTheory.freeGroup`). Then:

* `MeasureTheory.exists_freeHamiltonian`: it is self-adjoint, its domain is exactly
  `{ψ | ‖ξ‖² ψ̂ ∈ L²}` (the Sobolev space `H²`), and `(H ψ)^ = 2π² ‖ξ‖² ψ̂`;
* `MeasureTheory.freeHamiltonian_schwartz`: on Schwartz functions it is `-½ Δ`, using Mathlib's
  `SchwartzMap.laplacian_eq_fourierMultiplierCLM`.
-/

@[expose] public section

/-- `L²(V)` for Lebesgue measure. -/
local notation "L2[" V "]" => MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure V)

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace StronglyContSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Conjugating a C₀ semigroup by an isomorphism: `W⁻¹ T(t) W`. -/
noncomputable def conj (T : StronglyContSemigroup ℂ E) (W : E ≃L[ℂ] E) :
    StronglyContSemigroup ℂ E where
  toFun t := (W.symm : E →L[ℂ] E) ∘L T t ∘L (W : E →L[ℂ] E)
  map_zero' := by ext x; simp [T.map_zero]
  map_add' s t := by ext x; simp [T.map_add]
  tendsto_zero' x := by
    have := (W.symm.continuous.tendsto _).comp (T.tendsto_zero (W x))
    simpa [Function.comp_def] using this

theorem conj_apply (T : StronglyContSemigroup ℂ E) (W : E ≃L[ℂ] E) (t : ℝ≥0) (x : E) :
    T.conj W t x = W.symm (T t (W x)) := rfl

theorem quot_conj (T : StronglyContSemigroup ℂ E) (W : E ≃L[ℂ] E) (h : ℝ≥0) (x : E) :
    (T.conj W).quot h x = W.symm (T.quot h (W x)) := by
  simp [quot, conj_apply, map_sub, map_smul]

/-- The generator of the conjugated semigroup is the conjugated generator. -/
theorem mem_generator_conj_iff (T : StronglyContSemigroup ℂ E) (W : E ≃L[ℂ] E) (x : E) :
    x ∈ (T.conj W).generator.domain ↔ W x ∈ T.generator.domain := by
  constructor
  · intro hx
    have h := (T.conj W).tendsto_generator ⟨x, hx⟩
    simp_rw [quot_conj] at h
    have := (W.continuous.tendsto _).comp h
    simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] at this
    exact (T.mem_domain_of_tendsto this).1
  · intro hx
    have h := (W.symm.continuous.tendsto _).comp (T.tendsto_generator ⟨W x, hx⟩)
    exact ((T.conj W).mem_domain_of_tendsto (y := W.symm (T.generator ⟨W x, hx⟩))
      (by simpa [Function.comp_def, quot_conj] using h)).1

theorem generator_conj_apply (T : StronglyContSemigroup ℂ E) (W : E ≃L[ℂ] E) (x : E)
    (hx : x ∈ (T.conj W).generator.domain) :
    (T.conj W).generator ⟨x, hx⟩ =
      W.symm (T.generator ⟨W x, (mem_generator_conj_iff T W x).mp hx⟩) := by
  have h := (W.symm.continuous.tendsto _).comp
    (T.tendsto_generator ⟨W x, (mem_generator_conj_iff T W x).mp hx⟩)
  exact ((T.conj W).mem_domain_of_tendsto
    (by simpa [Function.comp_def, quot_conj] using h)).2

end StronglyContSemigroup

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The kinetic symbol `2π² ‖ξ‖²` (the symbol of `-½ Δ` for the Fourier convention
`e^{-2πi⟪x, ξ⟫}`). -/
noncomputable def kineticSymbol (ξ : V) : ℝ := 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2

theorem aestronglyMeasurable_kineticSymbol :
    AEStronglyMeasurable (kineticSymbol (V := V)) volume :=
  (by unfold kineticSymbol; fun_prop : Continuous (kineticSymbol (V := V))).aestronglyMeasurable

/-- The Fourier transform on `L²(V)`, as a continuous linear equivalence. -/
noncomputable def fourierL2 : L2[V] ≃L[ℂ] L2[V] :=
  (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv

/-- The free evolution `e^{-i t (-½Δ)}`: the phase group of the kinetic symbol, conjugated by
the Fourier transform. -/
noncomputable def freeGroup : StronglyContSemigroup ℂ (L2[V]) :=
  (phaseGroup (aestronglyMeasurable_kineticSymbol (V := V))).conj fourierL2

theorem fourierL2_mem_unitary :
    ((fourierL2 (V := V)).toContinuousLinearMap : L2[V] →L[ℂ] L2[V]) ∈
      unitary (L2[V] →L[ℂ] L2[V]) :=
  (Unitary.linearIsometryEquiv.symm (Lp.fourierTransformₗᵢ V ℂ)).2

theorem fourierL2_symm_mem_unitary :
    ((fourierL2 (V := V)).symm.toContinuousLinearMap : L2[V] →L[ℂ] L2[V]) ∈
      unitary (L2[V] →L[ℂ] L2[V]) :=
  (Unitary.linearIsometryEquiv.symm (Lp.fourierTransformₗᵢ V ℂ).symm).2

theorem freeGroup_mem_unitary (t : ℝ≥0) :
    freeGroup (V := V) t ∈ unitary (L2[V] →L[ℂ] L2[V]) :=
  by
  have e : freeGroup (V := V) t = (fourierL2 (V := V)).symm.toContinuousLinearMap *
      (phaseMul aestronglyMeasurable_kineticSymbol t *
        (fourierL2 (V := V)).toContinuousLinearMap) :=
    rfl
  rw [e]
  exact Submonoid.mul_mem _ fourierL2_symm_mem_unitary
    (Submonoid.mul_mem _ (phaseMul_mem_unitary _ _) fourierL2_mem_unitary)

/-- **The free Hamiltonian `-½ Δ` on `L²(V)`**: a self-adjoint operator whose domain is
`{ψ | ‖ξ‖² ψ̂ ∈ L²}` and which acts as multiplication by `2π² ‖ξ‖²` in Fourier space. -/
theorem exists_freeHamiltonian :
    ∃ H : L2[V] →ₗ.[ℂ] L2[V], IsSelfAdjoint H ∧
      (freeGroup (V := V)).generator = (-Complex.I) • H ∧
      (∀ ψ, ψ ∈ H.domain ↔
        MemLp (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ) 2 volume) ∧
      ∀ ψ (hψ : ψ ∈ H.domain),
        fourierL2 (H ⟨ψ, hψ⟩) =ᵐ[volume] fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ := by
  obtain ⟨H, hH, hgen⟩ :=
    (freeGroup (V := V)).exists_isSelfAdjoint_of_unitary freeGroup_mem_unitary
  have hdom : ∀ ψ, ψ ∈ H.domain ↔ ψ ∈ (freeGroup (V := V)).generator.domain := by
    intro ψ; rw [hgen]; rfl
  refine ⟨H, hH, hgen, fun ψ => ?_, fun ψ hψ => ?_⟩
  · rw [hdom, freeGroup, StronglyContSemigroup.mem_generator_conj_iff,
      mem_generator_phaseGroup_iff]
  · have hψ' : ψ ∈ (freeGroup (V := V)).generator.domain := (hdom ψ).mp hψ
    have e : H ⟨ψ, hψ⟩ = Complex.I • (freeGroup (V := V)).generator ⟨ψ, hψ'⟩ := by
      have k := (LinearPMap.ext_iff.mp hgen).2 (x := ψ) (hf := hψ') (hg := hψ)
      rw [LinearPMap.smul_apply] at k
      rw [k, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hW := (StronglyContSemigroup.mem_generator_conj_iff _ _ ψ).mp hψ'
    have e2 : fourierL2 (H ⟨ψ, hψ⟩) =
        Complex.I • (phaseGroup aestronglyMeasurable_kineticSymbol).generator
          ⟨fourierL2 ψ, hW⟩ := by
      rw [e, map_smul]
      congr 1
      have := StronglyContSemigroup.generator_conj_apply
        (phaseGroup aestronglyMeasurable_kineticSymbol) fourierL2 ψ hψ'
      exact (congrArg fourierL2 this).trans (ContinuousLinearEquiv.apply_symm_apply _ _)
    rw [e2]
    filter_upwards [Lp.coeFn_smul Complex.I
      ((phaseGroup aestronglyMeasurable_kineticSymbol).generator
      ⟨fourierL2 ψ, hW⟩), generator_phaseGroup_ae aestronglyMeasurable_kineticSymbol hW]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
      one_mul]

open SchwartzMap FourierTransform Laplacian in
/-- The free Hamiltonian is `-½ Δ` on Schwartz functions. -/
theorem freeHamiltonian_schwartz (H : L2[V] →ₗ.[ℂ] L2[V])
    (hdom : ∀ ψ, ψ ∈ H.domain ↔
        MemLp (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ) 2 volume)
    (hact : ∀ ψ (hψ : ψ ∈ H.domain),
        fourierL2 (H ⟨ψ, hψ⟩) =ᵐ[volume] fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ)
    (φ : 𝓢(V, ℂ)) :
    ∃ h : φ.toLp 2 (volume : Measure V) ∈ H.domain,
      H ⟨φ.toLp 2 (volume : Measure V), h⟩ =
        (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure V) := by
  have hg : (fun ξ : V => ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  set S : 𝓢(V, ℂ) := ((2 * Real.pi ^ 2 : ℝ) : ℂ) • smulLeftCLM ℂ (fun ξ : V => ‖ξ‖ ^ 2) (𝓕 φ)
  have hF : fourierL2 (φ.toLp 2 (volume : Measure V)) = (𝓕 φ).toLp 2 (volume : Measure V) :=
    SchwartzMap.toLp_fourier_eq φ
  have hS : ∀ ξ, S ξ = (kineticSymbol ξ : ℂ) * (𝓕 φ) ξ := fun ξ => by
    simp only [S, smul_apply, smulLeftCLM_apply_apply hg, kineticSymbol]
    push_cast; simp only [smul_eq_mul, Complex.real_smul]; push_cast; ring
  have hae : (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 (φ.toLp 2 (volume : Measure V)) ξ)
      =ᵐ[volume] S := by
    rw [hF]
    filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, hS]
  have hmem : φ.toLp 2 (volume : Measure V) ∈ H.domain :=
    (hdom _).mpr ((S.memLp 2 volume).ae_eq hae.symm)
  refine ⟨hmem, ?_⟩
  have h1 : fourierL2 (H ⟨φ.toLp 2 (volume : Measure V), hmem⟩) =
      S.toLp 2 (volume : Measure V) := by
    refine Lp.ext ?_
    filter_upwards [hact _ hmem, hae, S.coeFn_toLp 2 volume] with ξ h1 h2 h3
    rw [h1, h2, h3]
  have h2 : H ⟨φ.toLp 2 (volume : Measure V), hmem⟩ = (𝓕⁻ S).toLp 2 (volume : Measure V) := by
    rw [← SchwartzMap.toLp_fourierInv_eq, ← h1]
    exact (fourierL2.symm_apply_apply _).symm
  rw [h2, laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply]
  congr 1
  simp only [S]
  rw [FourierTransform.fourierInv_smul, ← Complex.coe_smul (-(2 * Real.pi) ^ 2), smul_smul]
  congr 1
  push_cast; ring

end MeasureTheory

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

open SchwartzMap Laplacian in
/-- **The free Hamiltonian**: a self-adjoint operator on `L²(V)` with domain
`{ψ | ‖ξ‖² ψ̂ ∈ L²}`, generating the free evolution, and equal to `-½ Δ` on Schwartz
functions. -/
theorem exists_freeHamiltonian_laplacian :
    ∃ H : L2[V] →ₗ.[ℂ] L2[V], IsSelfAdjoint H ∧
      (∀ ψ, ψ ∈ H.domain ↔
        MemLp (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 ψ ξ) 2 volume) ∧
      ∀ φ : 𝓢(V, ℂ), ∃ h : φ.toLp 2 (volume : Measure V) ∈ H.domain,
        H ⟨φ.toLp 2 (volume : Measure V), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure V) := by
  obtain ⟨H, hH, -, hdom, hact⟩ := exists_freeHamiltonian (V := V)
  exact ⟨H, hH, hdom, freeHamiltonian_schwartz H hdom hact⟩

end MeasureTheory
