/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.SpectralTheorem

/-!
# The spectral theorem: Borel functional calculus and spectral projections

Candidate for upstreaming to Mathlib. Continues `SpectralTheorem`, where the spectral measures
`μₓ` of a self-adjoint `H` were built with `⟪x, g(H) x⟫ = ∫ g dμₓ` for `g ∈ C_c(ℝ, ℝ)`
(von Neumann 1930; see Reed–Simon 1980, §VII–VIII).

* **Uniqueness**: a real combination of finite measures on `ℝ` (with bounded measurable
  densities) that integrates every `C_c` function to zero integrates every bounded measurable
  function to zero (`MeasureTheory.sum_integral_mul_eq_zero_of_cc`), by Riesz–Markov–Kakutani
  uniqueness (`Measure.ext_of_integral_eq_on_compactlySupported`).
* **Borel calculus**: for bounded measurable real `φ`, the polarized form
  `(x, y) ↦ ∫ φ dμ_{x,y}` (`IsSelfAdjoint.bf`) is sesquilinear and bounded, since every identity
  needed holds for `C_c` functions; the Riesz representation gives `φ(H)`
  (`IsSelfAdjoint.borel`) with `⟪x, φ(H) x⟫ = ∫ φ dμₓ` (`IsSelfAdjoint.inner_borel_self`). It
  extends the continuous calculus, is positive, self-adjoint and multiplicative
  (`IsSelfAdjoint.borel_mul`).
* **Total mass**: `μₓ(ℝ) = ‖x‖²` (`IsSelfAdjoint.spectralMeasure_univ`), by cutoffs `gₙ ↑ 1` and
  `gₙ(H) → 1` strongly.
* **Spectral projections**: `E(A) = 1_A(H)` (`IsSelfAdjoint.spectralProj`) are orthogonal
  projections with `E(A ∩ B) = E(A) E(B)`, `E(∅) = 0`, `E(ℝ) = 1` and `⟪x, E(A) x⟫ = μₓ(A)`:
  the projection-valued measure of `H`.

* **`H = ∫ λ dE(λ)`**: `⟪x, f(H) x⟫ = ∫ f dμₓ` also for complex `f` in `C₀` and `C_b`
  (`IsSelfAdjoint.inner_fb_eq_integral`); `μ_{r(H) y} = |r|² μ_y`; hence `x ∈ dom H` iff
  `∫ λ² dμₓ < ∞` (`IsSelfAdjoint.norm_map_sq_eq_integral`,
  `IsSelfAdjoint.mem_domain_of_integrable`), with `‖H x‖² = ∫ λ² dμₓ` and
  `⟪x, H x⟫ = ∫ λ dμₓ` (`IsSelfAdjoint.inner_map_eq_integral`).

The Borel calculus here is for real-valued `φ`.
-/

@[expose] public section

open scoped InnerProductSpace ZeroAtInfty ComplexOrder CompactlySupported ENNReal
open Filter Topology MeasureTheory

namespace MeasureTheory

variable {ι : Type*}

theorem integrable_finset_sum_measure' {μ : ι → Measure ℝ} {f : ℝ → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem integral_finset_sum_measure' {μ : ι → Measure ℝ} {f : ℝ → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : Integrable f (∑ i ∈ s, μ i) :=
      integrable_finset_sum_measure' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, integral_add_measure
      (hf j (Finset.mem_insert_self j s)) hs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem integrable_of_bounded {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- A real combination of finite measures on `ℝ` that integrates every `C_c` function to zero
integrates every bounded measurable function to zero. -/
theorem sum_integral_eq_zero_of_cc {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (s : Finset ι) (a : ι → ℝ)
    (h : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, a i * ∫ x, g x ∂(μ i) = 0)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∑ i ∈ s, a i * ∫ x, f x ∂(μ i) = 0 := by
  set P := ∑ i ∈ s, ENNReal.ofReal (a i) • μ i
  set N := ∑ i ∈ s, ENNReal.ofReal (-a i) • μ i
  have hint : ∀ {φ : ℝ → ℝ}, (∀ i, Integrable φ (μ i)) →
      ∫ x, φ x ∂P - ∫ x, φ x ∂N = ∑ i ∈ s, a i * ∫ x, φ x ∂(μ i) := by
    intro φ hφ
    rw [integral_finset_sum_measure' s fun i _ => (hφ i).smul_measure ENNReal.ofReal_ne_top,
      integral_finset_sum_measure' s fun i _ => (hφ i).smul_measure ENNReal.ofReal_ne_top,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal', smul_eq_mul, smul_eq_mul, ← sub_mul]
    congr 1
    rcases le_total 0 (a i) with h0 | h0
    · simp [h0]
    · simp [h0]
  have hfin : ∀ b : ι → ℝ, IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (b i) • μ i) := by
    intro b
    have : ∀ i, IsFiniteMeasure (ENNReal.ofReal (b i) • μ i) := fun i => ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    infer_instance
  have := hfin a
  have := hfin (fun i => -a i)
  have hPN : P = N := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    have hg : ∀ i, Integrable (fun x => g x) (μ i) := fun i =>
      g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
    have := hint hg
    rw [h g] at this
    exact sub_eq_zero.mp this
  rw [← hint fun i => integrable_of_bounded hf hC, hPN, sub_self]

theorem toNNReal_sub_toNNReal_neg (x : ℝ) : ((x.toNNReal : ℝ) - ((-x).toNNReal : ℝ)) = x := by
  rcases le_total 0 x with h | h
  · simp [Real.toNNReal_of_nonneg h, Real.toNNReal_of_nonpos (neg_nonpos.mpr h)]
  · simp [Real.toNNReal_of_nonpos h, Real.toNNReal_of_nonneg (neg_nonneg.mpr h)]

/-- Version of `sum_integral_eq_zero_of_cc` with bounded measurable densities. -/
theorem sum_integral_mul_eq_zero_of_cc {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (s : Finset ι) (k : ι → ℝ → ℝ) (hk : ∀ i, Measurable (k i)) {K : ℝ}
    (hK : ∀ i t, |k i t| ≤ K) (a : ι → ℝ)
    (h : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, a i * ∫ t, g t * k i t ∂(μ i) = 0)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∑ i ∈ s, a i * ∫ t, f t * k i t ∂(μ i) = 0 := by
  let d : ι × Bool → ℝ → ℝ := fun p t => if p.2 then k p.1 t else -k p.1 t
  have hd : ∀ p, Measurable fun t => (d p t).toNNReal := fun p => by
    rcases p with ⟨i, _ | _⟩
    · exact (hk i).neg.real_toNNReal
    · exact (hk i).real_toNNReal
  let ν : ι × Bool → Measure ℝ := fun p => (μ p.1).withDensity fun t => ((d p t).toNNReal : ℝ≥0∞)
  have hνfin : ∀ p, IsFiniteMeasure (ν p) := fun p => by
    refine ⟨?_⟩
    calc ν p Set.univ ≤ ∫⁻ _, ENNReal.ofReal K ∂(μ p.1) := by
          simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal']
          refine ENNReal.ofReal_le_ofReal (max_le ?_ ((abs_nonneg _).trans (hK p.1 t)))
          rcases p with ⟨i, _ | _⟩
          · exact (neg_le_abs _).trans (hK i t)
          · exact (le_abs_self _).trans (hK i t)
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint : ∀ {φ : ℝ → ℝ}, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → ∀ i,
      ∫ t, φ t * k i t ∂(μ i) = ∫ t, φ t ∂(ν (i, true)) - ∫ t, φ t ∂(ν (i, false)) := by
    intro φ hφ ⟨Cφ, hCφ⟩ i
    simp only [ν]
    rw [integral_withDensity_eq_integral_smul (hd _), integral_withDensity_eq_integral_smul (hd _),
      ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [d, NNReal.smul_def, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
      rw [← sub_mul, toNNReal_sub_toNNReal_neg, mul_comm]
    all_goals
      refine Integrable.of_bound ((by fun_prop : Measurable _).aestronglyMeasurable) (K * Cφ)
        (Eventually.of_forall fun t => ?_)
      rw [NNReal.smul_def, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
      refine mul_le_mul (max_le ?_ ((abs_nonneg _).trans (hK i t))) (hCφ t) (abs_nonneg _)
        ((abs_nonneg _).trans (hK i t))
      first
        | exact (le_abs_self _).trans (hK i t)
        | exact (neg_le_abs _).trans (hK i t)
  have key : ∀ {φ : ℝ → ℝ}, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∑ i ∈ s, a i * ∫ t, φ t * k i t ∂(μ i) =
        ∑ p ∈ s ×ˢ (Finset.univ : Finset Bool),
          (if p.2 then a p.1 else -a p.1) * ∫ t, φ t ∂(ν p) := by
    intro φ hφ hb
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint hφ hb i, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [key hf ⟨C, hC⟩]
  exact sum_integral_eq_zero_of_cc _ _ (fun g => by
    obtain ⟨Cg, hCg⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
    exact (key (φ := fun t => g t) g.continuous.measurable
      ⟨Cg, fun t => by rw [← Real.norm_eq_abs]; exact hCg t⟩).symm.trans (h g)) hf hC

end MeasureTheory

theorem CompactlySupportedContinuousMap.ofRealC₀_mul (f g : C_c(ℝ, ℝ)) :
    ofRealC₀ (f * g) = ofRealC₀ f * ofRealC₀ g := by
  ext x; simp

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E}

open Complex CompactlySupportedContinuousMap

/-- The quadratic form `v ↦ ∫ φ dμ_v`. -/
noncomputable def qf (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) (v : E) : ℝ :=
  ∫ t, φ t ∂(hH.spectralMeasure v)

/-- The sesquilinear form `(x, y) ↦ ∫ φ dμ_{x,y}`, by polarization. -/
noncomputable def bf (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) (x y : E) : ℂ :=
  4⁻¹ * ((hH.qf φ (x + y) : ℂ) - hH.qf φ (x - y) - I * hH.qf φ (x + I • y) +
    I * hH.qf φ (x - I • y))

theorem qf_cc (hH : IsSelfAdjoint H) (g : C_c(ℝ, ℝ)) (v : E) :
    (hH.qf g v : ℂ) = ⟪v, hH.fc (ofRealC₀ g) v⟫_ℂ :=
  (hH.inner_fc_eq_integral v g).symm

omit [CompleteSpace E] in
/-- Polarization: `⟪x, T y⟫ = ¼ Σ c̄ ⟪x + c y, T (x + c y)⟫`. -/
theorem inner_polarization (T : E →L[ℂ] E) (x y : E) :
    ⟪x, T y⟫_ℂ = 4⁻¹ * (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ -
      I * ⟪x + I • y, T (x + I • y)⟫_ℂ + I * ⟪x - I • y, T (x - I • y)⟫_ℂ) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, conj_I]
  ring_nf
  rw [I_sq]
  ring

theorem bf_cc (hH : IsSelfAdjoint H) (g : C_c(ℝ, ℝ)) (x y : E) :
    hH.bf g x y = ⟪x, hH.fc (ofRealC₀ g) y⟫_ℂ := by
  rw [bf, inner_polarization, qf_cc, qf_cc, qf_cc, qf_cc]

/-- Combinations of `qf` vanishing on `C_c` vanish on bounded measurable functions. -/
theorem sum_qf_eq_zero (hH : IsSelfAdjoint H) {ι : Type*} (s : Finset ι) (v : ι → E)
    (c : ι → ℂ) (h : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, c i * (hH.qf g (v i) : ℂ) = 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ t, |φ t| ≤ C) :
    ∑ i ∈ s, c i * (hH.qf φ (v i) : ℂ) = 0 := by
  have hre : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, (c i).re * ∫ t, g t ∂(hH.spectralMeasure (v i)) = 0 :=
    fun g => by
      have := congrArg Complex.re (h g)
      simpa [Complex.re_sum, qf] using this
  have him : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, (c i).im * ∫ t, g t ∂(hH.spectralMeasure (v i)) = 0 :=
    fun g => by
      have := congrArg Complex.im (h g)
      simpa [Complex.im_sum, qf] using this
  have h1 := sum_integral_eq_zero_of_cc s _ hre hφ hC
  have h2 := sum_integral_eq_zero_of_cc s _ him hφ hC
  apply Complex.ext
  · simpa [Complex.re_sum, qf] using h1
  · simpa [Complex.im_sum, qf] using h2

theorem bf_eq_sum (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) (x y : E) :
    hH.bf φ x y = ∑ k : Fin 4, ![4⁻¹, -4⁻¹, -(4⁻¹ * I), 4⁻¹ * I] k *
      (hH.qf φ (![x + y, x - y, x + I • y, x - I • y] k) : ℂ) := by
  simp only [bf, Fin.sum_univ_four]
  simp
  ring

/-- Combinations of `bf` vanishing on `C_c` vanish on bounded measurable functions. -/
theorem sum_bf_eq_zero (hH : IsSelfAdjoint H) {ι : Type*} (s : Finset ι) (x y : ι → E)
    (d : ι → ℂ) (h : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, d i * hH.bf g (x i) (y i) = 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ t, |φ t| ≤ C) :
    ∑ i ∈ s, d i * hH.bf φ (x i) (y i) = 0 := by
  have key : ∀ ψ : ℝ → ℝ, ∑ i ∈ s, d i * hH.bf ψ (x i) (y i) =
      ∑ p ∈ s ×ˢ (Finset.univ : Finset (Fin 4)),
        (d p.1 * ![4⁻¹, -4⁻¹, -(4⁻¹ * I), 4⁻¹ * I] p.2) *
          (hH.qf ψ (![x p.1 + y p.1, x p.1 - y p.1, x p.1 + I • y p.1,
            x p.1 - I • y p.1] p.2) : ℂ) := by
    intro ψ
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bf_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [key]
  exact hH.sum_qf_eq_zero _ _ _ (fun g => by rw [← key]; exact h g) hφ hC

section Borel

variable (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ t, |φ t| ≤ C)
include hH hφ hC

theorem bf_add_right (x y y' : E) : hH.bf φ x (y + y') = hH.bf φ x y + hH.bf φ x y' := by
  have := hH.sum_bf_eq_zero Finset.univ ![x, x, x] ![y + y', y, y'] ![1, -1, -1]
    (fun g => by
      simp only [Fin.sum_univ_three, bf_cc]
      simp [map_add]) hφ hC
  simp only [Fin.sum_univ_three] at this
  simp at this
  linear_combination this

theorem bf_smul_right (c : ℂ) (x y : E) : hH.bf φ x (c • y) = c * hH.bf φ x y := by
  have := hH.sum_bf_eq_zero Finset.univ ![x, x] ![c • y, y] ![1, -c]
    (fun g => by
      simp only [Fin.sum_univ_two, bf_cc]
      simp [map_smul]) hφ hC
  simp only [Fin.sum_univ_two] at this
  simp at this
  linear_combination this

theorem bf_add_left (x x' y : E) : hH.bf φ (x + x') y = hH.bf φ x y + hH.bf φ x' y := by
  have := hH.sum_bf_eq_zero Finset.univ ![x + x', x, x'] ![y, y, y] ![1, -1, -1]
    (fun g => by
      simp only [Fin.sum_univ_three, bf_cc]
      simp) hφ hC
  simp only [Fin.sum_univ_three] at this
  simp at this
  linear_combination this

theorem bf_smul_left (c : ℂ) (x y : E) :
    hH.bf φ (c • x) y = (starRingEnd ℂ) c * hH.bf φ x y := by
  have := hH.sum_bf_eq_zero Finset.univ ![c • x, x] ![y, y] ![1, -(starRingEnd ℂ) c]
    (fun g => by
      simp only [Fin.sum_univ_two, bf_cc]
      simp; ring) hφ hC
  simp only [Fin.sum_univ_two] at this
  simp at this
  linear_combination this

/-- `∫ φ dμ_{x,x} = ∫ φ dμₓ`. -/
theorem bf_self (x : E) : hH.bf φ x x = hH.qf φ x := by
  have := hH.sum_qf_eq_zero Finset.univ ![x + x, x - x, x + I • x, x - I • x, x]
    ![4⁻¹, -4⁻¹, -(4⁻¹ * I), 4⁻¹ * I, -1]
    (fun g => by
      have e := hH.bf_cc g x x
      rw [bf] at e
      simp only [Fin.sum_univ_five, Matrix.cons_val]
      rw [qf_cc hH g x]
      linear_combination e) hφ hC
  simp only [Fin.sum_univ_five, Matrix.cons_val] at this
  rw [bf]
  linear_combination this

omit hφ in
theorem abs_qf_le (v : E) : |hH.qf φ v| ≤ C * ‖v‖ ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 := norm_integral_le_of_norm_le_const (μ := hH.spectralMeasure v) (f := φ)
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hC t)
  have h2 : (hH.spectralMeasure v).real Set.univ ≤ ‖v‖ ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (hH.spectralMeasure_univ_le v)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)

omit hφ in
theorem norm_bf_le_sq (x y : E) : ‖hH.bf φ x y‖ ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hn : ∀ v : E, ‖(hH.qf φ v : ℂ)‖ ≤ C * ‖v‖ ^ 2 := fun v => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hH.abs_qf_le hC v
  have hnI : ∀ v : E, ‖I * (hH.qf φ v : ℂ)‖ ≤ C * ‖v‖ ^ 2 := fun v => by
    rw [norm_mul, Complex.norm_I, one_mul]; exact hn v
  have p1 := parallelogram_law_with_norm_mul ℂ x y
  have p2 := parallelogram_law_with_norm_mul ℂ x (I • y)
  rw [norm_smul, Complex.norm_I, one_mul] at p2
  rw [bf, norm_mul, norm_inv, Complex.norm_ofNat]
  have hsum : ∀ a b c d : ℂ, ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
    calc ‖a - b - c + d‖ ≤ ‖a - b - c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine (mul_le_mul_of_nonneg_left ((hsum _ _ _ _).trans (add_le_add (add_le_add (add_le_add
    (hn _) (hn _)) (hnI _)) (hnI _))) (by norm_num)).trans_eq ?_
  linear_combination (4⁻¹ * C) * (p1 + p2)

theorem bf_zero_left (y : E) : hH.bf φ 0 y = 0 := by
  have := hH.bf_smul_left hφ hC 0 0 y
  simpa using this

theorem bf_zero_right (x : E) : hH.bf φ x 0 = 0 := by
  have := hH.bf_smul_right hφ hC 0 x 0
  simpa using this

theorem norm_bf_le (x y : E) : ‖hH.bf φ x y‖ ≤ 2 * C * ‖x‖ * ‖y‖ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hH.bf_zero_left hφ hC]; simp
  rcases eq_or_ne y 0 with rfl | hy
  · rw [hH.bf_zero_right hφ hC]; simp
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set s := Real.sqrt (‖y‖ / ‖x‖)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hb ha)
  have hs2 : s ^ 2 = ‖y‖ / ‖x‖ := Real.sq_sqrt (div_pos hb ha).le
  have e : hH.bf φ x y = hH.bf φ ((s : ℂ) • x) (((s⁻¹ : ℝ) : ℂ) • y) := by
    rw [hH.bf_smul_left hφ hC, hH.bf_smul_right hφ hC, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  rw [e]
  refine (hH.norm_bf_le_sq hC _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, mul_pow, inv_pow, hs2]
  field_simp
  ring

end Borel

/-- Bounded measurable real functions. -/
def IsBddMeas (φ : ℝ → ℝ) : Prop := Measurable φ ∧ ∃ C, ∀ t, |φ t| ≤ C

/-- The bounded sesquilinear form `(x, y) ↦ ∫ φ dμ_{x,y}`. -/
noncomputable def bfCLM (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : IsBddMeas φ) :
    E →L⋆[ℂ] E →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (hH.bf φ)
      (hH.bf_add_left hφ.1 hφ.2.choose_spec)
      (fun c x y => hH.bf_smul_left hφ.1 hφ.2.choose_spec c x y)
      (hH.bf_add_right hφ.1 hφ.2.choose_spec)
      (fun c x y => hH.bf_smul_right hφ.1 hφ.2.choose_spec c x y))
    (2 * hφ.2.choose) fun x y => hH.norm_bf_le hφ.1 hφ.2.choose_spec x y

open Classical in
/-- The **Borel functional calculus** `φ(H)` for bounded measurable real `φ`:
`⟪x, φ(H) y⟫ = ∫ φ dμ_{x,y}` (and `0` for other `φ`). -/
noncomputable def borel (hH : IsSelfAdjoint H) (φ : ℝ → ℝ) : E →L[ℂ] E :=
  if h : IsBddMeas φ then
    ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (hH.bfCLM h))
  else 0

theorem inner_borel (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : IsBddMeas φ) (x y : E) :
    ⟪x, hH.borel φ y⟫_ℂ = hH.bf φ x y := by
  simp only [borel, hφ, ↓reduceDIte]
  rw [ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- **Spectral theorem, Borel form**: `⟪x, φ(H) x⟫ = ∫ φ dμₓ`. -/
theorem inner_borel_self (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : IsBddMeas φ) (x : E) :
    ⟪x, hH.borel φ x⟫_ℂ = ((∫ t, φ t ∂(hH.spectralMeasure x) : ℝ) : ℂ) := by
  rw [inner_borel hH hφ, hH.bf_self hφ.1 hφ.2.choose_spec]
  rfl

theorem isBddMeas_cc (g : C_c(ℝ, ℝ)) : IsBddMeas g := by
  refine ⟨g.continuous.measurable, ?_⟩
  obtain ⟨C, hC⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
  exact ⟨C, fun t => by rw [← Real.norm_eq_abs]; exact hC t⟩

/-- The Borel calculus extends the continuous one. -/
theorem borel_cc (hH : IsSelfAdjoint H) (g : C_c(ℝ, ℝ)) : hH.borel g = hH.fc (ofRealC₀ g) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [inner_borel hH (isBddMeas_cc g), bf_cc]

/-- `φ(H)` is positive when `φ ≥ 0`. -/
theorem borel_nonneg (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : IsBddMeas φ) (h0 : ∀ t, 0 ≤ φ t) :
    0 ≤ hH.borel φ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have e : ⟪hH.borel φ x, x⟫_ℂ = ((∫ t, φ t ∂(hH.spectralMeasure x) : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_borel_self hH hφ, Complex.conj_ofReal]
  rw [e]
  exact ⟨by simp, by simpa using integral_nonneg h0⟩

/-- `φ(H)` is self-adjoint. -/
theorem isSelfAdjoint_borel (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : IsBddMeas φ) :
    _root_.IsSelfAdjoint (hH.borel φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  change (starRingEnd ℂ) ⟪hH.borel φ x, x⟫_ℂ = ⟪hH.borel φ x, x⟫_ℂ
  rw [← inner_conj_symm, inner_borel_self hH hφ, Complex.conj_ofReal, Complex.conj_ofReal]


/-- Combinations of `∫ φ k dμ_v` vanishing on `C_c` vanish on bounded measurable `φ`. -/
theorem sum_qfk_eq_zero (hH : IsSelfAdjoint H) {ι : Type*} (s : Finset ι) (v : ι → E)
    (k : ι → ℝ → ℝ) (hk : ∀ i, Measurable (k i)) {K : ℝ} (hK : ∀ i t, |k i t| ≤ K)
    (c : ι → ℂ)
    (h : ∀ g : C_c(ℝ, ℝ), ∑ i ∈ s, c i *
      ((∫ t, g t * k i t ∂(hH.spectralMeasure (v i)) : ℝ) : ℂ) = 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ t, |φ t| ≤ C) :
    ∑ i ∈ s, c i * ((∫ t, φ t * k i t ∂(hH.spectralMeasure (v i)) : ℝ) : ℂ) = 0 := by
  have hre := sum_integral_mul_eq_zero_of_cc (μ := fun i => hH.spectralMeasure (v i)) s k hk hK
    (fun i => (c i).re) (fun g => by simpa [Complex.re_sum] using congrArg Complex.re (h g))
    hφ hC
  have him := sum_integral_mul_eq_zero_of_cc (μ := fun i => hH.spectralMeasure (v i)) s k hk hK
    (fun i => (c i).im) (fun g => by simpa [Complex.im_sum] using congrArg Complex.im (h g))
    hφ hC
  apply Complex.ext
  · simpa [Complex.re_sum] using hre
  · simpa [Complex.im_sum] using him

theorem bddMeas_cc (g : C_c(ℝ, ℝ)) : ∃ C, ∀ t, |g t| ≤ C := (isBddMeas_cc g).2

/-- Representation of `bf (ψ k) x y - bf ψ x' y'` as one sum, for the extension arguments. -/
theorem bf_sub_eq_sum (hH : IsSelfAdjoint H) (ψ k : ℝ → ℝ) (x y x' y' : E) :
    hH.bf (fun t => ψ t * k t) x y - hH.bf ψ x' y' =
      ∑ p : Fin 4 ⊕ Fin 4, Sum.elim (fun j => ![4⁻¹, -4⁻¹, -(4⁻¹ * I), 4⁻¹ * I] j)
        (fun j => -![4⁻¹, -4⁻¹, -(4⁻¹ * I), 4⁻¹ * I] j) p *
        ((∫ t, ψ t * Sum.elim (fun _ => k) (fun _ _ => (1 : ℝ)) p t ∂(hH.spectralMeasure
          (Sum.elim (fun j => ![x + y, x - y, x + I • y, x - I • y] j)
            (fun j => ![x' + y', x' - y', x' + I • y', x' - I • y'] j) p)) : ℝ) : ℂ) := by
  rw [Fintype.sum_sum_type, bf_eq_sum, bf_eq_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, mul_one, qf, neg_mul]

/-- **Multiplicativity, first step**: `(φ h)(H) = φ(H) h(H)` for `h ∈ C_c`. -/
theorem borel_mul_cc (hH : IsSelfAdjoint H) {φ : ℝ → ℝ} (hφ : IsBddMeas φ) (h : C_c(ℝ, ℝ)) :
    hH.borel (fun t => φ t * h t) = hH.borel φ * hH.fc (ofRealC₀ h) := by
  obtain ⟨Ch, hCh⟩ := bddMeas_cc h
  have hφh : IsBddMeas fun t => φ t * h t := by
    obtain ⟨C, hC⟩ := hφ.2
    refine ⟨hφ.1.mul h.continuous.measurable, C * Ch, fun t => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC t) (hCh t) (abs_nonneg _) ((abs_nonneg _).trans (hC t))
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [mul_apply_eq_comp, inner_borel hH hφh, inner_borel hH hφ, ← sub_eq_zero,
    bf_sub_eq_sum]
  obtain ⟨C, hC⟩ := hφ.2
  refine hH.sum_qfk_eq_zero _ _ _ (fun p => ?_) (K := max Ch 1) (fun p t => ?_) _
    (fun g => ?_) hφ.1 hC
  · rcases p with p | p
    · exact h.continuous.measurable
    · exact measurable_const
  · rcases p with p | p
    · exact (hCh t).trans (le_max_left _ _)
    · simp
  · rw [← bf_sub_eq_sum]
    have e : (fun t => g t * h t) = ⇑(g * h) := rfl
    rw [e, bf_cc, bf_cc, CompactlySupportedContinuousMap.ofRealC₀_mul, hH.fc_mul,
      mul_apply_eq_comp, sub_self]

/-- **Multiplicativity**: `(φ ψ)(H) = φ(H) ψ(H)`. -/
theorem borel_mul (hH : IsSelfAdjoint H) {φ ψ : ℝ → ℝ} (hφ : IsBddMeas φ) (hψ : IsBddMeas ψ) :
    hH.borel (fun t => φ t * ψ t) = hH.borel φ * hH.borel ψ := by
  obtain ⟨Cφ, hCφ⟩ := hφ.2
  obtain ⟨Cψ, hCψ⟩ := hψ.2
  have hφψ : IsBddMeas fun t => ψ t * φ t := by
    refine ⟨hψ.1.mul hφ.1, Cψ * Cφ, fun t => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hCψ t) (hCφ t) (abs_nonneg _) ((abs_nonneg _).trans (hCψ t))
  have hsa := hH.isSelfAdjoint_borel hφ
  have ecomm : (fun t => φ t * ψ t) = fun t => ψ t * φ t := funext fun t => mul_comm _ _
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [mul_apply_eq_comp, ecomm, inner_borel hH hφψ, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq, inner_borel hH hψ, ← sub_eq_zero,
    bf_sub_eq_sum]
  refine hH.sum_qfk_eq_zero _ _ _ (fun p => ?_) (K := max Cφ 1) (fun p t => ?_) _
    (fun g => ?_) hψ.1 hCψ
  · rcases p with p | p
    · exact hφ.1
    · exact measurable_const
  · rcases p with p | p
    · exact (hCφ t).trans (le_max_left _ _)
    · simp
  · rw [← bf_sub_eq_sum]
    have e : (fun t => g t * φ t) = fun t => φ t * g t := funext fun t => mul_comm _ _
    rw [e, ← inner_borel hH (hφ := by
        obtain ⟨Cg, hCg⟩ := bddMeas_cc g
        refine ⟨hφ.1.mul g.continuous.measurable, Cφ * Cg, fun t => ?_⟩
        rw [abs_mul]
        exact mul_le_mul (hCφ t) (hCg t) (abs_nonneg _) ((abs_nonneg _).trans (hCφ t))),
      borel_mul_cc hH hφ, mul_apply_eq_comp, bf_cc, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq, sub_self]


/-- Cutoffs `0 ≤ gₙ ≤ 1` in `C_c` with `gₙ = 1` on `[-(n+1), n+1]`. -/
theorem exists_cutoff (n : ℕ) : ∃ g : C_c(ℝ, ℝ), (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧
    ∀ t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), g t = 1 := by
  obtain ⟨f, hf1, -, hcs, hf01⟩ := exists_continuous_one_zero_of_isCompact (isCompact_Icc
    (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) isClosed_empty (Set.disjoint_empty _)
  exact ⟨⟨f, hcs⟩, fun t => hf01 t, fun t ht => hf1 ht⟩

/-- The cutoff `gₙ` of `exists_cutoff`. -/
noncomputable def cutoff (n : ℕ) : C_c(ℝ, ℝ) := (exists_cutoff n).choose

theorem cutoff_mem (n : ℕ) (t : ℝ) : 0 ≤ cutoff n t ∧ cutoff n t ≤ 1 :=
  (exists_cutoff n).choose_spec.1 t

theorem cutoff_eq_one (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :
    cutoff n t = 1 :=
  (exists_cutoff n).choose_spec.2 t ht

theorem eventually_cutoff_eq_one (t : ℝ) : ∀ᶠ n in atTop, cutoff n t = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  refine cutoff_eq_one n t ?_
  have : |t| ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem norm_fc_cutoff_le (hH : IsSelfAdjoint H) (n : ℕ) :
    ‖hH.fc (ofRealC₀ (cutoff n))‖ ≤ 1 :=
  (hH.norm_fc_le _).trans (ZeroAtInftyContinuousMap.norm_le_of_forall zero_le_one fun t => by
    rw [ofRealC₀_apply, Complex.norm_real, Real.norm_of_nonneg (cutoff_mem n t).1]
    exact (cutoff_mem n t).2)

/-- `gₙ(H) → 1` strongly. -/
theorem tendsto_fc_cutoff (hH : IsSelfAdjoint H) (x : E) :
    Tendsto (fun n => hH.fc (ofRealC₀ (cutoff n)) x) atTop (𝓝 x) := by
  have hg01 := cutoff_mem
  have hg1 := cutoff_eq_one
  set g := cutoff
  have hT := hH.norm_fc_cutoff_le
  -- strong convergence `gₙ(H) → 1` on the range of `r(H)`
  have hconv : ∀ z, Tendsto (fun n => hH.fc (ofRealC₀ (g n)) (hH.rH z)) atTop
      (𝓝 (hH.rH z)) := by
    intro z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ n : ℕ, ‖hH.fc (ofRealC₀ (g n)) (hH.rH z) - hH.rH z‖ ≤
        ((n : ℝ) + 1)⁻¹ * ‖z‖ := by
      intro n
      rw [rH, ← mul_apply_eq_comp, ← hH.fc_mul, ← _root_.sub_apply, ← hH.fc_sub]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hH.norm_fc_le _).trans (ZeroAtInftyContinuousMap.norm_le_of_forall (by positivity)
          fun t => ?_)) (norm_nonneg _))
      change ‖(g n t : ℂ) * resolventFun t - resolventFun t‖ ≤ ((n : ℝ) + 1)⁻¹
      rw [← sub_one_mul, norm_mul, resolventFun_apply]
      by_cases ht : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      · rw [hg1 n t ht]; simp; positivity
      · have hlt : (n : ℝ) + 1 < |t| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have h1 : ‖((g n t : ℂ) - 1)‖ ≤ 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_le]
          constructor <;> linarith [(hg01 n t).1, (hg01 n t).2]
        have h2 : ‖((t : ℂ) + I)⁻¹‖ ≤ ((n : ℝ) + 1)⁻¹ := by
          have := norm_mul_inv_ofReal_add_I_le_one t
          rw [le_inv_comm₀ (by
            rw [norm_pos_iff]; exact inv_ne_zero (ofReal_add_I_ne_zero t)) (by positivity)]
          rw [norm_inv, inv_inv]
          have h3 : |t| ≤ ‖(t : ℂ) + I‖ := by
            have := Complex.abs_re_le_norm ((t : ℂ) + I); simpa using this
          linarith
        calc _ ≤ 1 * ((n : ℝ) + 1)⁻¹ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => one_div _
    simpa using this.mul_const ‖z‖
  exact tendsto_of_denseRange hT hH.denseRange_rH hconv x

/-- `μₓ(ℝ) = ‖x‖²`: the spectral measure of a unit vector is a probability measure. -/
theorem spectralMeasure_univ (hH : IsSelfAdjoint H) (x : E) :
    (hH.spectralMeasure x).real Set.univ = ‖x‖ ^ 2 := by
  have hg01 := cutoff_mem
  set g := cutoff
  have hstrong := hH.tendsto_fc_cutoff x
  -- the inner products converge to `‖x‖²`
  have h1 : Tendsto (fun n => ⟪x, hH.fc (ofRealC₀ (g n)) x⟫_ℂ) atTop (𝓝 ⟪x, x⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hstrong
  -- and to `μₓ(ℝ)` by dominated convergence
  have h2 : Tendsto (fun n => ∫ t, g n t ∂(hH.spectralMeasure x)) atTop
      (𝓝 (∫ _, (1 : ℝ) ∂(hH.spectralMeasure x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (g n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [Real.norm_of_nonneg (hg01 n t).1]; exact (hg01 n t).2
    · exact tendsto_const_nhds.congr' ((eventually_cutoff_eq_one t).mono fun n h => h.symm)
  have h3 : Tendsto (fun n => ⟪x, hH.fc (ofRealC₀ (g n)) x⟫_ℂ) atTop
      (𝓝 ((∫ _, (1 : ℝ) ∂(hH.spectralMeasure x) : ℝ) : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp h2).congr fun n => ?_
    exact (hH.inner_fc_eq_integral x (g n)).symm
  have := tendsto_nhds_unique h3 h1
  rw [inner_self_eq_norm_sq_to_K, integral_const, smul_eq_mul, mul_one] at this
  have h4 : (((hH.spectralMeasure x).real Set.univ : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [this, Complex.ofReal_pow]; rfl
  exact Complex.ofReal_injective h4


/-- For a unit vector, `μₓ` is a probability measure. -/
theorem isProbabilityMeasure_spectralMeasure (hH : IsSelfAdjoint H) {x : E} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (hH.spectralMeasure x) := by
  refine ⟨?_⟩
  have h := hH.spectralMeasure_univ x
  rw [hx, one_pow, measureReal_def] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h, ENNReal.ofReal_one]

theorem isBddMeas_indicator {A : Set ℝ} (hA : MeasurableSet A) : IsBddMeas (A.indicator 1) := by
  refine ⟨measurable_const.indicator hA, 1, fun t => ?_⟩
  by_cases h : t ∈ A <;> simp [h]

/-- The **spectral projection** `E(A) = 1_A(H)`. -/
noncomputable def spectralProj (hH : IsSelfAdjoint H) (A : Set ℝ) : E →L[ℂ] E :=
  hH.borel (A.indicator 1)

/-- **Born rule for the spectrum**: `⟪x, E(A) x⟫ = μₓ(A)`. -/
theorem inner_spectralProj_self (hH : IsSelfAdjoint H) {A : Set ℝ} (hA : MeasurableSet A)
    (x : E) : ⟪x, hH.spectralProj A x⟫_ℂ = (((hH.spectralMeasure x).real A : ℝ) : ℂ) := by
  rw [spectralProj, inner_borel_self hH (isBddMeas_indicator hA), integral_indicator_one hA]

theorem spectralProj_inter (hH : IsSelfAdjoint H) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    hH.spectralProj (A ∩ B) = hH.spectralProj A * hH.spectralProj B := by
  rw [spectralProj, spectralProj, spectralProj, ← borel_mul hH (isBddMeas_indicator hA)
    (isBddMeas_indicator hB)]
  congr 1
  rw [Set.inter_indicator_one]
  rfl

/-- `E(A)` is an orthogonal projection. -/
theorem isStarProjection_spectralProj (hH : IsSelfAdjoint H) {A : Set ℝ}
    (hA : MeasurableSet A) : IsStarProjection (hH.spectralProj A) := by
  refine ⟨?_, hH.isSelfAdjoint_borel (isBddMeas_indicator hA)⟩
  change hH.spectralProj A * hH.spectralProj A = hH.spectralProj A
  rw [← spectralProj_inter hH hA hA, Set.inter_self]

omit [CompleteSpace E] in
theorem eq_of_inner_self_eq {S T : E →L[ℂ] E} (h : ∀ x, ⟪x, S x⟫_ℂ = ⟪x, T x⟫_ℂ) : S = T := by
  have := (_root_.inner_map_self_eq_zero ((S - T : E →L[ℂ] E) : E →ₗ[ℂ] E)).mp
    fun x => by
      change ⟪(S - T) x, x⟫_ℂ = 0
      rw [_root_.sub_apply, inner_sub_left, ← inner_conj_symm, h, inner_conj_symm, sub_self]
  exact sub_eq_zero.mp (ContinuousLinearMap.coe_injective this)

theorem spectralProj_univ (hH : IsSelfAdjoint H) : hH.spectralProj Set.univ = 1 := by
  refine eq_of_inner_self_eq fun x => ?_
  rw [inner_spectralProj_self hH MeasurableSet.univ, spectralMeasure_univ, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem spectralProj_empty (hH : IsSelfAdjoint H) : hH.spectralProj ∅ = 0 := by
  refine eq_of_inner_self_eq fun x => ?_
  rw [inner_spectralProj_self hH MeasurableSet.empty]
  simp

end IsSelfAdjoint

open scoped ENNReal NNReal BoundedContinuousFunction

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E}

open Complex CompactlySupportedContinuousMap ZeroAtInftyContinuousMap

/-- A real continuous function times a cutoff, as an element of `C_c(ℝ, ℝ)`. -/
noncomputable def mulCutoff (f : C(ℝ, ℝ)) (n : ℕ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun t => f t * cutoff n t, f.continuous.mul (cutoff n).continuous⟩,
    (cutoff n).hasCompactSupport.mul_left⟩

theorem mulCutoff_apply (f : C(ℝ, ℝ)) (n : ℕ) (t : ℝ) :
    mulCutoff f n t = f t * cutoff n t := rfl

/-- `⟪x, f(H) x⟫ = ∫ f dμₓ` for `f ∈ C₀(ℝ, ℂ)`. -/
theorem inner_fc_eq_integral_C₀ (hH : IsSelfAdjoint H) (x : E) (f : C₀(ℝ, ℂ)) :
    ⟪x, hH.fc f x⟫_ℂ = ∫ t, f t ∂(hH.spectralMeasure x) := by
  set a : C(ℝ, ℝ) := ⟨fun t => (f t).re, continuous_re.comp f.continuous⟩
  set b : C(ℝ, ℝ) := ⟨fun t => (f t).im, continuous_im.comp f.continuous⟩
  -- the truncations
  have hn : ∀ n, ⟪x, hH.fc (f * ofRealC₀ (cutoff n)) x⟫_ℂ =
      ∫ t, f t * (cutoff n t : ℂ) ∂(hH.spectralMeasure x) := by
    intro n
    have e : f * ofRealC₀ (cutoff n) = ofRealC₀ (mulCutoff a n) + I • ofRealC₀ (mulCutoff b n) := by
      ext t
      simp only [_root_.mul_apply, _root_.add_apply, _root_.smul_apply, ofRealC₀_apply,
        mulCutoff_apply, smul_eq_mul, a, b, ContinuousMap.coe_mk]
      apply Complex.ext <;> simp
    rw [e, hH.fc_add, hH.fc_smul, _root_.add_apply, _root_.smul_apply, inner_add_right,
      inner_smul_right, hH.inner_fc_eq_integral, hH.inner_fc_eq_integral]
    have ia : Integrable (fun t => (mulCutoff a n t : ℂ)) (hH.spectralMeasure x) :=
      ((mulCutoff a n).continuous.integrable_of_hasCompactSupport
        (mulCutoff a n).hasCompactSupport).ofReal
    have ib : Integrable (fun t => (mulCutoff b n t : ℂ)) (hH.spectralMeasure x) :=
      ((mulCutoff b n).continuous.integrable_of_hasCompactSupport
        (mulCutoff b n).hasCompactSupport).ofReal
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_add ia (ib.const_mul I)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [mulCutoff_apply, a, b, ContinuousMap.coe_mk]
    apply Complex.ext <;> simp
  have h1 : Tendsto (fun n => ⟪x, hH.fc (f * ofRealC₀ (cutoff n)) x⟫_ℂ) atTop
      (𝓝 ⟪x, hH.fc f x⟫_ℂ) := by
    have : ∀ n, hH.fc (f * ofRealC₀ (cutoff n)) x = hH.fc f (hH.fc (ofRealC₀ (cutoff n)) x) :=
      fun n => by rw [hH.fc_mul, mul_apply_eq_comp]
    simp only [this]
    exact (continuous_const.inner (hH.fc f).continuous).continuousAt.tendsto.comp
      (hH.tendsto_fc_cutoff x)
  have h2 : Tendsto (fun n => ∫ t, f t * (cutoff n t : ℂ) ∂(hH.spectralMeasure x)) atTop
      (𝓝 (∫ t, f t ∂(hH.spectralMeasure x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.mul (continuous_ofReal.comp
        (cutoff n).continuous)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_mem n t).1]
      calc ‖f t‖ * cutoff n t ≤ ‖f‖ * 1 :=
            mul_le_mul (by simpa using f.toBCF.norm_coe_le_norm t) (cutoff_mem n t).2
              (cutoff_mem n t).1 (norm_nonneg _)
        _ = ‖f‖ := mul_one _
    · refine tendsto_const_nhds.congr' ((eventually_cutoff_eq_one t).mono fun n h => ?_)
      show f t = f t * _
      rw [h]; simp
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hn n).symm)

theorem fb_mul_fc (hH : IsSelfAdjoint H) (f : ℝ →ᵇ ℂ) (g : C₀(ℝ, ℂ)) :
    hH.fb f * hH.fc g = hH.fc (bcfMul f g) := by
  refine hH.ext_rH fun z => ?_
  have c : hH.fc g (hH.rH z) = hH.rH (hH.fc g z) := by
    rw [rH, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hH.fc_comm]
  rw [mul_apply_eq_comp, c, fb_rH, rH, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← hH.fc_mul,
    ← hH.fc_mul]
  congr 2
  ext t
  simp only [_root_.mul_apply, bcfMul_apply]
  ring

/-- `⟪x, f(H) x⟫ = ∫ f dμₓ` for bounded continuous `f`. -/
theorem inner_fb_eq_integral (hH : IsSelfAdjoint H) (x : E) (f : ℝ →ᵇ ℂ) :
    ⟪x, hH.fb f x⟫_ℂ = ∫ t, f t ∂(hH.spectralMeasure x) := by
  have h1 : Tendsto (fun n => ⟪x, hH.fb f (hH.fc (ofRealC₀ (cutoff n)) x)⟫_ℂ) atTop
      (𝓝 ⟪x, hH.fb f x⟫_ℂ) :=
    (continuous_const.inner (hH.fb f).continuous).continuousAt.tendsto.comp
      (hH.tendsto_fc_cutoff x)
  have hn : ∀ n, ⟪x, hH.fb f (hH.fc (ofRealC₀ (cutoff n)) x)⟫_ℂ =
      ∫ t, f t * (cutoff n t : ℂ) ∂(hH.spectralMeasure x) := fun n => by
    rw [← mul_apply_eq_comp, fb_mul_fc, inner_fc_eq_integral_C₀]
    rfl
  have h2 : Tendsto (fun n => ∫ t, f t * (cutoff n t : ℂ) ∂(hH.spectralMeasure x)) atTop
      (𝓝 (∫ t, f t ∂(hH.spectralMeasure x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.mul (continuous_ofReal.comp
        (cutoff n).continuous)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_mem n t).1]
      calc ‖f t‖ * cutoff n t ≤ ‖f‖ * 1 :=
            mul_le_mul (f.norm_coe_le_norm t) (cutoff_mem n t).2 (cutoff_mem n t).1
              (norm_nonneg _)
        _ = ‖f‖ := mul_one _
    · refine tendsto_const_nhds.congr' ((eventually_cutoff_eq_one t).mono fun n h => ?_)
      show f t = f t * _
      rw [h]; simp
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hn n).symm)

/-- `|r|²` as a density, `r(t) = (t + i)⁻¹`. -/
noncomputable def rDensity (t : ℝ) : NNReal := ‖((t : ℂ) + I)⁻¹‖₊ ^ 2

theorem measurable_rDensity : Measurable rDensity := by
  unfold rDensity; fun_prop

theorem rDensity_le_one (t : ℝ) : rDensity t ≤ 1 := by
  rw [rDensity, ← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm, NNReal.coe_one]
  exact pow_le_one₀ (norm_nonneg _) (norm_inv_ofReal_add_I_le_one t)

/-- `μ_{r(H) y} = |r|² μ_y`. -/
theorem spectralMeasure_rH (hH : IsSelfAdjoint H) (y : E) :
    hH.spectralMeasure (hH.rH y) =
      (hH.spectralMeasure y).withDensity fun t => (rDensity t : ℝ≥0∞) := by
  have : IsFiniteMeasure ((hH.spectralMeasure y).withDensity fun t => (rDensity t : ℝ≥0∞)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ t, (rDensity t : ℝ≥0∞) ∂(hH.spectralMeasure y) ≤ ∫⁻ _, 1 ∂(hH.spectralMeasure y) :=
          lintegral_mono fun t => ENNReal.coe_le_one_iff.mpr (rDensity_le_one t)
      _ < ⊤ := by rw [lintegral_const, one_mul]; exact measure_lt_top _ _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  rw [integral_withDensity_eq_integral_smul measurable_rDensity]
  apply Complex.ofReal_injective
  have e : ⟪hH.rH y, hH.fc (ofRealC₀ g) (hH.rH y)⟫_ℂ =
      ⟪y, (star hH.rH * hH.fc (ofRealC₀ g) * hH.rH) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    rfl
  rw [← hH.inner_fc_eq_integral, e, rH, ← hH.fc_star, ← hH.fc_mul, ← hH.fc_mul,
    inner_fc_eq_integral_C₀, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change star (resolventFun t) * (g t : ℂ) * resolventFun t = _
  rw [mul_comm (star _), mul_assoc, star_mul_self_eq_norm_sq]
  show _ = ((rDensity t • g t : ℝ) : ℂ)
  rw [NNReal.smul_def, smul_eq_mul, rDensity, NNReal.coe_pow, coe_nnNorm, resolventFun_apply]
  push_cast
  ring

/-- Every `x ∈ dom H` is `r(H) ((H + i) x)`. -/
theorem rH_add_I (hH : IsSelfAdjoint H) (x : H.domain) :
    hH.rH (H x + I • (x : E)) = x := by
  obtain ⟨x', hx', hHx'⟩ := hH.fc_resolvent_spec resolventFun resolventFun_apply
    (H x + I • (x : E))
  change hH.rH _ = _ at hx'
  rw [hx']
  set v : H.domain := x' - x
  have h0 : H v + I • (v : E) = 0 := by
    have hs : H v = H x' - H x := H.toFun.map_sub x' x
    simp only [v, Submodule.coe_sub, smul_sub] at hs ⊢
    rw [hs, sub_add_sub_comm, hHx', sub_self]
  have := hH.mul_norm_le (c := I) Complex.I_re (l := 1) zero_le_one v
  have e : ((1 : ℝ) : ℂ) • (v : E) - I • H v = (-I) • (H v + I • (v : E)) := by
    rw [smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, Complex.ofReal_one, one_smul,
      neg_smul]; abel
  rw [e, h0, smul_zero, norm_zero, one_mul] at this
  have hv : (v : E) = 0 := norm_le_zero_iff.mp this
  simp only [v, Submodule.coe_sub] at hv
  exact (sub_eq_zero.mp hv)

/-- The bounded continuous function `s(t) = t / (t + i)`. -/
noncomputable def sBCF : ℝ →ᵇ ℂ := 1 + (-I) • resolventFun.toBCF

theorem sBCF_apply (t : ℝ) : sBCF t = (t : ℂ) * ((t : ℂ) + I)⁻¹ := by
  change 1 + (-I) * ((t : ℂ) + I)⁻¹ = _
  have h := ofReal_add_I_ne_zero t
  field_simp
  ring

theorem fb_sBCF (hH : IsSelfAdjoint H) : hH.fb sBCF = 1 - I • hH.rH := by
  rw [sBCF, fb_add, fb_one, fb_smul, fb_toBCF, rH, neg_smul, ← sub_eq_add_neg]

theorem H_eq_fb (hH : IsSelfAdjoint H) (x : H.domain) :
    H x = hH.fb sBCF (H x + I • (x : E)) := by
  rw [fb_sBCF, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply, rH_add_I]
  abel

theorem norm_fb_apply_sq (hH : IsSelfAdjoint H) (f : ℝ →ᵇ ℂ) (y : E) :
    ((‖hH.fb f y‖ ^ 2 : ℝ) : ℂ) = ∫ t, ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂(hH.spectralMeasure y) := by
  have e : ⟪hH.fb f y, hH.fb f y⟫_ℂ = ⟪y, hH.fb (star f * f) y⟫_ℂ := by
    rw [fb_mul, ← fb_star, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint]
    rfl
  have e2 : ((‖hH.fb f y‖ ^ 2 : ℝ) : ℂ) = ⟪hH.fb f y, hH.fb f y⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [e2, e, inner_fb_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change star (f t) * f t = _
  rw [star_mul_self_eq_norm_sq]

theorem rDensity_mul_sq_le_one (t : ℝ) : (rDensity t : ℝ) * t ^ 2 ≤ 1 := by
  have h := norm_mul_inv_ofReal_add_I_le_one t
  rw [rDensity, NNReal.coe_pow, coe_nnNorm]
  have : (|t| * ‖((t : ℂ) + I)⁻¹‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h
  rw [mul_pow, sq_abs] at this
  linarith

theorem norm_sBCF_sq (t : ℝ) : ‖sBCF t‖ ^ 2 = (rDensity t : ℝ) * t ^ 2 := by
  rw [sBCF_apply, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, rDensity,
    NNReal.coe_pow, coe_nnNorm, mul_comm]

/-- **Spectral theorem, domain**: for `x ∈ dom H`, `t²` is `μₓ`-integrable and
`‖H x‖² = ∫ t² dμₓ`. -/
theorem norm_map_sq_eq_integral (hH : IsSelfAdjoint H) (x : H.domain) :
    Integrable (fun t : ℝ => t ^ 2) (hH.spectralMeasure x) ∧
      ‖H x‖ ^ 2 = ∫ t, t ^ 2 ∂(hH.spectralMeasure x) := by
  set y := H x + I • (x : E)
  have hμ : hH.spectralMeasure x = (hH.spectralMeasure y).withDensity
      fun t => (rDensity t : ℝ≥0∞) := by
    rw [← hH.spectralMeasure_rH, hH.rH_add_I]
  refine ⟨?_, ?_⟩
  · rw [hμ, integrable_withDensity_iff_integrable_smul measurable_rDensity]
    refine Integrable.of_bound
      (measurable_rDensity.smul (measurable_id.pow_const 2)).aestronglyMeasurable 1
      (Eventually.of_forall fun t => ?_)
    rw [NNReal.smul_def, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    exact rDensity_mul_sq_le_one t
  · apply Complex.ofReal_injective
    rw [hμ, integral_withDensity_eq_integral_smul measurable_rDensity, hH.H_eq_fb,
      norm_fb_apply_sq, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show ((‖sBCF t‖ ^ 2 : ℝ) : ℂ) = ((rDensity t • t ^ 2 : ℝ) : ℂ)
    rw [norm_sBCF_sq, NNReal.smul_def, smul_eq_mul]

/-- **Spectral theorem, expectation**: for `x ∈ dom H`, `⟪x, H x⟫ = ∫ t dμₓ`. -/
theorem inner_map_eq_integral (hH : IsSelfAdjoint H) (x : H.domain) :
    ⟪(x : E), H x⟫_ℂ = ((∫ t, t ∂(hH.spectralMeasure x) : ℝ) : ℂ) := by
  set y := H x + I • (x : E)
  have hμ : hH.spectralMeasure x = (hH.spectralMeasure y).withDensity
      fun t => (rDensity t : ℝ≥0∞) := by
    rw [← hH.spectralMeasure_rH, hH.rH_add_I]
  have e : ⟪(x : E), H x⟫_ℂ = ⟪y, hH.fb (star resolventFun.toBCF * sBCF) y⟫_ℂ := by
    have e1 : ⟪(x : E), H x⟫_ℂ = ⟪hH.rH y, hH.fb sBCF y⟫_ℂ := by
      rw [hH.rH_add_I x, ← hH.H_eq_fb x]
    rw [e1, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, rH, ← fb_toBCF, fb_star, ← fb_mul]
  rw [e, inner_fb_eq_integral, hμ, integral_withDensity_eq_integral_smul measurable_rDensity,
    ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change star (resolventFun t) * sBCF t = ((rDensity t • t : ℝ) : ℂ)
  rw [sBCF_apply, resolventFun_apply, ← mul_assoc, mul_comm (star _), mul_assoc,
    star_mul_self_eq_norm_sq, NNReal.smul_def, smul_eq_mul, rDensity, NNReal.coe_pow, coe_nnNorm]
  push_cast
  ring

/-- `pₙ(t) = (t + i) gₙ(t)`, compactly supported. -/
noncomputable def pCut (n : ℕ) : C₀(ℝ, ℂ) where
  toFun := fun t : ℝ => ((t : ℂ) + I) * (cutoff n t : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have hc : HasCompactSupport fun t : ℝ => ((t : ℂ) + I) * (cutoff n t : ℂ) :=
      ((cutoff n).hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
    exact hc.is_zero_at_infty

theorem pCut_apply (n : ℕ) (t : ℝ) : pCut n t = ((t : ℂ) + I) * (cutoff n t : ℂ) := rfl

theorem norm_fc_apply_sq (hH : IsSelfAdjoint H) (q : C₀(ℝ, ℂ)) (x : E) :
    ‖hH.fc q x‖ ^ 2 = ∫ t, ‖q t‖ ^ 2 ∂(hH.spectralMeasure x) := by
  apply Complex.ofReal_injective
  rw [← fb_toBCF, norm_fb_apply_sq, integral_complex_ofReal]
  rfl

theorem rH_fc_pCut (hH : IsSelfAdjoint H) (n : ℕ) (x : E) :
    hH.rH (hH.fc (pCut n) x) = hH.fc (ofRealC₀ (cutoff n)) x := by
  rw [rH, ← mul_apply_eq_comp, ← hH.fc_mul]
  congr 2
  ext t
  change ((t : ℂ) + I)⁻¹ * (((t : ℂ) + I) * (cutoff n t : ℂ)) = (cutoff n t : ℂ)
  rw [← mul_assoc, inv_mul_cancel₀ (ofReal_add_I_ne_zero t), one_mul]

theorem norm_ofReal_add_I_sq (t : ℝ) : ‖(t : ℂ) + I‖ ^ 2 = t ^ 2 + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- **Spectral theorem, domain (converse)**: if `∫ t² dμₓ < ∞` then `x ∈ dom H`. -/
theorem mem_domain_of_integrable (hH : IsSelfAdjoint H) (x : E)
    (h : Integrable (fun t : ℝ => t ^ 2) (hH.spectralMeasure x)) : x ∈ H.domain := by
  set μ := hH.spectralMeasure x
  have hw : Integrable (fun t : ℝ => t ^ 2 + 1) μ := h.add (integrable_const _)
  set y : ℕ → E := fun n => hH.fc (pCut n) x
  set d : ℕ → ℝ := fun n => ∫ t, (t ^ 2 + 1) * (1 - cutoff n t) ^ 2 ∂μ
  have hc01 := cutoff_mem
  have hsq : ∀ n t, (1 - cutoff n t) ^ 2 ≤ 1 := fun n t => by
    have := hc01 n t; nlinarith
  have hint : ∀ n, Integrable (fun t => (t ^ 2 + 1) * (1 - cutoff n t) ^ 2) μ := fun n =>
    hw.mono' ((by fun_prop : Continuous fun t : ℝ => (t ^ 2 + 1) * (1 - cutoff n t) ^ 2)
      |>.aestronglyMeasurable) (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hsq n t))
  have hd : Tendsto d atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (fun t => t ^ 2 + 1)
      (fun n => (hint n).aestronglyMeasurable) hw
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hsq n t))
      (Eventually.of_forall fun t => tendsto_const_nhds.congr'
        ((eventually_cutoff_eq_one t).mono fun n h => by simp [h]))
    simpa using this
  have hdist : ∀ n m, dist (y n) (y m) ^ 2 ≤ 2 * d n + 2 * d m := by
    intro n m
    rw [dist_eq_norm]
    show ‖hH.fc (pCut n) x - hH.fc (pCut m) x‖ ^ 2 ≤ _
    rw [← _root_.sub_apply, ← hH.fc_sub, norm_fc_apply_sq]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint n).const_mul _)
      ((hint m).const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity)
      (((hint n).const_mul _).add ((hint m).const_mul _)) (Eventually.of_forall fun t => ?_)
    change ‖pCut n t - pCut m t‖ ^ 2 ≤ _
    rw [pCut_apply, pCut_apply, ← mul_sub, norm_mul, mul_pow, norm_ofReal_add_I_sq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : (cutoff n t - cutoff m t) ^ 2 ≤
        2 * (1 - cutoff n t) ^ 2 + 2 * (1 - cutoff m t) ^ 2 := by
      nlinarith [sq_nonneg (cutoff n t + cutoff m t - 2)]
    have hp : (0 : ℝ) ≤ t ^ 2 + 1 := by positivity
    nlinarith
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (hd.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 4))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hdist n N
    have h2 := hN n hn
    have h3 := hN N le_rfl
    have : dist (y n) (y N) ^ 2 < ε ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).mp this
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hrY : hH.rH Y = x := by
    have h1 := (hH.rH.continuous.tendsto Y).comp hY
    have h2 : Tendsto (fun n => hH.rH (y n)) atTop (𝓝 x) :=
      (hH.tendsto_fc_cutoff x).congr fun n => (hH.rH_fc_pCut n x).symm
    exact tendsto_nhds_unique h1 h2
  obtain ⟨x', hx', -⟩ := hH.fc_resolvent_spec resolventFun resolventFun_apply Y
  change hH.rH Y = _ at hx'
  rw [← hrY, hx']
  exact x'.2

end IsSelfAdjoint
