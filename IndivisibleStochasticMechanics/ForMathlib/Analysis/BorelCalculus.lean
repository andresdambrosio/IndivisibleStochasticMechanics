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

The functions here are real-valued; complex `φ` is `Re φ + i Im φ`.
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

/-- `μₓ(ℝ) = ‖x‖²`: the spectral measure of a unit vector is a probability measure. -/
theorem spectralMeasure_univ (hH : IsSelfAdjoint H) (x : E) :
    (hH.spectralMeasure x).real Set.univ = ‖x‖ ^ 2 := by
  choose g hg01 hg1 using exists_cutoff
  have hT : ∀ n, ‖hH.fc (ofRealC₀ (g n))‖ ≤ 1 := fun n =>
    (hH.norm_fc_le _).trans (ZeroAtInftyContinuousMap.norm_le_of_forall zero_le_one fun t => by
      rw [ofRealC₀_apply, Complex.norm_real, Real.norm_of_nonneg (hg01 n t).1]
      exact (hg01 n t).2)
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
  have hstrong := tendsto_of_denseRange hT hH.denseRange_rH hconv x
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
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |t|
      filter_upwards [eventually_ge_atTop N] with n hn
      refine (hg1 n t ?_).symm
      have : |t| ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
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
