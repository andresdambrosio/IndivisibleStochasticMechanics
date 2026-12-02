/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.Stone

/-!
# Self-adjoint operators with pure point spectrum

Candidate for upstreaming to Mathlib.

Given a Hilbert basis `(bᵢ)` and real numbers `λᵢ`, we build the self-adjoint operator `Λ`
with `Λ bᵢ = λᵢ bᵢ` without computing an unbounded adjoint by hand: the diagonal unitaries
`e^{-i t Λ} bᵢ = e^{-i t λᵢ} bᵢ` (`HilbertBasis.diagOp`, conjugating multiplication by a
unimodular sequence on `ℓ²`, `lp.mulUnimodular`) form a strongly continuous unitary group
(`HilbertBasis.diagGroup`), and Stone's theorem (converse half,
`StronglyContSemigroup.exists_isSelfAdjoint_of_unitary`) gives its self-adjoint generator.
Each `bᵢ` is in its domain with `Λ bᵢ = λᵢ bᵢ` (`HilbertBasis.exists_isSelfAdjoint_diag`).

Strong continuity is dominated convergence for the series `∑ |e^{-i t λᵢ} - 1|² |xᵢ|²`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal lp
open Filter Topology

namespace lp

variable {ι : Type*}

/-- Pointwise multiplication by a unimodular sequence on `ℓ²`. -/
noncomputable def mulFun (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (f : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => c i * f i, by
    have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp f)
    exact (memℓp_gen_iff (by norm_num)).mpr (by simpa [norm_mul, hc] using h)⟩

@[simp] theorem mulFun_apply (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (f : ℓ²(ι, ℂ)) (i : ι) :
    mulFun c hc f i = c i * f i := rfl

theorem norm_mulFun (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (f : ℓ²(ι, ℂ)) :
    ‖mulFun c hc f‖ = ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (mulFun c hc f)
  have h2 := lp.norm_rpow_eq_tsum hp f
  simp only [mulFun_apply, norm_mul, hc, one_mul] at h1
  rw [← h2] at h1
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp h1

theorem star_unimodular {c : ι → ℂ} (hc : ∀ i, ‖c i‖ = 1) (i : ι) : ‖star c i‖ = 1 := by
  simp [hc]

/-- Multiplication by a unimodular sequence, as a linear isometry equivalence of `ℓ²`. -/
noncomputable def mulUnimodular (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ) where
  toFun := mulFun c hc
  invFun := mulFun (star c) (star_unimodular hc)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' a f := by ext i; simp; ring
  left_inv f := by
    ext i
    simp only [mulFun_apply, ← mul_assoc]
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', hc]; simp
  right_inv f := by
    ext i
    simp only [mulFun_apply, ← mul_assoc]
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', hc]; simp
  norm_map' f := norm_mulFun c hc f

@[simp] theorem mulUnimodular_apply (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (f : ℓ²(ι, ℂ)) (i : ι) :
    mulUnimodular c hc f i = c i * f i := rfl

end lp

namespace HilbertBasis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The diagonal unitary `b i ↦ c i • b i` for a unimodular `c`. -/
noncomputable def diagIso (b : HilbertBasis ι ℂ E) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    E ≃ₗᵢ[ℂ] E :=
  b.repr.trans ((lp.mulUnimodular c hc).trans b.repr.symm)

theorem repr_diagIso (b : HilbertBasis ι ℂ E) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (x : E) (i : ι) :
    b.repr (b.diagIso c hc x) i = c i * b.repr x i := by
  simp [diagIso]

theorem diagIso_apply_self (b : HilbertBasis ι ℂ E) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) (i : ι) :
    b.diagIso c hc (b i) = c i • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [repr_diagIso, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self,
    lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

end HilbertBasis

namespace HilbertBasis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The phases `e^{-i t λᵢ}`. -/
noncomputable def phase (lam : ι → ℝ) (t : ℝ) (i : ι) : ℂ :=
  Complex.exp (((-(t * lam i) : ℝ) : ℂ) * Complex.I)

theorem norm_phase (lam : ι → ℝ) (t : ℝ) (i : ι) : ‖phase lam t i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_zero (lam : ι → ℝ) (i : ι) : phase lam 0 i = 1 := by simp [phase]

theorem phase_add (lam : ι → ℝ) (s t : ℝ) (i : ι) :
    phase lam (s + t) i = phase lam s i * phase lam t i := by
  rw [phase, phase, phase, ← Complex.exp_add]; congr 1; push_cast; ring

/-- The operators `U t = e^{-i t Λ}` with `Λ bᵢ = λᵢ bᵢ`. -/
noncomputable def diagOp (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (t : ℝ) : E →L[ℂ] E :=
  (b.diagIso (phase lam t) (norm_phase lam t) : E →L[ℂ] E)

theorem repr_diagOp (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (t : ℝ) (x : E) (i : ι) :
    b.repr (b.diagOp lam t x) i = phase lam t i * b.repr x i :=
  b.repr_diagIso _ _ x i

theorem diagOp_apply_self (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (t : ℝ) (i : ι) :
    b.diagOp lam t (b i) = phase lam t i • b i :=
  b.diagIso_apply_self _ _ i

theorem diagOp_mem_unitary [CompleteSpace E] (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (t : ℝ) :
    b.diagOp lam t ∈ unitary (E →L[ℂ] E) :=
  (Unitary.linearIsometryEquiv.symm (b.diagIso (phase lam t) (norm_phase lam t))).2

theorem diagOp_zero (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) : b.diagOp lam 0 = 1 := by
  ext x
  apply b.repr.injective
  ext i
  rw [repr_diagOp, phase_zero, one_mul]; rfl

theorem diagOp_add (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (s t : ℝ) :
    b.diagOp lam (s + t) = b.diagOp lam s * b.diagOp lam t := by
  ext x
  apply b.repr.injective
  ext i
  change _ = b.repr (b.diagOp lam s (b.diagOp lam t x)) i
  rw [repr_diagOp, repr_diagOp, repr_diagOp, phase_add, mul_assoc]

theorem tendsto_diagOp (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (x : E) :
    Tendsto (fun t : ℝ≥0 => b.diagOp lam t x) (𝓝 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set r := b.repr x
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have key : ∀ t : ℝ, ‖b.diagOp lam t x - x‖ =
      Real.sqrt (∑' i, ‖(phase lam t i - 1) * r i‖ ^ (2 : ℝ)) := by
    intro t
    rw [← b.repr.norm_map, ← Real.sqrt_sq (norm_nonneg (b.repr _)), ← Real.rpow_two,
      ← ENNReal.toReal_ofNat, lp.norm_rpow_eq_tsum hp]
    congr 1
    refine tsum_congr fun i => ?_
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_diagOp, sub_mul, one_mul]
  simp_rw [key]
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  have hs : Summable fun i => ‖r i‖ ^ (2 : ℝ) := by
    simpa using (memℓp_gen_iff (p := 2) hp).mp (lp.memℓp r)
  have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0 : ℝ≥0))
    (f := fun (t : ℝ≥0) i => ‖(phase lam t i - 1) * r i‖ ^ (2 : ℝ)) (g := fun _ => (0 : ℝ))
    (bound := fun i => 4 * ‖r i‖ ^ (2 : ℝ)) (hs.mul_left 4) (fun i => ?_)
    (Eventually.of_forall fun t i => ?_)
  · simpa using this
  · have hc : Continuous fun t : ℝ≥0 => ‖(phase lam t i - 1) * r i‖ ^ (2 : ℝ) := by
      unfold phase; fun_prop
    simpa [phase] using hc.tendsto 0
  · have h2 : ‖phase lam t i - 1‖ ≤ 2 := by
      calc ‖phase lam t i - 1‖ ≤ ‖phase lam t i‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_phase, norm_one]; norm_num
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Real.mul_rpow (norm_nonneg _)
      (norm_nonneg _)]
    gcongr
    calc ‖phase lam t i - 1‖ ^ (2 : ℝ) ≤ 2 ^ (2 : ℝ) := by gcongr
      _ = 4 := by norm_num

/-- The strongly continuous unitary group `t ↦ e^{-i t Λ}`, `Λ bᵢ = λᵢ bᵢ`. -/
noncomputable def diagGroup (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) :
    StronglyContSemigroup ℂ E where
  toFun t := b.diagOp lam t
  map_zero' := by simpa using b.diagOp_zero lam
  map_add' s t := by simpa using b.diagOp_add lam s t
  tendsto_zero' := b.tendsto_diagOp lam

theorem diagGroup_apply (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (t : ℝ≥0) :
    b.diagGroup lam t = b.diagOp lam t := rfl


theorem diagGroup_mem_unitary [CompleteSpace E] (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (t : ℝ≥0) : b.diagGroup lam t ∈ unitary (E →L[ℂ] E) :=
  b.diagOp_mem_unitary lam t

/-- The derivative of the phase at `0` from the right. -/
theorem tendsto_phase_quot (lam : ι → ℝ) (i : ι) :
    Tendsto (fun h : ℝ≥0 => ((h : ℝ) : ℂ)⁻¹ * (phase lam h i - 1)) (𝓝[>] 0)
      (𝓝 (-Complex.I * lam i)) := by
  have hd : HasDerivAt (fun s : ℝ => phase lam s i) (-Complex.I * lam i) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (((-(s * lam i) : ℝ) : ℂ) * Complex.I))
        (-(lam i : ℂ) * Complex.I) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (lam i)).neg.ofReal_comp.mul_const Complex.I
      simpa using this
    have := h1.cexp
    simpa [phase, mul_comm] using this
  have hs := hd.tendsto_slope_zero
  have hc : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (show (0 : ℝ) < h from hh).ne'
  refine (hs.comp hc).congr fun h => ?_
  simp only [Function.comp, zero_add, phase_zero, Complex.real_smul, Complex.ofReal_inv]

/-- `bᵢ` is in the domain of the generator of `e^{-i t Λ}`, which maps it to `-i λᵢ bᵢ`. -/
theorem mem_generator_diagGroup (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (i : ι) :
    ∃ hi : b i ∈ (b.diagGroup lam).generator.domain,
      (b.diagGroup lam).generator ⟨b i, hi⟩ = (-Complex.I * lam i) • b i := by
  refine (b.diagGroup lam).mem_domain_of_tendsto ?_
  refine ((tendsto_phase_quot lam i).smul_const (b i)).congr fun h => ?_
  simp only [StronglyContSemigroup.quot, diagGroup_apply, diagOp_apply_self]
  rw [mul_smul, sub_smul, one_smul]
  rfl

/-- **A self-adjoint operator with pure point spectrum.** For a Hilbert basis `b` and real
`λᵢ` there is a self-adjoint `Λ` with `Λ bᵢ = λᵢ bᵢ` whose unitary group is `e^{-i t Λ}`. -/
theorem exists_isSelfAdjoint_diag [CompleteSpace E] (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) :
    ∃ H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧ (b.diagGroup lam).generator = (-Complex.I) • H ∧
      ∀ i, ∃ hi : b i ∈ H.domain, H ⟨b i, hi⟩ = (lam i : ℂ) • b i := by
  obtain ⟨H, hH, hgen⟩ := StronglyContSemigroup.exists_isSelfAdjoint_of_unitary _
    (b.diagGroup_mem_unitary lam)
  refine ⟨H, hH, hgen, fun i => ?_⟩
  obtain ⟨hi, he⟩ := b.mem_generator_diagGroup lam i
  have hi' : b i ∈ H.domain := by
    have : (b.diagGroup lam).generator.domain = H.domain := by rw [hgen]; rfl
    rw [← this]; exact hi
  refine ⟨hi', ?_⟩
  have key : (b.diagGroup lam).generator ⟨b i, hi⟩ = (-Complex.I) • H ⟨b i, hi'⟩ := by
    have : ∀ (B : E →ₗ.[ℂ] E), B = (-Complex.I) • H → ∀ (h : b i ∈ B.domain),
        B ⟨b i, h⟩ = (-Complex.I) • H ⟨b i, hi'⟩ := by
      rintro B rfl h; rfl
    exact this _ hgen hi
  rw [key, mul_smul] at he
  exact smul_right_injective E (neg_ne_zero.mpr Complex.I_ne_zero) he

end HilbertBasis

namespace HilbertBasis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →ₗ.[ℂ] E} (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)

omit [CompleteSpace E] in
/-- Finite combinations of eigenvectors are in the domain, and `H` acts diagonally on them. -/
theorem exists_mem_domain_sum (hb : ∀ i, ∃ hi : b i ∈ H.domain, H ⟨b i, hi⟩ = (lam i : ℂ) • b i)
    (c : ι → ℂ) (s : Finset ι) :
    ∃ h : ∑ i ∈ s, c i • b i ∈ H.domain,
      H ⟨∑ i ∈ s, c i • b i, h⟩ = ∑ i ∈ s, (c i * lam i) • b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have e : (⟨∑ i ∈ (∅ : Finset ι), c i • b i, by simp⟩ : H.domain) =
        0 := Subtype.ext (by simp)
    rw [e, LinearPMap.map_zero, Finset.sum_empty]
  | insert a s ha ih =>
    obtain ⟨hs, hHs⟩ := ih
    obtain ⟨hba, hHa⟩ := hb a
    have hmem : ∑ i ∈ insert a s, c i • b i ∈ H.domain := by
      rw [Finset.sum_insert ha]; exact add_mem (Submodule.smul_mem _ _ hba) hs
    refine ⟨hmem, ?_⟩
    have e : (⟨∑ i ∈ insert a s, c i • b i, hmem⟩ : H.domain) =
        c a • ⟨b a, hba⟩ + ⟨∑ i ∈ s, c i • b i, hs⟩ :=
      Subtype.ext (by simp [Finset.sum_insert ha])
    rw [e, LinearPMap.map_add, LinearPMap.map_smul, hHa, hHs, Finset.sum_insert ha, smul_smul]

/-- **The span of an eigenbasis is a core**: for `x` in the domain of a self-adjoint `H` with a
Hilbert basis of eigenvectors, the finite truncations `∑_{i ∈ s} ⟪bᵢ, x⟫ bᵢ` converge to `x`
and their images `∑_{i ∈ s} λᵢ ⟪bᵢ, x⟫ bᵢ` converge to `H x`. -/
theorem hasSum_eigen (hH : IsSelfAdjoint H)
    (hb : ∀ i, ∃ hi : b i ∈ H.domain, H ⟨b i, hi⟩ = (lam i : ℂ) • b i) (x : H.domain) :
    HasSum (fun i => ⟪b i, (x : E)⟫_ℂ • b i) x ∧
      HasSum (fun i => (⟪b i, (x : E)⟫_ℂ * lam i) • b i) (H x) := by
  refine ⟨by simpa [b.repr_apply_apply] using b.hasSum_repr (x : E), ?_⟩
  convert b.hasSum_repr (H x) using 2 with i
  obtain ⟨hi, hHi⟩ := hb i
  rw [b.repr_apply_apply, ← hH.inner_map_eq ⟨b i, hi⟩ x, hHi, inner_smul_left,
    Complex.conj_ofReal, mul_comm]

end HilbertBasis
