/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Density operators on a Hilbert space

Candidate for upstreaming to Mathlib, which has trace only in finite dimensions.

For a positive operator `ρ` on a complex Hilbert space and a Hilbert basis `b`, the trace
`∑ ⟪b i, ρ (b i)⟫` takes values in `[0, ∞]` (`ContinuousLinearMap.traceIn`). It does not
depend on the basis (`ContinuousLinearMap.traceIn_eq`): writing `⟪v, ρ v⟫ = ‖√ρ v‖²` and
expanding both norms with Parseval turns the trace in `b` into a double sum that is symmetric
in the two bases. A **density operator** is a positive operator of trace one
(`ContinuousLinearMap.IsDensityOperator`). We prove

* the **Born rule**: in any Hilbert basis the numbers `⟪b i, ρ (b i)⟫` are probabilities
  (`IsDensityOperator.hasSum_re_inner`);
* **unitary channels** `ρ ↦ U ρ U*` preserve density operators
  (`IsDensityOperator.conj_unitary`), and so do **channels with finitely many Kraus
  operators** `ρ ↦ ∑ Kᵢ ρ Kᵢ*` with `∑ Kᵢ* Kᵢ = 1` (`IsDensityOperator.kraus`), or with
  countably many, the sums converging strongly (`IsDensityOperator.kraus_hasSum`).

## Not yet here

Trace-class operators that are not positive, and the trace as a linear functional.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι κ : Type*}

namespace HilbertBasis

omit [CompleteSpace E] in
/-- Parseval, in `ℝ≥0∞`: `‖x‖² = ∑ |⟪b i, x⟫|²`. -/
theorem ofReal_norm_sq_eq_tsum (b : HilbertBasis ι ℂ E) (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  have e : ∀ i, Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun i => by
    rw [← inner_conj_symm, Complex.reCLM_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [e, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K] at h
  have h' : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    convert h using 1
    exact_mod_cast (Complex.ofReal_re _).symm
  rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h'.summable]

/-- The image of a Hilbert basis under a linear isometric equivalence. -/
protected noncomputable def map (b : HilbertBasis ι ℂ E) (e : E ≃ₗᵢ[ℂ] E) : HilbertBasis ι ℂ E :=
  ⟨e.symm.trans b.repr⟩

omit [CompleteSpace E] in
@[simp] theorem map_apply (b : HilbertBasis ι ℂ E) (e : E ≃ₗᵢ[ℂ] E) (i : ι) :
    b.map e i = e (b i) := by
  classical
  rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]
  rfl

end HilbertBasis

namespace ContinuousLinearMap

/-- The trace of an operator in a Hilbert basis, `∑ ⟪b i, ρ (b i)⟫`, as an element of `[0, ∞]`
(meaningful for positive `ρ`). -/
noncomputable def traceIn (b : HilbertBasis ι ℂ E) (ρ : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (⟪b i, ρ (b i)⟫_ℂ).re

/-- For positive `ρ`, `re ⟪v, ρ v⟫ = ‖√ρ v‖²`. -/
theorem re_inner_eq_norm_sqrt_sq {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (v : E) :
    (⟪v, ρ v⟫_ℂ).re = ‖CFC.sqrt ρ v‖ ^ 2 := by
  set s := CFC.sqrt ρ
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have e : ρ v = s (s v) := by
    rw [← CFC.sqrt_mul_sqrt_self ρ hρ]; rfl
  rw [e, ← adjoint_inner_left, hs]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (s v)

/-- **The trace of a positive operator does not depend on the Hilbert basis.** -/
theorem traceIn_eq {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (b : HilbertBasis ι ℂ E)
    (f : HilbertBasis κ ℂ E) : traceIn b ρ = traceIn f ρ := by
  set s := CFC.sqrt ρ
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have hsym : ∀ u v : E, ‖⟪u, s v⟫_ℂ‖ = ‖⟪v, s u⟫_ℂ‖ := fun u v => by
    rw [← adjoint_inner_left, hs, ← inner_conj_symm, RCLike.norm_conj]
  simp only [traceIn, re_inner_eq_norm_sqrt_sq hρ]
  rw [tsum_congr fun i => f.ofReal_norm_sq_eq_tsum (s (b i)),
    tsum_congr fun j => b.ofReal_norm_sq_eq_tsum (s (f j))]
  rw [tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  rw [hsym]

variable (E) in
/-- A chosen Hilbert basis of `E`. -/
noncomputable def someHilbertBasis : HilbertBasis (exists_hilbertBasis ℂ E).choose ℂ E :=
  (exists_hilbertBasis ℂ E).choose_spec.choose

/-- The trace of a positive operator, in `[0, ∞]`. -/
noncomputable def traceENN (ρ : E →L[ℂ] E) : ℝ≥0∞ := traceIn (someHilbertBasis E) ρ

/-- The trace can be computed in any Hilbert basis. -/
theorem traceENN_eq_traceIn {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (b : HilbertBasis ι ℂ E) :
    traceENN ρ = traceIn b ρ :=
  traceIn_eq hρ _ b

/-- A **density operator** on a Hilbert space: positive, with trace one. -/
def IsDensityOperator (ρ : E →L[ℂ] E) : Prop := 0 ≤ ρ ∧ traceENN ρ = 1

/-- **Born rule** for a density operator: in any Hilbert basis, the probabilities
`⟪b i, ρ (b i)⟫` are nonnegative and sum to one. -/
theorem IsDensityOperator.hasSum_re_inner {ρ : E →L[ℂ] E} (h : IsDensityOperator ρ)
    (b : HilbertBasis ι ℂ E) :
    (∀ i, 0 ≤ (⟪b i, ρ (b i)⟫_ℂ).re) ∧ HasSum (fun i => (⟪b i, ρ (b i)⟫_ℂ).re) 1 := by
  have hnn : ∀ i, 0 ≤ (⟪b i, ρ (b i)⟫_ℂ).re := fun i => by
    rw [re_inner_eq_norm_sqrt_sq h.1]; positivity
  refine ⟨hnn, ?_⟩
  have h1 : ∑' i, ENNReal.ofReal (⟪b i, ρ (b i)⟫_ℂ).re = 1 :=
    (traceENN_eq_traceIn h.1 b).symm.trans h.2
  have hs := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (⟪b i, ρ (b i)⟫_ℂ).re)
    (by rw [h1]; exact ENNReal.one_ne_top)
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  convert hs.hasSum using 1
  rw [← ENNReal.toReal_one, ← h1, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hnn _)]

/-- **Unitary channels** preserve density operators: `ρ ↦ U ρ U*`. -/
theorem IsDensityOperator.conj_unitary {ρ : E →L[ℂ] E} (h : IsDensityOperator ρ)
    {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) : IsDensityOperator (U * ρ * star U) := by
  have hpos : 0 ≤ U * ρ * star U := star_right_conjugate_nonneg h.1 U
  refine ⟨hpos, ?_⟩
  set e := Unitary.linearIsometryEquiv (⟨star U, Unitary.star_mem hU⟩ : unitary (E →L[ℂ] E))
  set b := someHilbertBasis E
  rw [traceENN_eq_traceIn hpos b, ← h.2, traceENN_eq_traceIn h.1 (b.map e)]
  refine tsum_congr fun i => ?_
  rw [HilbertBasis.map_apply]
  congr 2
  change ⟪b i, U (ρ (star U (b i)))⟫_ℂ = ⟪star U (b i), ρ (star U (b i))⟫_ℂ
  rw [star_eq_adjoint, ← adjoint_inner_left]

/-- `tr (K ρ K*) = ∑ ‖K √ρ (b l)‖²`. -/
theorem traceIn_conj {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (K : E →L[ℂ] E) (b : HilbertBasis ι ℂ E) :
    traceIn b (K * ρ * star K) = ∑' l, ENNReal.ofReal (‖K (CFC.sqrt ρ (b l))‖ ^ 2) := by
  set s := CFC.sqrt ρ
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have e1 : ∀ j, (⟪b j, (K * ρ * star K) (b j)⟫_ℂ).re = ‖s (adjoint K (b j))‖ ^ 2 := by
    intro j
    rw [← re_inner_eq_norm_sqrt_sq hρ, star_eq_adjoint]
    change (⟪b j, K (ρ (adjoint K (b j)))⟫_ℂ).re = _
    rw [← adjoint_inner_left]
  have e2 : ∀ j l, ‖⟪b l, s (adjoint K (b j))⟫_ℂ‖ = ‖⟪b j, K (s (b l))⟫_ℂ‖ := by
    intro j l
    rw [← adjoint_inner_left s, hs, adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
  simp only [traceIn, e1]
  rw [tsum_congr fun j => b.ofReal_norm_sq_eq_tsum (s (adjoint K (b j))),
    tsum_congr fun l => b.ofReal_norm_sq_eq_tsum (K (s (b l))), tsum_comm]
  refine tsum_congr fun l => tsum_congr fun j => ?_
  rw [e2]

/-- **Channels with finitely many Kraus operators** preserve density operators: if
`∑ Kᵢ* Kᵢ = 1`, then `∑ Kᵢ ρ Kᵢ*` is a density operator. -/
theorem IsDensityOperator.kraus {ρ : E →L[ℂ] E} (h : IsDensityOperator ρ) {n : Type*}
    [Fintype n] (K : n → E →L[ℂ] E) (hK : ∑ i, star (K i) * K i = 1) :
    IsDensityOperator (∑ i, K i * ρ * star (K i)) := by
  have hpos : 0 ≤ ∑ i, K i * ρ * star (K i) :=
    Finset.sum_nonneg fun i _ => star_right_conjugate_nonneg h.1 _
  refine ⟨hpos, ?_⟩
  set b := someHilbertBasis E
  set s := CFC.sqrt ρ
  have hnn : ∀ i j, 0 ≤ (⟪b j, (K i * ρ * star (K i)) (b j)⟫_ℂ).re := fun i j => by
    rw [re_inner_eq_norm_sqrt_sq (star_right_conjugate_nonneg h.1 _)]; positivity
  have hadd : traceIn b (∑ i, K i * ρ * star (K i)) =
      ∑' i, traceIn b (K i * ρ * star (K i)) := by
    simp only [traceIn]
    rw [tsum_comm]
    refine tsum_congr fun j => ?_
    rw [sum_apply, inner_sum, Complex.re_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i j, tsum_fintype]
  have hsum : ∀ v : E, ∑ i, ‖K i v‖ ^ 2 = ‖v‖ ^ 2 := fun v => by
    have e := congrArg (fun F : E →L[ℂ] E => (⟪v, F v⟫_ℂ).re) hK
    simp only [sum_apply, inner_sum, Complex.re_sum, one_apply_eq_self] at e
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans e
    rw [star_eq_adjoint]
    change _ = (⟪v, adjoint (K i) (K i v)⟫_ℂ).re
    rw [adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [traceENN, hadd, ← h.2, traceENN, traceIn_eq h.1 _ b]
  simp_rw [traceIn_conj h.1 _ b]
  rw [tsum_comm]
  simp only [traceIn, re_inner_eq_norm_sqrt_sq h.1]
  refine tsum_congr fun l => ?_
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, hsum]

omit [CompleteSpace E] in
/-- Inner products pass through sums. -/
theorem hasSum_inner_of_hasSum {f : ι → E} {a : E} (hf : HasSum f a) (x y : E) :
    HasSum (fun i => ⟪f i, y⟫_ℂ) ⟪a, y⟫_ℂ ∧ HasSum (fun i => ⟪x, f i⟫_ℂ) ⟪x, a⟫_ℂ := by
  constructor
  · have := Tendsto.inner (𝕜 := ℂ) hf (tendsto_const_nhds (x := y))
    simpa [HasSum, sum_inner] using this
  · have := Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x)) hf
    simpa [HasSum, inner_sum] using this

/-- **Channels with countably many Kraus operators** preserve density operators: if
`∑ ‖Kᵢ v‖² = ‖v‖²` for all `v` and `σ v = ∑ Kᵢ ρ Kᵢ* v` for all `v`, then `σ` is a density
operator whenever `ρ` is. -/
theorem IsDensityOperator.kraus_hasSum {ρ : E →L[ℂ] E} (h : IsDensityOperator ρ)
    (K : ι → E →L[ℂ] E) (hK : ∀ v, HasSum (fun i => ‖K i v‖ ^ 2) (‖v‖ ^ 2))
    {σ : E →L[ℂ] E} (hσ : ∀ v, HasSum (fun i => (K i * ρ * star (K i)) v) (σ v)) :
    IsDensityOperator σ := by
  set A := fun i => K i * ρ * star (K i)
  have hA : ∀ i, 0 ≤ A i := fun i => star_right_conjugate_nonneg h.1 _
  have hApos : ∀ i, (A i).IsPositive := fun i => nonneg_iff_isPositive.mp (hA i)
  have hpos : 0 ≤ σ := by
    rw [nonneg_iff_isPositive]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have h1 := (hasSum_inner_of_hasSum (hσ x) x y).1
      have h2 := (hasSum_inner_of_hasSum (hσ y) x y).2
      refine h1.unique ?_
      convert h2 using 1
      funext i
      exact (hApos i).1 x y
    · have h1 := (hasSum_inner_of_hasSum (hσ x) x x).1
      have h2 := h1.mapL Complex.reCLM
      exact h2.nonneg fun i => (hApos i).2 x
  refine ⟨hpos, ?_⟩
  set b := someHilbertBasis E
  have hnn : ∀ i j, 0 ≤ (⟪b j, A i (b j)⟫_ℂ).re := fun i j => by
    rw [re_inner_eq_norm_sqrt_sq (hA i)]; positivity
  have hadd : traceIn b σ = ∑' i, traceIn b (A i) := by
    simp only [traceIn]
    rw [tsum_comm]
    refine tsum_congr fun j => ?_
    have h1 := ((hasSum_inner_of_hasSum (hσ (b j)) (b j) (b j)).2).mapL Complex.reCLM
    simp only [Complex.reCLM_apply] at h1
    rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => hnn i j) h1.summable]
  rw [traceENN, hadd, ← h.2, traceENN, traceIn_eq h.1 _ b]
  simp_rw [A, traceIn_conj h.1 _ b]
  rw [tsum_comm]
  simp only [traceIn, re_inner_eq_norm_sqrt_sq h.1]
  refine tsum_congr fun l => ?_
  rw [← (hK _).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hK _).summable]

end ContinuousLinearMap
