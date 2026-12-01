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

## Trace class

We take as **trace-class operators** the complex span of the positive operators with finite
trace (`ContinuousLinearMap.traceClass`). For these the diagonal sum `∑ ⟪b i, T (b i)⟫`
converges in every Hilbert basis to a value that does not depend on the basis
(`ContinuousLinearMap.hasSum_trace`), which gives the trace as a linear functional
(`ContinuousLinearMap.traceLM`). Density operators are trace class with trace one.

## Polar decomposition and the usual definition

`|T| = √(T* T)` (`ContinuousLinearMap.absOp`) satisfies `‖|T| x‖ = ‖T x‖`, so `|T| x ↦ T x`
extends to an isometry on the closure of the range of `|T|`; composed with the orthogonal
projection it gives the partial isometry `V` (`ContinuousLinearMap.polarV`) with `T = V |T|`
and `V* T = |T|`. With it we prove that our trace class is the usual one
(`ContinuousLinearMap.mem_traceClass_iff`): `T` is trace class iff `tr |T| < ∞`. One direction
writes `T = (√|T| V*)* √|T|` and polarizes; the other bounds `∑ |⟪eᵢ, V* T eᵢ⟫|` by
Cauchy–Schwarz.

## Trace norm

`‖T‖₁ = tr |T|` (`ContinuousLinearMap.traceNorm`). The key bound is
`∑ |⟪eᵢ, W S eᵢ⟫| ≤ tr |S|` for every contraction `W`
(`ContinuousLinearMap.tsum_norm_inner_le_traceENN_absOp`); with `W = V*` for `S + T` it gives
the triangle inequality (`traceNorm_add_le`), and with `W = 1` the bound `|tr T| ≤ ‖T‖₁`
(`norm_trace_le`). The trace norm is also homogeneous (`traceNorm_smul`) and vanishes only
at `0` (`eq_zero_of_traceNorm_eq_zero`).

Trace-class operators form a left ideal, with `‖A T‖₁ ≤ ‖A‖ ‖T‖₁`
(`ContinuousLinearMap.mul_mem_traceClass`), so `|tr (A T)| ≤ ‖A‖ ‖T‖₁`
(`norm_trace_mul_le`); for a density operator, the **expectation value** `tr (A ρ)` satisfies
`|tr (A ρ)| ≤ ‖A‖` (`IsDensityOperator.norm_trace_mul_le`).

The trace class is **complete** in the trace norm (`ContinuousLinearMap.exists_tendsto_traceNorm`),
using `‖T‖ ≤ ‖T‖₁` and the lower semicontinuity of `tr |·|`. Finite-rank operators are dense in
it (`ContinuousLinearMap.exists_finiteRank_traceENN_absOp_sub_le`), and its **dual is `B(H)`**:
every bounded linear functional on the trace class is `T ↦ tr (A T)` for a unique bounded `A`,
with the same norm (`ContinuousLinearMap.exists_eq_trace_mul`,
`ContinuousLinearMap.norm_le_of_norm_trace_mul_le`, `ContinuousLinearMap.eq_of_trace_mul_eq`).
-/

@[expose] public section

open scoped InnerProductSpace ENNReal
open Filter Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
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

/-- For a positive operator with finite trace, the diagonal entries in any Hilbert basis
sum to its trace. -/
theorem hasSum_inner_of_nonneg {P : E →L[ℂ] E} (hP : 0 ≤ P) (hfin : traceENN P ≠ ∞)
    {ι : Type*} (b : HilbertBasis ι ℂ E) :
    HasSum (fun i => ⟪b i, P (b i)⟫_ℂ) ((traceENN P).toReal : ℂ) := by
  have hnn : ∀ i, 0 ≤ (⟪b i, P (b i)⟫_ℂ).re := fun i => by
    rw [re_inner_eq_norm_sqrt_sq hP]; positivity
  have hreal : ∀ i, ⟪b i, P (b i)⟫_ℂ = ((⟪b i, P (b i)⟫_ℂ).re : ℂ) := fun i => by
    have hsa : IsSelfAdjoint P := hP.isSelfAdjoint
    have := (nonneg_iff_isPositive.mp hP).1 (b i) (b i)
    refine Complex.ext rfl ?_
    simp only [Complex.ofReal_im]
    have h2 : ⟪b i, P (b i)⟫_ℂ = starRingEnd ℂ ⟪b i, P (b i)⟫_ℂ := by
      rw [inner_conj_symm]; exact this.symm
    have := congrArg Complex.im h2
    simp only [Complex.conj_im] at this
    linarith
  have h1 : ∑' i, ENNReal.ofReal (⟪b i, P (b i)⟫_ℂ).re = traceENN P :=
    (traceENN_eq_traceIn hP b).symm
  have hs := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (⟪b i, P (b i)⟫_ℂ).re)
    (by rw [h1]; exact hfin)
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  have hr : HasSum (fun i => (⟪b i, P (b i)⟫_ℂ).re) (traceENN P).toReal := by
    convert hs.hasSum using 1
    rw [← h1, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hnn _)]
  have hc := hr.mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply] at hc
  convert hc using 1
  funext i
  exact hreal i

variable (E) in
/-- **Trace-class operators**: the span of the positive operators with finite trace. -/
def traceClass : Submodule ℂ (E →L[ℂ] E) :=
  Submodule.span ℂ {P | 0 ≤ P ∧ traceENN P ≠ ∞}

/-- For a trace-class operator the diagonal sum converges in every Hilbert basis, to a value
that does not depend on the basis. -/
theorem exists_hasSum_inner {T : E →L[ℂ] E} (hT : T ∈ traceClass E) :
    ∃ t : ℂ, ∀ (ι : Type u) (b : HilbertBasis ι ℂ E), HasSum (fun i => ⟪b i, T (b i)⟫_ℂ) t := by
  induction hT using Submodule.span_induction with
  | mem P hP => exact ⟨_, fun ι b => hasSum_inner_of_nonneg hP.1 hP.2 b⟩
  | zero => exact ⟨0, fun ι b => by simp⟩
  | add S T _ _ hS hT =>
    obtain ⟨s, hs⟩ := hS; obtain ⟨t, ht⟩ := hT
    exact ⟨s + t, fun ι b => by simpa [inner_add_right] using (hs ι b).add (ht ι b)⟩
  | smul c T _ hT =>
    obtain ⟨t, ht⟩ := hT
    exact ⟨c * t, fun ι b => by simpa [inner_smul_right] using (ht ι b).mul_left c⟩

/-- The **trace** of an operator, `∑ ⟪b i, T (b i)⟫` in a chosen Hilbert basis; meaningful for
trace-class `T`. -/
noncomputable def trace (T : E →L[ℂ] E) : ℂ :=
  ∑' i, ⟪someHilbertBasis E i, T (someHilbertBasis E i)⟫_ℂ

/-- The trace of a trace-class operator can be computed in any Hilbert basis. -/
theorem hasSum_trace {T : E →L[ℂ] E} (hT : T ∈ traceClass E) {ι : Type u}
    (b : HilbertBasis ι ℂ E) : HasSum (fun i => ⟪b i, T (b i)⟫_ℂ) (trace T) := by
  obtain ⟨t, ht⟩ := exists_hasSum_inner hT
  rw [trace, (ht _ (someHilbertBasis E)).tsum_eq]
  exact ht ι b

/-- The trace as a **linear functional** on trace-class operators. -/
noncomputable def traceLM : traceClass E →ₗ[ℂ] ℂ where
  toFun T := trace (T : E →L[ℂ] E)
  map_add' S T := by
    have h := (hasSum_trace S.2 (someHilbertBasis E)).add (hasSum_trace T.2 (someHilbertBasis E))
    refine (hasSum_trace (S + T).2 (someHilbertBasis E)).unique ?_
    simpa [inner_add_right] using h
  map_smul' c T := by
    have h := (hasSum_trace T.2 (someHilbertBasis E)).mul_left c
    refine (hasSum_trace (c • T).2 (someHilbertBasis E)).unique ?_
    simpa [inner_smul_right] using h

/-- Density operators are trace class, with trace one. -/
theorem IsDensityOperator.mem_traceClass {ρ : E →L[ℂ] E} (h : IsDensityOperator ρ) :
    ρ ∈ traceClass E ∧ trace ρ = 1 := by
  have hm : ρ ∈ traceClass E := Submodule.subset_span ⟨h.1, by rw [h.2]; exact ENNReal.one_ne_top⟩
  refine ⟨hm, ?_⟩
  have := (hasSum_trace hm (someHilbertBasis E)).unique
    (hasSum_inner_of_nonneg h.1 (by rw [h.2]; exact ENNReal.one_ne_top) _)
  rw [this, h.2]; simp

/-- The absolute value `|T| = √(T* T)`. -/
noncomputable def absOp (T : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt (star T * T)

theorem absOp_nonneg (T : E →L[ℂ] E) : 0 ≤ absOp T := CFC.sqrt_nonneg _

theorem norm_absOp_apply (T : E →L[ℂ] E) (x : E) : ‖absOp T x‖ = ‖T x‖ := by
  have h := re_inner_eq_norm_sqrt_sq (star_mul_self_nonneg T) x
  rw [star_eq_adjoint] at h
  change (⟪x, adjoint T (T x)⟫_ℂ).re = _ at h
  rw [adjoint_inner_right] at h
  have h2 : ‖absOp T x‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (T x)]; exact h.symm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- The closure of the range of `|T|`, where the partial isometry of `T` is isometric. -/
noncomputable def absRange (T : E →L[ℂ] E) : Submodule ℂ E :=
  (LinearMap.range (absOp T : E →ₗ[ℂ] E)).topologicalClosure

instance (T : E →L[ℂ] E) : CompleteSpace (absRange T) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- `x ↦ |T| x` into `absRange T`. -/
noncomputable def toAbsRange (T : E →L[ℂ] E) : E →ₗ[ℂ] absRange T :=
  LinearMap.codRestrict (absRange T) (absOp T : E →ₗ[ℂ] E) fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)

theorem denseRange_toAbsRange (T : E →L[ℂ] E) : DenseRange (toAbsRange T) := by
  have : Set.range (toAbsRange T) =
      Set.inclusion (Submodule.le_topologicalClosure (LinearMap.range (absOp T : E →ₗ[ℂ] E)))
        '' Set.univ := by
    ext ⟨y, hy⟩
    simp only [Set.mem_range, Set.image_univ, Set.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨⟨absOp T x, LinearMap.mem_range_self _ x⟩, ?_⟩
      rw [← hx]; rfl
    · rintro ⟨⟨z, x, rfl⟩, hz⟩
      refine ⟨x, ?_⟩
      rw [← hz]; rfl
  rw [DenseRange, this, Set.image_univ]
  exact (denseRange_inclusion_iff _).mpr subset_rfl

/-- The isometric part of `T` on `absRange T`: `|T| x ↦ T x`, extended by continuity. -/
noncomputable def polarW (T : E →L[ℂ] E) : absRange T →ₗᵢ[ℂ] E :=
  (T : E →ₗ[ℂ] E).extendOfIsometry (denseRange_toAbsRange T) fun x =>
    (norm_absOp_apply T x).symm

/-- The **partial isometry** of the polar decomposition `T = V |T|`. -/
noncomputable def polarV (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (polarW T).toContinuousLinearMap ∘L (absRange T).orthogonalProjectionOnto

theorem polarV_absOp (T : E →L[ℂ] E) (x : E) : polarV T (absOp T x) = T x := by
  have hm : absOp T x ∈ absRange T :=
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)
  simp only [polarV, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hm⟩ : absRange T)]
  exact LinearMap.extendOfIsometry_eq _ _ _ x

/-- **Polar decomposition** `T = V |T|`. -/
theorem polarV_comp_absOp (T : E →L[ℂ] E) : polarV T ∘L absOp T = T := by
  ext x; exact polarV_absOp T x

theorem norm_polarV_le (T : E →L[ℂ] E) : ‖polarV T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  simp only [polarV, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map, one_mul]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ x

theorem inner_polarV (T : E →L[ℂ] E) (u v : E) :
    ⟪polarV T u, polarV T v⟫_ℂ =
      ⟪((absRange T).orthogonalProjectionOnto u : E),
        (absRange T).orthogonalProjectionOnto v⟫_ℂ := by
  simp only [polarV, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.inner_map_map]
  rfl

/-- `V* T = |T|`. -/
theorem adjoint_polarV_comp (T : E →L[ℂ] E) : adjoint (polarV T) ∘L T = absOp T := by
  ext v
  refine ext_inner_left ℂ fun u => ?_
  have hm : absOp T v ∈ absRange T :=
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ v)
  rw [comp_apply, adjoint_inner_right]
  conv_lhs => rw [← polarV_absOp T v]
  rw [inner_polarV,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hm⟩ : absRange T)]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (⟨_, hm⟩ : absRange T) u

theorem traceIn_star_mul_self {ι : Type*} (b : HilbertBasis ι ℂ E) (C : E →L[ℂ] E) :
    traceIn b (star C * C) = ∑' i, ENNReal.ofReal (‖C (b i)‖ ^ 2) := by
  refine tsum_congr fun i => ?_
  congr 1
  rw [star_eq_adjoint]
  change (⟪b i, adjoint C (C (b i))⟫_ℂ).re = _
  rw [adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- Polarization: `B* A = ¼ ∑ₖ iᵏ (A + iᵏ B)* (A + iᵏ B)`. -/
theorem star_mul_eq_polarization (A B : E →L[ℂ] E) :
    star B * A = (4 : ℂ)⁻¹ • (star (A + B) * (A + B) + Complex.I • (star (A + Complex.I • B) *
      (A + Complex.I • B)) - star (A - B) * (A - B) -
      Complex.I • (star (A - Complex.I • B) * (A - Complex.I • B))) := by
  simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
    sub_mul, mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul, neg_smul, neg_mul,
    smul_mul_assoc, smul_neg, Complex.I_mul_I]
  module

theorem ofReal_sq_le_of_norm_le {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ≤ a + b) : ENNReal.ofReal (c ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) +
      2 * ENNReal.ofReal (b ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

/-- If `tr |T| < ∞` then the `‖C eᵢ‖²` sum is finite for `C = √|T|` and `C = √|T| V*`. -/
theorem tsum_sqrtAbs_ne_top {T : E →L[ℂ] E} (hT : traceENN (absOp T) ≠ ∞) :
    (∑' i, ENNReal.ofReal (‖CFC.sqrt (absOp T) (someHilbertBasis E i)‖ ^ 2)) ≠ ∞ ∧
    (∑' i, ENNReal.ofReal
      (‖CFC.sqrt (absOp T) (star (polarV T) (someHilbertBasis E i))‖ ^ 2)) ≠ ∞ := by
  set b := someHilbertBasis E
  set S := CFC.sqrt (absOp T)
  have hA : ∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2) = traceENN (absOp T) := by
    refine tsum_congr fun i => ?_
    rw [re_inner_eq_norm_sqrt_sq (absOp_nonneg T)]
  refine ⟨hA ▸ hT, ?_⟩
  have hB : ∑' i, ENNReal.ofReal (‖S (star (polarV T) (b i))‖ ^ 2) =
      traceIn b (polarV T * absOp T * star (polarV T)) := by
    refine tsum_congr fun i => ?_
    congr 1
    rw [← re_inner_eq_norm_sqrt_sq (absOp_nonneg T), star_eq_adjoint]
    change (⟪adjoint (polarV T) (b i), absOp T (adjoint (polarV T) (b i))⟫_ℂ).re =
      (⟪b i, polarV T (absOp T (adjoint (polarV T) (b i)))⟫_ℂ).re
    rw [adjoint_inner_left]
  rw [hB, traceIn_conj (absOp_nonneg T)]
  refine ne_top_of_le_ne_top (hA ▸ hT) (tsum_le_tsum fun l => ?_)
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  calc ‖polarV T (S (b l))‖ ≤ ‖polarV T‖ * ‖S (b l)‖ := le_opNorm _ _
    _ ≤ 1 * ‖S (b l)‖ := by gcongr; exact norm_polarV_le T
    _ = _ := one_mul _

/-- **Trace class, one direction**: if `tr |T| < ∞` then `T` is a combination of four positive
operators with finite trace. -/
theorem mem_traceClass_of_traceENN_absOp_ne_top {T : E →L[ℂ] E}
    (hT : traceENN (absOp T) ≠ ∞) : T ∈ traceClass E := by
  set b := someHilbertBasis E
  set S := CFC.sqrt (absOp T)
  set A := S
  set B := S * star (polarV T)
  have hS : star S = S := (CFC.sqrt_nonneg (absOp T)).isSelfAdjoint.star_eq
  have hBA : star B * A = T := by
    simp only [B, A, star_mul, star_star, hS]
    rw [mul_assoc, CFC.sqrt_mul_sqrt_self _ (absOp_nonneg T)]
    exact polarV_comp_absOp T
  obtain ⟨hA, hB⟩ := tsum_sqrtAbs_ne_top hT
  have fin : ∀ C : E →L[ℂ] E, (∀ x, ‖C x‖ ≤ ‖A x‖ + ‖B x‖) →
      star C * C ∈ traceClass E := by
    intro C hC
    refine Submodule.subset_span ⟨star_mul_self_nonneg C, ?_⟩
    change traceIn b (star C * C) ≠ ∞
    rw [traceIn_star_mul_self]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun i =>
      ofReal_sq_le_of_norm_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hC (b i)))
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hA,
      ENNReal.mul_ne_top (by simp) hB⟩
  have hI : ∀ x, ‖(Complex.I • B) x‖ = ‖B x‖ := fun x => by simp [norm_smul]
  rw [← hBA, star_mul_eq_polarization]
  refine Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem ?_ (Submodule.smul_mem _ _ ?_)) ?_)
    (Submodule.smul_mem _ _ ?_))
  · exact fin _ fun x => norm_add_le _ _
  · exact fin _ fun x => (norm_add_le _ _).trans_eq (by rw [← hI x]; rfl)
  · exact fin _ fun x => norm_sub_le _ _
  · exact fin _ fun x => (norm_sub_le _ _).trans_eq (by rw [← hI x]; rfl)

/-- For positive `P` with finite trace and any bounded `W`, `∑ |⟪eᵢ, W P eᵢ⟫| < ∞`. -/
theorem tsum_norm_inner_ne_top_of_nonneg {P : E →L[ℂ] E} (hP : 0 ≤ P) (hfin : traceENN P ≠ ∞)
    (W : E →L[ℂ] E) :
    ∑' i, ENNReal.ofReal ‖⟪someHilbertBasis E i, W (P (someHilbertBasis E i))⟫_ℂ‖ ≠ ∞ := by
  set b := someHilbertBasis E
  set s := CFC.sqrt P
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg P).isSelfAdjoint
  have hss : s * s = P := CFC.sqrt_mul_sqrt_self P hP
  have hA : ∑' i, ENNReal.ofReal (‖s (b i)‖ ^ 2) = traceENN P := by
    refine tsum_congr fun i => ?_
    rw [re_inner_eq_norm_sqrt_sq hP]
  have hB : ∑' i, ENNReal.ofReal (‖s (adjoint W (b i))‖ ^ 2) ≤
      ENNReal.ofReal (‖W‖ ^ 2) * traceENN P := by
    have e : ∑' i, ENNReal.ofReal (‖s (adjoint W (b i))‖ ^ 2) =
        traceIn b (W * P * star W) := by
      refine tsum_congr fun i => ?_
      congr 1
      rw [← re_inner_eq_norm_sqrt_sq hP, star_eq_adjoint]
      change (⟪adjoint W (b i), P (adjoint W (b i))⟫_ℂ).re =
        (⟪b i, W (P (adjoint W (b i)))⟫_ℂ).re
      rw [adjoint_inner_left]
    rw [e, traceIn_conj hP, ← hA, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2
  have hpt : ∀ i, ENNReal.ofReal ‖⟪b i, W (P (b i))⟫_ℂ‖ ≤
      ENNReal.ofReal (‖s (adjoint W (b i))‖ ^ 2) + ENNReal.ofReal (‖s (b i)‖ ^ 2) := by
    intro i
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ⟪b i, W (P (b i))⟫_ℂ = ⟪s (adjoint W (b i)), s (b i)⟫_ℂ := by
      rw [← hss, ← adjoint_inner_left W]
      change ⟪adjoint W (b i), s (s (b i))⟫_ℂ = _
      rw [← adjoint_inner_left s, hs]
    rw [e]
    have := norm_inner_le_norm (𝕜 := ℂ) (s (adjoint W (b i))) (s (b i))
    nlinarith [sq_nonneg (‖s (adjoint W (b i))‖ - ‖s (b i)‖), norm_nonneg (s (b i)),
      norm_nonneg (s (adjoint W (b i)))]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hpt)
  rw [tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ?_ hB, hA ▸ hfin⟩
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

/-- For trace-class `T` and any bounded `W`, `∑ |⟪eᵢ, W T eᵢ⟫| < ∞`. -/
theorem tsum_norm_inner_ne_top {T : E →L[ℂ] E} (hT : T ∈ traceClass E) (W : E →L[ℂ] E) :
    ∑' i, ENNReal.ofReal ‖⟪someHilbertBasis E i, W (T (someHilbertBasis E i))⟫_ℂ‖ ≠ ∞ := by
  set b := someHilbertBasis E
  induction hT using Submodule.span_induction generalizing W with
  | mem P hP => exact tsum_norm_inner_ne_top_of_nonneg hP.1 hP.2 W
  | zero => simp
  | add S T _ _ hS hT =>
    have hle : ∀ i, ENNReal.ofReal ‖⟪b i, W ((S + T) (b i))⟫_ℂ‖ ≤
        ENNReal.ofReal ‖⟪b i, W (S (b i))⟫_ℂ‖ + ENNReal.ofReal ‖⟪b i, W (T (b i))⟫_ℂ‖ := by
      intro i
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_apply, map_add, inner_add_right]
      exact norm_add_le _ _
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [tsum_add]; exact ENNReal.add_ne_top.mpr ⟨hS W, hT W⟩
  | smul c T _ hT =>
    have e : ∀ i, ENNReal.ofReal ‖⟪b i, W ((c • T) (b i))⟫_ℂ‖ =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal ‖⟪b i, W (T (b i))⟫_ℂ‖ := fun i => by
      rw [← ENNReal.ofReal_mul (norm_nonneg _), smul_apply, map_smul, inner_smul_right,
        norm_mul]
    simp only [e]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT W)

/-- **Trace class, other direction**: trace-class operators have `tr |T| < ∞`. -/
theorem traceENN_absOp_ne_top {T : E →L[ℂ] E} (hT : T ∈ traceClass E) :
    traceENN (absOp T) ≠ ∞ := by
  refine ne_top_of_le_ne_top (tsum_norm_inner_ne_top hT (adjoint (polarV T)))
    (tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_)
  rw [← adjoint_polarV_comp T]
  exact Complex.re_le_norm _

/-- **The two definitions of trace class agree**: `T` is in the span of positive operators
with finite trace if and only if `tr |T| < ∞`. -/
theorem mem_traceClass_iff {T : E →L[ℂ] E} : T ∈ traceClass E ↔ traceENN (absOp T) ≠ ∞ :=
  ⟨traceENN_absOp_ne_top, mem_traceClass_of_traceENN_absOp_ne_top⟩

/-- `∑ ‖√P (W* eᵢ)‖² ≤ ‖W‖² tr P` for positive `P`. -/
theorem tsum_norm_sqrt_adjoint_le {P : E →L[ℂ] E} (hP : 0 ≤ P) (W : E →L[ℂ] E) :
    ∑' i, ENNReal.ofReal (‖CFC.sqrt P (adjoint W (someHilbertBasis E i))‖ ^ 2) ≤
      ENNReal.ofReal (‖W‖ ^ 2) * traceENN P := by
  set b := someHilbertBasis E
  have hA : ∑' i, ENNReal.ofReal (‖CFC.sqrt P (b i)‖ ^ 2) = traceENN P := by
    refine tsum_congr fun i => ?_
    rw [re_inner_eq_norm_sqrt_sq hP]
  have e : ∑' i, ENNReal.ofReal (‖CFC.sqrt P (adjoint W (b i))‖ ^ 2) =
      traceIn b (W * P * star W) := by
    refine tsum_congr fun i => ?_
    congr 1
    rw [← re_inner_eq_norm_sqrt_sq hP, star_eq_adjoint]
    change (⟪adjoint W (b i), P (adjoint W (b i))⟫_ℂ).re =
      (⟪b i, W (P (adjoint W (b i)))⟫_ℂ).re
    rw [adjoint_inner_left]
  rw [e, traceIn_conj hP, ← hA, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2

/-- For a contraction `W`, `∑ |⟪eᵢ, W S eᵢ⟫| ≤ tr |S|`. -/
theorem tsum_norm_inner_le_traceENN_absOp (S W : E →L[ℂ] E) (hW : ‖W‖ ≤ 1) :
    ∑' i, ENNReal.ofReal ‖⟪someHilbertBasis E i, W (S (someHilbertBasis E i))⟫_ℂ‖ ≤
      traceENN (absOp S) := by
  set b := someHilbertBasis E
  set s := CFC.sqrt (absOp S)
  set V := polarV S
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg _).isSelfAdjoint
  have hss : s * s = absOp S := CFC.sqrt_mul_sqrt_self _ (absOp_nonneg S)
  have hA : ∑' i, ENNReal.ofReal (‖s (b i)‖ ^ 2) = traceENN (absOp S) := by
    refine tsum_congr fun i => ?_
    rw [re_inner_eq_norm_sqrt_sq (absOp_nonneg S)]
  have hB : ∑' i, ENNReal.ofReal (‖s (adjoint (W * V) (b i))‖ ^ 2) ≤ traceENN (absOp S) := by
    refine (tsum_norm_sqrt_adjoint_le (absOp_nonneg S) (W * V)).trans ?_
    refine (mul_le_of_le_one_left bot_le ?_)
    rw [ENNReal.ofReal_le_one]
    have hV := norm_polarV_le S
    have : ‖W * V‖ ≤ 1 := by
      nlinarith [norm_mul_le W V, norm_nonneg W, norm_nonneg V]
    nlinarith [norm_nonneg (W * V)]
  have hpt : ∀ i, ENNReal.ofReal ‖⟪b i, W (S (b i))⟫_ℂ‖ ≤
      2⁻¹ * ENNReal.ofReal (‖s (adjoint (W * V) (b i))‖ ^ 2) +
        2⁻¹ * ENNReal.ofReal (‖s (b i)‖ ^ 2) := by
    intro i
    have e : ⟪b i, W (S (b i))⟫_ℂ = ⟪s (adjoint (W * V) (b i)), s (b i)⟫_ℂ := by
      have h1 : S (b i) = V (s (s (b i))) := by
        rw [← polarV_absOp S, ← hss]; rfl
      rw [h1]
      change ⟪b i, (W * V) (s (s (b i)))⟫_ℂ = _
      rw [← adjoint_inner_left (W * V), ← adjoint_inner_left s, hs]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [e, h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := norm_inner_le_norm (𝕜 := ℂ) (s (adjoint (W * V) (b i))) (s (b i))
    nlinarith [sq_nonneg (‖s (adjoint (W * V) (b i))‖ - ‖s (b i)‖), norm_nonneg (s (b i)),
      norm_nonneg (s (adjoint (W * V) (b i)))]
  calc _ ≤ ∑' i, (2⁻¹ * ENNReal.ofReal (‖s (adjoint (W * V) (b i))‖ ^ 2) +
        2⁻¹ * ENNReal.ofReal (‖s (b i)‖ ^ 2)) := tsum_le_tsum hpt
    _ = 2⁻¹ * ∑' i, ENNReal.ofReal (‖s (adjoint (W * V) (b i))‖ ^ 2) +
        2⁻¹ * traceENN (absOp S) := by rw [tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, hA]
    _ ≤ 2⁻¹ * traceENN (absOp S) + 2⁻¹ * traceENN (absOp S) := by gcongr
    _ = traceENN (absOp S) := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- `tr |T| = ∑ ⟪eᵢ, V* T eᵢ⟫` and so it is at most `∑ |⟪eᵢ, W T eᵢ⟫|` for `W = V*`. -/
theorem traceENN_absOp_le (T : E →L[ℂ] E) :
    traceENN (absOp T) ≤ ∑' i, ENNReal.ofReal
      ‖⟪someHilbertBasis E i, adjoint (polarV T) (T (someHilbertBasis E i))⟫_ℂ‖ := by
  refine tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  rw [← adjoint_polarV_comp T]
  exact Complex.re_le_norm _

theorem norm_adjoint_polarV_le (T : E →L[ℂ] E) : ‖adjoint (polarV T)‖ ≤ 1 := by
  rw [← star_eq_adjoint, norm_star]; exact norm_polarV_le T

/-- **Triangle inequality** for `tr |·|`. -/
theorem traceENN_absOp_add_le (S T : E →L[ℂ] E) :
    traceENN (absOp (S + T)) ≤ traceENN (absOp S) + traceENN (absOp T) := by
  set b := someHilbertBasis E
  set W := adjoint (polarV (S + T))
  refine (traceENN_absOp_le (S + T)).trans ?_
  calc _ ≤ ∑' i, (ENNReal.ofReal ‖⟪b i, W (S (b i))⟫_ℂ‖ +
        ENNReal.ofReal ‖⟪b i, W (T (b i))⟫_ℂ‖) := by
        refine tsum_le_tsum fun i => ?_
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [add_apply, map_add, inner_add_right]
        exact norm_add_le _ _
    _ ≤ _ := by
        rw [tsum_add]
        exact add_le_add (tsum_norm_inner_le_traceENN_absOp S W (norm_adjoint_polarV_le _))
          (tsum_norm_inner_le_traceENN_absOp T W (norm_adjoint_polarV_le _))

theorem traceENN_absOp_smul_le (c : ℂ) (T : E →L[ℂ] E) :
    traceENN (absOp (c • T)) ≤ ENNReal.ofReal ‖c‖ * traceENN (absOp T) := by
  set b := someHilbertBasis E
  set W := adjoint (polarV (c • T))
  refine (traceENN_absOp_le (c • T)).trans ?_
  calc _ = ENNReal.ofReal ‖c‖ * ∑' i, ENNReal.ofReal ‖⟪b i, W (T (b i))⟫_ℂ‖ := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg _), smul_apply, map_smul, inner_smul_right,
          norm_mul]
    _ ≤ _ := by
        gcongr
        exact tsum_norm_inner_le_traceENN_absOp T W (norm_adjoint_polarV_le _)

/-- **Homogeneity** of `tr |·|`. -/
theorem traceENN_absOp_smul (c : ℂ) (T : E →L[ℂ] E) :
    traceENN (absOp (c • T)) = ENNReal.ofReal ‖c‖ * traceENN (absOp T) := by
  refine le_antisymm (traceENN_absOp_smul_le c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := traceENN_absOp_smul_le c⁻¹ (c • T)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  calc ENNReal.ofReal ‖c‖ * traceENN (absOp T)
      ≤ ENNReal.ofReal ‖c‖ * (ENNReal.ofReal ‖c⁻¹‖ * traceENN (absOp (c • T))) := by gcongr
    _ = traceENN (absOp (c • T)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_inv_cancel₀ hc,
          norm_one, ENNReal.ofReal_one, one_mul]

/-- `tr |T| = 0` only for `T = 0`. -/
theorem eq_zero_of_traceENN_absOp_eq_zero {T : E →L[ℂ] E} (h : traceENN (absOp T) = 0) :
    T = 0 := by
  set b := someHilbertBasis E
  set s := CFC.sqrt (absOp T)
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg _).isSelfAdjoint
  have hss : s * s = absOp T := CFC.sqrt_mul_sqrt_self _ (absOp_nonneg T)
  have hA : ∑' i, ENNReal.ofReal (‖s (b i)‖ ^ 2) = 0 := by
    rw [← h]
    refine tsum_congr fun i => ?_
    rw [re_inner_eq_norm_sqrt_sq (absOp_nonneg T)]
  have hb : ∀ i, s (b i) = 0 := fun i => by
    have := tsum_eq_zero_iff.mp hA i
    rw [ENNReal.ofReal_eq_zero] at this
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (s (b i))])
  have hsv : ∀ v, s v = 0 := fun v => by
    have hp := b.ofReal_norm_sq_eq_tsum (s v)
    have : ∀ i, ⟪b i, s v⟫_ℂ = 0 := fun i => by
      rw [← adjoint_inner_left, hs, hb i, inner_zero_left]
    simp only [this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, tsum_zero, ENNReal.ofReal_eq_zero] at hp
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (s v)])
  ext v
  rw [zero_apply, ← polarV_absOp T, ← hss]
  change polarV T (s (s v)) = 0
  rw [hsv (s v), map_zero]

/-- The **trace norm** `‖T‖₁ = tr |T|`. -/
noncomputable def traceNorm (T : E →L[ℂ] E) : ℝ := (traceENN (absOp T)).toReal

theorem traceNorm_add_le {S T : E →L[ℂ] E} (hS : S ∈ traceClass E) (hT : T ∈ traceClass E) :
    traceNorm (S + T) ≤ traceNorm S + traceNorm T := by
  rw [traceNorm, traceNorm, traceNorm, ← ENNReal.toReal_add (traceENN_absOp_ne_top hS)
    (traceENN_absOp_ne_top hT)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨traceENN_absOp_ne_top hS, traceENN_absOp_ne_top hT⟩) (traceENN_absOp_add_le S T)

theorem traceNorm_smul (c : ℂ) (T : E →L[ℂ] E) : traceNorm (c • T) = ‖c‖ * traceNorm T := by
  rw [traceNorm, traceENN_absOp_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
    traceNorm]

theorem eq_zero_of_traceNorm_eq_zero {T : E →L[ℂ] E} (hT : T ∈ traceClass E)
    (h : traceNorm T = 0) : T = 0 :=
  eq_zero_of_traceENN_absOp_eq_zero
    ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (traceENN_absOp_ne_top hT))

/-- `|tr T| ≤ ‖T‖₁`. -/
theorem norm_trace_le {T : E →L[ℂ] E} (hT : T ∈ traceClass E) : ‖trace T‖ ≤ traceNorm T := by
  set b := someHilbertBasis E
  have hle := tsum_norm_inner_le_traceENN_absOp T 1 (by exact norm_id_le)
  simp only [one_apply_eq_self] at hle
  have hfin := ne_top_of_le_ne_top (traceENN_absOp_ne_top hT) hle
  have hsum := ENNReal.summable_toReal hfin
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)] at hsum
  rw [← (hasSum_trace hT b).tsum_eq]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  rw [traceNorm, ← ENNReal.toReal_ofReal (tsum_nonneg fun i => norm_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) hsum]
  exact ENNReal.toReal_mono (traceENN_absOp_ne_top hT) hle

/-- For any bounded `W`, `∑ |⟪eᵢ, W S eᵢ⟫| ≤ ‖W‖ tr |S|`. -/
theorem tsum_norm_inner_le_norm_mul (S W : E →L[ℂ] E) :
    ∑' i, ENNReal.ofReal ‖⟪someHilbertBasis E i, W (S (someHilbertBasis E i))⟫_ℂ‖ ≤
      ENNReal.ofReal ‖W‖ * traceENN (absOp S) := by
  set b := someHilbertBasis E
  rcases eq_or_ne W 0 with rfl | hW
  · simp
  have hn : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have h1 : ‖((‖W‖ : ℂ)⁻¹) • W‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le,
      inv_mul_cancel₀ hn.ne']
  have key := tsum_norm_inner_le_traceENN_absOp S _ h1
  have e : ∀ i, ENNReal.ofReal ‖⟪b i, W (S (b i))⟫_ℂ‖ = ENNReal.ofReal ‖W‖ *
      ENNReal.ofReal ‖⟪b i, (((‖W‖ : ℂ)⁻¹) • W) (S (b i))⟫_ℂ‖ := fun i => by
    rw [← ENNReal.ofReal_mul (norm_nonneg _), smul_apply, inner_smul_right, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  simp only [e]
  rw [ENNReal.tsum_mul_left]
  gcongr

/-- `tr |A T| ≤ ‖A‖ tr |T|`. -/
theorem traceENN_absOp_comp_le (A T : E →L[ℂ] E) :
    traceENN (absOp (A * T)) ≤ ENNReal.ofReal ‖A‖ * traceENN (absOp T) := by
  refine (traceENN_absOp_le (A * T)).trans ?_
  refine ((tsum_norm_inner_le_norm_mul T (adjoint (polarV (A * T)) * A))).trans' ?_ |>.trans ?_
  · rfl
  · gcongr
    refine (norm_mul_le _ _).trans ?_
    have := norm_adjoint_polarV_le (A * T)
    nlinarith [norm_nonneg A, norm_nonneg (adjoint (polarV (A * T)))]

/-- Trace-class operators form a left ideal: `A T` is trace class with `‖A T‖₁ ≤ ‖A‖ ‖T‖₁`. -/
theorem mul_mem_traceClass (A : E →L[ℂ] E) {T : E →L[ℂ] E} (hT : T ∈ traceClass E) :
    A * T ∈ traceClass E ∧ traceNorm (A * T) ≤ ‖A‖ * traceNorm T := by
  have hle := traceENN_absOp_comp_le A T
  have hfin : traceENN (absOp (A * T)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (traceENN_absOp_ne_top hT))
      hle
  refine ⟨mem_traceClass_iff.mpr hfin, ?_⟩
  rw [traceNorm, traceNorm]
  calc _ ≤ (ENNReal.ofReal ‖A‖ * traceENN (absOp T)).toReal := ?_
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg A)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (traceENN_absOp_ne_top hT)) hle

/-- **Duality**: `|tr (A T)| ≤ ‖A‖ ‖T‖₁`. -/
theorem norm_trace_mul_le (A : E →L[ℂ] E) {T : E →L[ℂ] E} (hT : T ∈ traceClass E) :
    ‖trace (A * T)‖ ≤ ‖A‖ * traceNorm T :=
  (norm_trace_le (mul_mem_traceClass A hT).1).trans (mul_mem_traceClass A hT).2

/-- **Expectation values** in a density operator: `tr (A ρ)` is defined, with
`|tr (A ρ)| ≤ ‖A‖`, and for every Hilbert basis it is the sum `∑ ⟪eᵢ, A ρ eᵢ⟫`. -/
theorem IsDensityOperator.norm_trace_mul_le {ρ : E →L[ℂ] E} (h : IsDensityOperator ρ)
    (A : E →L[ℂ] E) : ‖trace (A * ρ)‖ ≤ ‖A‖ := by
  have := ContinuousLinearMap.norm_trace_mul_le A h.mem_traceClass.1
  have h1 : traceNorm ρ = 1 := by
    have : absOp ρ = ρ := by
      rw [absOp, (h.1.isSelfAdjoint.star_eq), CFC.sqrt_mul_self ρ h.1]
    rw [traceNorm, this, h.2, ENNReal.toReal_one]
  rwa [h1, mul_one] at this

/-! ### Completeness of the trace class -/

/-- For positive `P` and a unit vector `x`, `⟪x, P x⟫ ≤ tr P`. -/
theorem ofReal_re_inner_le_traceENN {P : E →L[ℂ] E} (hP : 0 ≤ P) {x : E} (hx : ‖x‖ = 1) :
    ENNReal.ofReal (⟪x, P x⟫_ℂ).re ≤ traceENN P := by
  classical
  have ho : Orthonormal ℂ ((↑) : ({x} : Set E) → E) := by
    rw [orthonormal_subtype_iff_ite]
    rintro v rfl w rfl
    simp [inner_self_eq_norm_sq_to_K, hx]
  obtain ⟨w, b, hsw, hb⟩ := ho.exists_hilbertBasis_extension
  rw [traceENN_eq_traceIn hP b, traceIn]
  have hxw : x ∈ w := hsw rfl
  have := le_tsum (fun i : w => ENNReal.ofReal (⟪b i, P (b i)⟫_ℂ).re) ⟨x, hxw⟩
  simpa [hb] using this

/-- `‖P‖ ≤ tr P` for positive `P`. -/
theorem norm_le_traceENN {P : E →L[ℂ] E} (hP : 0 ≤ P) : ENNReal.ofReal ‖P‖ ≤ traceENN P := by
  set s := CFC.sqrt P
  have hss : star s * s = P := by
    rw [(CFC.sqrt_nonneg P).isSelfAdjoint.star_eq]; exact CFC.sqrt_mul_sqrt_self P hP
  have hs : ∀ x : E, ‖x‖ = 1 → ENNReal.ofReal (‖s x‖ ^ 2) ≤ traceENN P := fun x hx => by
    rw [← re_inner_eq_norm_sqrt_sq hP]; exact ofReal_re_inner_le_traceENN hP hx
  rcases eq_or_ne (traceENN P) ⊤ with h | h
  · rw [h]; exact le_top
  have hsn : ‖s‖ ^ 2 ≤ (traceENN P).toReal := by
    have hb : ∀ x : E, ‖s x‖ ≤ Real.sqrt (traceENN P).toReal * ‖x‖ := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      have hu : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have h1 := hs _ hu
      rw [← ENNReal.ofReal_toReal h, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        mul_pow] at h1
      have h2 : ‖s x‖ ^ 2 ≤ (traceENN P).toReal * ‖x‖ ^ 2 := by
        have hx2 : 0 < ‖x‖ ^ 2 := by positivity
        rw [inv_pow] at h1
        rwa [inv_mul_le_iff₀ hx2, mul_comm] at h1
      rw [← Real.sqrt_sq (norm_nonneg (s x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul
        ENNReal.toReal_nonneg]
      exact Real.sqrt_le_sqrt h2
    have := opNorm_le_bound s (Real.sqrt_nonneg _) hb
    calc ‖s‖ ^ 2 ≤ Real.sqrt (traceENN P).toReal ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt ENNReal.toReal_nonneg
  have hPn : ‖P‖ = ‖s‖ ^ 2 := by rw [← hss, CStarRing.norm_star_mul_self, sq]
  rw [hPn, ← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal hsn

/-- `‖T‖ ≤ tr |T|`. -/
theorem norm_le_traceENN_absOp (T : E →L[ℂ] E) : ENNReal.ofReal ‖T‖ ≤ traceENN (absOp T) := by
  have : ‖T‖ = ‖absOp T‖ := by
    refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
      (opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    · rw [← norm_absOp_apply]; exact le_opNorm _ _
    · rw [norm_absOp_apply]; exact le_opNorm _ _
  rw [this]
  exact norm_le_traceENN (absOp_nonneg T)

/-- **Lower semicontinuity of the trace norm**: if `Tₙ → T` in operator norm and
`tr |Tₙ| ≤ c` for all large `n`, then `tr |T| ≤ c`. -/
theorem traceENN_absOp_le_of_tendsto {Tn : ℕ → E →L[ℂ] E} {T : E →L[ℂ] E}
    (hT : Tendsto Tn atTop (𝓝 T)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᶠ n in atTop, traceENN (absOp (Tn n)) ≤
      ENNReal.ofReal c) : traceENN (absOp T) ≤ ENNReal.ofReal c := by
  set b := someHilbertBasis E
  set W := adjoint (polarV T)
  have hW : ‖W‖ ≤ 1 := norm_adjoint_polarV_le T
  refine (traceENN_absOp_le T).trans ?_
  refine CompleteLattice.summable.tsum_le_of_sum_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcont : ∀ i, Continuous fun S : E →L[ℂ] E => ‖⟪b i, W (S (b i))⟫_ℂ‖ := fun i =>
    continuous_norm.comp (continuous_const.inner (W.continuous.comp (continuous_eval_const _)))
  have hlim : Tendsto (fun n => ∑ i ∈ F, ‖⟪b i, W (Tn n (b i))⟫_ℂ‖) atTop
      (𝓝 (∑ i ∈ F, ‖⟪b i, W (T (b i))⟫_ℂ‖)) :=
    tendsto_finsetSum _ fun i _ => ((hcont i).tendsto T).comp hT
  refine le_of_tendsto hlim (hc.mono fun n hn => ?_)
  have h1 : ENNReal.ofReal (∑ i ∈ F, ‖⟪b i, W (Tn n (b i))⟫_ℂ‖) ≤ ENNReal.ofReal c := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact (sum_le_tsum F).trans ((tsum_norm_inner_le_traceENN_absOp (Tn n) W hW).trans hn)
  exact (ENNReal.ofReal_le_ofReal_iff hc0).mp h1

theorem traceNorm_sub_comm (S T : E →L[ℂ] E) : traceNorm (S - T) = traceNorm (T - S) := by
  rw [← neg_sub, ← neg_one_smul ℂ (T - S), traceNorm_smul, norm_neg, norm_one, one_mul]

theorem norm_le_traceNorm {T : E →L[ℂ] E} (hT : T ∈ traceClass E) : ‖T‖ ≤ traceNorm T := by
  have := norm_le_traceENN_absOp T
  rwa [← ENNReal.ofReal_toReal (traceENN_absOp_ne_top hT),
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at this

/-- **The trace class is complete** under the trace norm: a trace-norm Cauchy sequence of
trace-class operators converges in trace norm to a trace-class operator. -/
theorem exists_tendsto_traceNorm {T : ℕ → E →L[ℂ] E} (hT : ∀ n, T n ∈ traceClass E)
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, traceNorm (T n - T m) < ε) :
    ∃ L ∈ traceClass E, Tendsto (fun n => traceNorm (T n - L)) atTop (𝓝 0) := by
  have hsub : ∀ n m, T n - T m ∈ traceClass E := fun n m => Submodule.sub_mem _ (hT n) (hT m)
  have hcs : CauchySeq T := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      exact (norm_le_traceNorm (hsub m n)).trans_lt (hN n hn m hm)⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  -- the key estimate
  have key : ∀ ε > 0, ∃ N, ∀ m ≥ N, traceENN (absOp (L - T m)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm => ?_⟩
    refine traceENN_absOp_le_of_tendsto (Tn := fun n => T n - T m) (hL.sub_const (T m)) hε.le
      ((eventually_ge_atTop N).mono fun n hn => ?_)
    rw [← ENNReal.ofReal_toReal (traceENN_absOp_ne_top (hsub n m))]
    exact ENNReal.ofReal_le_ofReal (hN m hm n hn).le
  obtain ⟨N₁, hN₁⟩ := key 1 one_pos
  have hLm : L - T N₁ ∈ traceClass E :=
    mem_traceClass_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN₁ N₁ le_rfl))
  have hLc : L ∈ traceClass E := by
    have := Submodule.add_mem _ hLm (hT N₁)
    rwa [sub_add_cancel] at this
  refine ⟨L, hLc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  have hm' : L - T m ∈ traceClass E := Submodule.sub_mem _ hLc (hT m)
  rw [← ENNReal.ofReal_toReal (traceENN_absOp_ne_top hm'),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [Real.dist_eq, sub_zero, traceNorm_sub_comm, traceNorm, abs_of_nonneg ENNReal.toReal_nonneg]
  exact h1.trans_lt (half_lt_self hε)

/-! ### The dual of the trace class is `B(H)` -/

/-- The rank-one operator `|y⟩⟨x| : z ↦ ⟪x, z⟫ y`. -/
noncomputable def rankOne (x y : E) : E →L[ℂ] E := (innerSL ℂ x).smulRight y

omit [CompleteSpace E] in
@[simp] theorem rankOne_apply (x y z : E) : rankOne x y z = ⟪x, z⟫_ℂ • y := rfl

omit [CompleteSpace E] in
/-- Cauchy–Schwarz for the coefficients in a Hilbert basis. -/
theorem tsum_ofReal_norm_inner_mul_le {ι : Type*} (b : HilbertBasis ι ℂ E) (x w : E) :
    ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ * ‖⟪b i, w⟫_ℂ‖) ≤ ENNReal.ofReal (‖x‖ * ‖w‖) := by
  have h := lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by rw [ENNReal.toReal_ofNat]; exact Real.HolderConjugate.two_two) (b.repr x) (b.repr w)
  simp only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.1]
  exact ENNReal.ofReal_le_ofReal h.2

theorem traceENN_absOp_rankOne_le (x y : E) :
    traceENN (absOp (rankOne x y)) ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := by
  set W := adjoint (polarV (rankOne x y))
  refine (traceENN_absOp_le _).trans ?_
  calc _ = ∑' i, ENNReal.ofReal (‖⟪someHilbertBasis E i, x⟫_ℂ‖ *
        ‖⟪someHilbertBasis E i, W y⟫_ℂ‖) := by
        refine tsum_congr fun i => ?_
        rw [rankOne_apply, map_smul, inner_smul_right, norm_mul, norm_inner_symm]
    _ ≤ ENNReal.ofReal (‖x‖ * ‖W y‖) := tsum_ofReal_norm_inner_mul_le _ _ _
    _ ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        calc ‖W y‖ ≤ ‖W‖ * ‖y‖ := le_opNorm _ _
          _ ≤ 1 * ‖y‖ := by gcongr; exact norm_adjoint_polarV_le _
          _ = ‖y‖ := one_mul _

theorem rankOne_mem_traceClass (x y : E) : rankOne x y ∈ traceClass E :=
  mem_traceClass_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (traceENN_absOp_rankOne_le x y))

theorem trace_rankOne (x y : E) : trace (rankOne x y) = ⟪x, y⟫_ℂ := by
  rw [trace, ← (someHilbertBasis E).tsum_inner_mul_inner x y]
  refine tsum_congr fun i => ?_
  rw [rankOne_apply, inner_smul_right]

omit [CompleteSpace E] in
theorem mul_rankOne (A : E →L[ℂ] E) (x y : E) : A * rankOne x y = rankOne x (A y) := by
  ext z; simp

theorem trace_mul_rankOne (A : E →L[ℂ] E) (x y : E) : trace (A * rankOne x y) = ⟪x, A y⟫_ℂ := by
  rw [mul_rankOne, trace_rankOne]

/-- **Lower semicontinuity of the trace norm under weak convergence**. -/
theorem traceENN_absOp_le_of_weak {α : Type*} {l : Filter α} [l.NeBot] {Tn : α → E →L[ℂ] E}
    {T : E →L[ℂ] E} (hT : ∀ x y, Tendsto (fun n => ⟪x, Tn n y⟫_ℂ) l (𝓝 ⟪x, T y⟫_ℂ))
    {c : ℝ≥0∞} (hc : ∀ᶠ n in l, traceENN (absOp (Tn n)) ≤ c) : traceENN (absOp T) ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact le_top
  set b := someHilbertBasis E
  set W := adjoint (polarV T)
  have hW : ‖W‖ ≤ 1 := norm_adjoint_polarV_le T
  refine (traceENN_absOp_le T).trans ?_
  refine CompleteLattice.summable.tsum_le_of_sum_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ← ENNReal.ofReal_toReal hct]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlim : Tendsto (fun n => ∑ i ∈ F, ‖⟪b i, W (Tn n (b i))⟫_ℂ‖) l
      (𝓝 (∑ i ∈ F, ‖⟪b i, W (T (b i))⟫_ℂ‖)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simp only [← adjoint_inner_left W]
    exact (hT _ _).norm
  refine le_of_tendsto hlim (hc.mono fun n hn => ?_)
  have h1 : ENNReal.ofReal (∑ i ∈ F, ‖⟪b i, W (Tn n (b i))⟫_ℂ‖) ≤ ENNReal.ofReal c.toReal := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ENNReal.ofReal_toReal hct]
    exact (sum_le_tsum F).trans ((tsum_norm_inner_le_traceENN_absOp (Tn n) W hW).trans hn)
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

theorem traceENN_absOp_zero : traceENN (absOp (0 : E →L[ℂ] E)) = 0 := by
  simp [absOp, traceENN, traceIn]

/-- `T = ∑ᵢ |V s eᵢ⟩⟨s eᵢ|` weakly, with `s = √|T|` and `T = V |T|`. -/
theorem hasSum_inner_absOp (T : E →L[ℂ] E) (x y : E) :
    HasSum (fun i => ⟪CFC.sqrt (absOp T) (someHilbertBasis E i), y⟫_ℂ *
      ⟪x, polarV T (CFC.sqrt (absOp T) (someHilbertBasis E i))⟫_ℂ) ⟪x, T y⟫_ℂ := by
  set b := someHilbertBasis E
  set s := CFC.sqrt (absOp T)
  set V := polarV T
  have hs : adjoint s = s :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (A := s)).mp (CFC.sqrt_nonneg _).isSelfAdjoint
  have hss : s * s = absOp T := CFC.sqrt_mul_sqrt_self _ (absOp_nonneg T)
  have hT : T y = V (s (s y)) := by rw [← polarV_absOp T, ← hss]; rfl
  have e : ⟪x, T y⟫_ℂ = ⟪s (adjoint V x), s y⟫_ℂ := by
    rw [hT, ← adjoint_inner_left V, ← adjoint_inner_left s, hs]
  rw [e]
  convert b.hasSum_inner_mul_inner (s (adjoint V x)) (s y) using 2 with i
  rw [mul_comm, ← adjoint_inner_left V, ← adjoint_inner_left s, hs, ← adjoint_inner_left s, hs]

/-- **Finite-rank operators are dense in the trace class** (in trace norm). -/
theorem exists_finiteRank_traceENN_absOp_sub_le {T : E →L[ℂ] E} (hT : T ∈ traceClass E)
    {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ Submodule.span ℂ (Set.range fun p : E × E => rankOne p.1 p.2),
      traceENN (absOp (T - S)) ≤ ENNReal.ofReal ε := by
  classical
  set b := someHilbertBasis E
  set s := CFC.sqrt (absOp T)
  set V := polarV T
  set v := fun i => s (b i)
  set u := fun i => V (v i)
  set f := fun i => ENNReal.ofReal (‖v i‖ ^ 2)
  have hfin : ∑' i, f i ≠ ⊤ := by
    have : ∑' i, f i = traceENN (absOp T) := by
      refine tsum_congr fun i => ?_
      simp only [f, v, s]; rw [re_inner_eq_norm_sqrt_sq (absOp_nonneg T)]
    rw [this]; exact traceENN_absOp_ne_top hT
  obtain ⟨F, hF⟩ := ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hfin)).2
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨∑ i ∈ F, rankOne (v i) (u i), Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span ⟨(v i, u i), rfl⟩, le_trans ?_ hF.le⟩
  have hu : ∀ i, ‖u i‖ ≤ ‖v i‖ := fun i =>
    (le_opNorm _ _).trans (by
      have := mul_le_mul_of_nonneg_right (norm_polarV_le T) (norm_nonneg (v i))
      rwa [one_mul] at this)
  refine traceENN_absOp_le_of_weak (l := atTop)
    (Tn := fun G => ∑ i ∈ G, if i ∈ F then 0 else rankOne (v i) (u i)) (fun x y => ?_)
    (Eventually.of_forall fun G => ?_)
  · have h := (hasSum_inner_absOp T x y).sub (hasSum_sum_of_ne_finset_zero (s := F)
      (f := fun i => if i ∈ F then ⟪v i, y⟫_ℂ * ⟪x, u i⟫_ℂ else 0) (fun i hi => by simp [hi]))
    have e1 : ∀ G : Finset (exists_hilbertBasis ℂ E).choose,
        ⟪x, (∑ i ∈ G, if i ∈ F then 0 else rankOne (v i) (u i)) y⟫_ℂ =
        ∑ i ∈ G, ((⟪v i, y⟫_ℂ * ⟪x, u i⟫_ℂ) -
          if i ∈ F then ⟪v i, y⟫_ℂ * ⟪x, u i⟫_ℂ else 0) := by
      intro G
      rw [sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [inner_smul_right]
    have e2 : ⟪x, (T - ∑ i ∈ F, rankOne (v i) (u i)) y⟫_ℂ = ⟪x, T y⟫_ℂ -
        ∑ i ∈ F, if i ∈ F then ⟪v i, y⟫_ℂ * ⟪x, u i⟫_ℂ else 0 := by
      rw [sub_apply, inner_sub_right, sum_apply, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi, inner_smul_right]
    simp only [e1, e2]
    exact h
  · refine (Finset.le_sum_of_subadditive (fun S : E →L[ℂ] E => traceENN (absOp S))
      traceENN_absOp_zero.le traceENN_absOp_add_le G _).trans ?_
    calc _ ≤ ∑ i ∈ G, (if i ∈ F then 0 else f i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · simp [traceENN_absOp_zero]
          · refine (traceENN_absOp_rankOne_le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [sq]; exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
      _ ≤ ∑' i, (if i ∈ F then 0 else f i) := sum_le_tsum G
      _ = ∑' i : {i // i ∉ F}, f i := by
          change _ = ∑' i : ({i | i ∉ F} : Set (exists_hilbertBasis ℂ E).choose), f i
          rw [tsum_subtype ({i | i ∉ F} : Set (exists_hilbertBasis ℂ E).choose) f]
          refine tsum_congr fun i => ?_
          by_cases hi : i ∈ F <;> simp [hi]

omit [CompleteSpace E] in
theorem rankOne_add_left (x x' y : E) : rankOne (x + x') y = rankOne x y + rankOne x' y := by
  ext z; simp [add_smul]

omit [CompleteSpace E] in
theorem rankOne_smul_left (c : ℂ) (x y : E) :
    rankOne (c • x) y = (starRingEnd ℂ c) • rankOne x y := by
  ext z; simp [smul_smul, mul_comm]

omit [CompleteSpace E] in
theorem rankOne_add_right (x y y' : E) : rankOne x (y + y') = rankOne x y + rankOne x y' := by
  ext z; simp [smul_add]

omit [CompleteSpace E] in
theorem rankOne_smul_right (c : ℂ) (x y : E) : rankOne x (c • y) = c • rankOne x y := by
  ext z; simp [smul_smul, mul_comm]

theorem traceNorm_rankOne_le (x y : E) : traceNorm (rankOne x y) ≤ ‖x‖ * ‖y‖ :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (traceENN_absOp_rankOne_le x y)

/-- The rank-one operator as an element of the trace class. -/
noncomputable def rankOneTC (x y : E) : traceClass E := ⟨rankOne x y, rankOne_mem_traceClass x y⟩

/-- An operator is determined by its pairing with the trace class: if
`|tr (A T)| ≤ C ‖T‖₁` for all trace-class `T`, then `‖A‖ ≤ C`. -/
theorem norm_le_of_norm_trace_mul_le {A : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ T ∈ traceClass E, ‖trace (A * T)‖ ≤ C * traceNorm T) : ‖A‖ ≤ C := by
  refine opNorm_le_bound _ hC fun y => ?_
  have h1 := h _ (rankOne_mem_traceClass (A y) y)
  have e : ‖trace (A * rankOne (A y) y)‖ = ‖A y‖ ^ 2 := by
    rw [trace_mul_rankOne, inner_self_eq_norm_sq_to_K]; simp
  rw [e] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (traceNorm_rankOne_le (A y) y) hC)
  rcases (norm_nonneg (A y)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- `T ↦ tr (A T)` determines `A`. -/
theorem eq_of_trace_mul_eq {A B : E →L[ℂ] E}
    (h : ∀ T ∈ traceClass E, trace (A * T) = trace (B * T)) : A = B := by
  have h0 : ‖A - B‖ ≤ 0 := norm_le_of_norm_trace_mul_le le_rfl fun T hT => by
    have := traceLM.map_sub (⟨A * T, (mul_mem_traceClass A hT).1⟩ : traceClass E)
      ⟨B * T, (mul_mem_traceClass B hT).1⟩
    change trace (A * T - B * T) = trace (A * T) - trace (B * T) at this
    rw [sub_mul, this, h T hT, sub_self, norm_zero, zero_mul]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **The dual of the trace class is `B(H)`**: every linear functional `φ` on the trace class
with `|φ T| ≤ C ‖T‖₁` is `T ↦ tr (A T)` for a bounded operator `A` with `‖A‖ ≤ C`. -/
theorem exists_eq_trace_mul (φ : traceClass E →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ T : traceClass E, ‖φ T‖ ≤ C * traceNorm (T : E →L[ℂ] E)) :
    ∃ A : E →L[ℂ] E, ‖A‖ ≤ C ∧ ∀ T : traceClass E, φ T = trace (A * (T : E →L[ℂ] E)) := by
  set Bf : E →L⋆[ℂ] E →L[ℂ] ℂ := LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => φ (rankOneTC x y))
      (fun x x' y => by
        rw [← map_add]; congr 1; exact Subtype.ext (rankOne_add_left x x' y))
      (fun c x y => by
        rw [← map_smul]; congr 1; exact Subtype.ext (rankOne_smul_left c x y))
      (fun x y y' => by
        rw [← map_add]; congr 1; exact Subtype.ext (rankOne_add_right x y y'))
      (fun c x y => by
        rw [← map_smul]; congr 1; exact Subtype.ext (rankOne_smul_right c x y)))
    C fun x y => by
      refine (hφ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (traceNorm_rankOne_le x y) hC
  set A := adjoint (InnerProductSpace.continuousLinearMapOfBilin Bf)
  have hA : ∀ x y, ⟪x, A y⟫_ℂ = φ (rankOneTC x y) := fun x y => by
    rw [adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  set χ : traceClass E →ₗ[ℂ] traceClass E :=
    (LinearMap.mulLeft ℂ A).restrict fun T hT => (mul_mem_traceClass A hT).1
  set ψ := φ - traceLM ∘ₗ χ
  have hψ : ∀ T : traceClass E, ψ T = φ T - trace (A * (T : E →L[ℂ] E)) := fun T => rfl
  have hψb : ∀ T : traceClass E, ‖ψ T‖ ≤ (C + ‖A‖) * traceNorm (T : E →L[ℂ] E) := fun T => by
    rw [hψ, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hφ T) (norm_trace_mul_le A T.2))
  have hspan : Submodule.span ℂ (Set.range fun p : E × E => rankOne p.1 p.2) ≤
      (LinearMap.ker ψ).map (traceClass E).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    refine ⟨rankOneTC x y, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ, ← hA]
    exact sub_eq_zero.mpr (trace_mul_rankOne A x y).symm
  have hzero : ∀ T, ψ T = 0 := by
    intro T
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    set K := C + ‖A‖ + 1
    have hK : 0 < K := by positivity
    obtain ⟨S, hS, hTS⟩ := exists_finiteRank_traceENN_absOp_sub_le T.2 (div_pos hε hK)
    obtain ⟨T', hT', rfl⟩ := hspan hS
    have e : ψ T = ψ (T - T') := by rw [map_sub, LinearMap.mem_ker.mp hT', sub_zero]
    have h1 : traceNorm (((T - T' : traceClass E)) : E →L[ℂ] E) ≤ ε / K :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hTS
    rw [e, zero_add]
    calc ‖ψ (T - T')‖ ≤ (C + ‖A‖) * traceNorm (((T - T' : traceClass E)) : E →L[ℂ] E) :=
          hψb _
      _ ≤ K * (ε / K) := by
          gcongr
          · exact ENNReal.toReal_nonneg
          · linarith
      _ = ε := by field_simp
  have heq : ∀ T : traceClass E, φ T = trace (A * (T : E →L[ℂ] E)) := fun T =>
    sub_eq_zero.mp ((hψ T).symm.trans (hzero T))
  refine ⟨A, norm_le_of_norm_trace_mul_le hC fun T hT => ?_, heq⟩
  rw [← heq ⟨T, hT⟩]; exact hφ _

end ContinuousLinearMap
