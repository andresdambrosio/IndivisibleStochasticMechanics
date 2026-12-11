/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.FieldReversal

/-!
# The memory of the qubit when the future dynamics is fixed

`Quantum/Memory` shows that, for an *arbitrary* future, a process must remember the states
`ρⱼ` conditioned on each initial configuration: for a qubit, one relative phase per column
of `Θ(t₁)`. Here the future is fixed to the field `σₓ`, `U(t) = exp(-itσₓ)`, and less is
needed.

Write a column of `Θ(t₁)` as `(a₀, a₁)`. Then `|U(t) a|²` depends on `a` only through
`|a₀|²`, `|a₁|²` (which `Γ(t₁)` gives) and `Im(ā₀ a₁) = ⟨σ_y⟩_ρ / 2`
(`ISM.Qubit.forall_normSq_U_mul_eq_iff`, `ISM.Qubit.trace_bornDensity_mul_σy`). In the Bloch
picture: `Γ` sees `⟨σ_z⟩`, the field turns `σ_y` into `σ_z` and back, and `⟨σₓ⟩` commutes
with the field, so it is conserved and never shows up in any `Γ(t)`. The memory is
`⟨σ_y⟩` of each `ρⱼ`, and the sign of `⟨σₓ⟩` is not needed.
`ISM.Qubit.exists_same_future_not_phase` gives two unitaries that the field `σₓ` never tells
apart although another evolution does.

The computation is elementary; the reading as the memory of an indivisible process for a
fixed dynamics is ours.

## Main results

* `ISM.Qubit.forall_normSq_U_mul_eq_iff`: same `|U(t) A|²` for all `t` iff same `|A|²` and
  same `Im(ā₀ a₁)` in each column.
* `ISM.Qubit.trace_bornDensity_mul_σy`: `tr(ρⱼ σ_y) = 2 Im(ā₀ a₁)`.
* `ISM.Qubit.exists_same_future_not_phase`: the memory for `σₓ` is strictly smaller than for
  an arbitrary future.
* `ISM.Qubit.trace_mul_σx_eq_zero`: `σₓ` is orthogonal to `ISM.futureObservables` of the
  field, the general reason (`ISM.trace_mul_eq_zero_of_commute`) why `⟨σₓ⟩` is not needed.
-/

@[expose] public section

open Matrix Complex

namespace ISM

namespace Qubit

/-- `|c a - i s b|² = c²|a|² + s²|b|² + 2cs Im(ā b)`. -/
theorem norm_sq_cos_sin (a b : ℂ) (c s : ℝ) :
    ‖(c : ℂ) * a + -I * s * b‖ ^ 2 =
      c ^ 2 * ‖a‖ ^ 2 + s ^ 2 * ‖b‖ ^ 2 + 2 * c * s * (star a * b).im := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- `|-i s a + c b|² = s²|a|² + c²|b|² - 2cs Im(ā b)`. -/
theorem norm_sq_sin_cos (a b : ℂ) (c s : ℝ) :
    ‖-I * s * a + (c : ℂ) * b‖ ^ 2 =
      s ^ 2 * ‖a‖ ^ 2 + c ^ 2 * ‖b‖ ^ 2 - 2 * c * s * (star a * b).im := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- The transition probabilities of `U(t) A`, column by column. -/
theorem U_mul_apply (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    ‖(U t * A) 0 j‖ ^ 2 = Real.cos t ^ 2 * ‖A 0 j‖ ^ 2 + Real.sin t ^ 2 * ‖A 1 j‖ ^ 2 +
      2 * Real.cos t * Real.sin t * (star (A 0 j) * A 1 j).im ∧
    ‖(U t * A) 1 j‖ ^ 2 = Real.sin t ^ 2 * ‖A 0 j‖ ^ 2 + Real.cos t ^ 2 * ‖A 1 j‖ ^ 2 -
      2 * Real.cos t * Real.sin t * (star (A 0 j) * A 1 j).im := by
  constructor
  · rw [← norm_sq_cos_sin]; simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← norm_sq_sin_cos]; simp [U, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The memory for the field `σₓ`.** `A` and `A'` give the same `|U(t) A|²` for every `t`
if and only if they have the same `|A|²` and, in each column, the same `Im(ā₀ a₁)`. -/
theorem forall_normSq_U_mul_eq_iff (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ t i j, ‖(U t * A) i j‖ ^ 2 = ‖(U t * A') i j‖ ^ 2) ↔
      (∀ i j, ‖A i j‖ ^ 2 = ‖A' i j‖ ^ 2) ∧
        ∀ j, (star (A 0 j) * A 1 j).im = (star (A' 0 j) * A' 1 j).im := by
  constructor
  · intro h
    have h0 : ∀ i j, ‖A i j‖ ^ 2 = ‖A' i j‖ ^ 2 := by
      intro i j; simpa [U_zero] using h 0 i j
    refine ⟨h0, fun j => ?_⟩
    have := h (Real.pi / 4) 0 j
    rw [(U_mul_apply _ A j).1, (U_mul_apply _ A' j).1, h0 0 j, h0 1 j] at this
    have hc : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring_nf; norm_num
    nlinarith [hc]
  · rintro ⟨h0, h1⟩ t i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [(U_mul_apply t A j).1, (U_mul_apply t A' j).1, h0 0 j, h0 1 j, h1 j]
    · rw [(U_mul_apply t A j).2, (U_mul_apply t A' j).2, h0 0 j, h0 1 j, h1 j]

/-- `Im(ā₀ a₁)` is half the expectation of `σ_y` in the conditioned state `ρⱼ`. -/
theorem trace_bornDensity_mul_σy (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (bornDensity A (Pi.single j 1) * σy).trace = ((2 * (star (A 0 j) * A 1 j).im : ℝ) : ℂ) := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, diag_apply, bornDensity_single]
  apply Complex.ext <;> simp [σy] <;> ring

/-- With the future fixed to `σₓ`, strictly less memory is needed than for an arbitrary
future: two unitaries that no evolution `U(t)` tells apart, although some other unitary
does (they are not related by column phases, see `ISM.forall_normSq_mul_eq_iff`). -/
theorem exists_same_future_not_phase :
    ∃ A ∈ unitaryGroup (Fin 2) ℂ, ∃ A' ∈ unitaryGroup (Fin 2) ℂ,
      (∀ t i j, ‖(U t * A) i j‖ ^ 2 = ‖(U t * A') i j‖ ^ 2) ∧
      ¬ ∃ d : Fin 2 → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d := by
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hc : c * c = 1 / 2 := by
    simp only [c, ← Complex.ofReal_mul]
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hcr : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
  have him : c.im = 0 := Complex.ofReal_im _
  refine ⟨!![c, -c; c, c], ?_, !![c, -c; -c, -c], ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hcr] <;> linear_combination 2 * hc
  · rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hcr] <;> linear_combination 2 * hc
  · rw [forall_normSq_U_mul_eq_iff]
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases j <;> simp [him]
  · rintro ⟨d, -, hd⟩
    have h1 := congrFun (congrFun hd 0) 0
    have h2 := congrFun (congrFun hd 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    have : d 0 = 1 := by
      have := mul_left_cancel₀ hc0 (h1.symm.trans (mul_one c).symm)
      exact this
    rw [this] at h2
    exact hc0 (by linear_combination -h2 / 2)

/-- The field `σₓ` commutes with its own evolution. -/
theorem commute_U_σx (t : ℝ) : Commute (U t) σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, σx, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σₓ` is invisible to the future under the field `σₓ`: it is orthogonal to every observable
`U(t)† Pᵢ U(t)` that this future reveals. An instance of `ISM.trace_mul_eq_zero_of_commute`. -/
theorem trace_mul_σx_eq_zero :
    ∀ Y ∈ futureObservables (Set.range U), (Y * σx).trace = 0 :=
  trace_mul_eq_zero_of_commute (by rintro _ ⟨t, rfl⟩; exact U_mem_unitaryGroup t)
    (by rintro _ ⟨t, rfl⟩; exact commute_U_σx t) (by intro i; fin_cases i <;> simp [σx])

end Qubit

end ISM
