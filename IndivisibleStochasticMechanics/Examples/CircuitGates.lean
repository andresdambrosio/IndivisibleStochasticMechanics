/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.DoubleHadamard
public import IndivisibleStochasticMechanics.Examples.Qubit

/-!
# Phase-sensitive readout with two Hadamards

P(θ) is invisible to basis probabilities, yet H P(θ) H returns input zero
with probability (1 + cos θ)/2. Recording the bit before the final gate removes
the dependence on θ. The Pauli conventions are those of Examples/Qubit.
See Nielsen and Chuang (2010), ch. 4.
-/

@[expose] public section

open Matrix hiding hadamard
open Kronecker
namespace ISM.CircuitGates
open Circuit Qubit BellPair

/-- Pauli X swaps the two basis states. -/
noncomputable def X : unitaryGroup (Fin 2) ℂ :=
  ⟨σx, mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- Pauli Y includes opposite imaginary phases. -/
noncomputable def Y : unitaryGroup (Fin 2) ℂ :=
  ⟨σy, mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σy, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I])⟩

/-- Pauli Z changes the relative sign. -/
noncomputable def Z : unitaryGroup (Fin 2) ℂ :=
  ⟨σz, mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- The phase gate P(θ), with the phase convention diag(1, exp(iθ)). -/
noncomputable def phase (θ : ℝ) : unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, Complex.exp (Complex.I * θ)], mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add])⟩

theorem phase_pi : phase Real.pi = Z := by
  apply Subtype.ext
  simp [phase, Z, σz, mul_comm Complex.I, Complex.exp_pi_mul_I]

theorem phase_invisible (θ : ℝ) : normSqMatrix (phase θ).val = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, normSqMatrix, Complex.norm_exp_I_mul_ofReal]

theorem Z_invisible : normSqMatrix Z.val = 1 := phase_pi ▸ phase_invisible Real.pi

private theorem inv_sqrt_mul :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hs, one_div]

theorem HZH : hadamard * σz * hadamard = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [σz, σx, hadamard, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_mul,
      neg_div, mul_neg, neg_mul]

theorem phase_prefix (θ : ℝ) :
    (process [DoubleHadamard.gate, phase θ, DoubleHadamard.gate]).Γ 2 =
      normSqMatrix hadamard := by
  rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, process_nat]
  simp [prefixMatrix, DoubleHadamard.gate]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normSqMatrix, phase, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.norm_exp_I_mul_ofReal]

/-- With a record after the phase, the last Hadamard always yields a fair bit. -/
theorem phase_recorded (θ : ℝ)
    {M : Matrix (Fin 2 × Option (Fin 2)) (Fin 2 × Option (Fin 2)) ℂ}
    (hM : IsIdealMeasurement 1 M) :
    pointerMarginal (measuredEvolution hadamard M ((phase θ).val * hadamard)) =
      normSqMatrix hadamard := by
  rw [hM.pointerMarginal_measuredEvolution, Matrix.mul_one, conjTranspose_one, Matrix.one_mul]
  have hh := phase_prefix θ
  rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, process_nat] at hh
  simp [prefixMatrix, DoubleHadamard.gate] at hh
  rw [hh, DoubleHadamard.gatewise]

theorem phase_readout (θ : ℝ) :
    (process [DoubleHadamard.gate, phase θ, DoubleHadamard.gate]).Γ 3 0 0 =
      (1 + Real.cos θ) / 2 := by
  rw [show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, process_nat]
  have ha : (hadamard * ((phase θ).val * hadamard)) 0 0 =
      (1 + Complex.exp (Complex.I * θ)) / 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hadamard, phase]
    linear_combination (1 + Complex.exp (Complex.I * θ)) * inv_sqrt_mul
  simp only [prefixMatrix, List.take_succ_cons, List.take_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil,
    mul_one, Submonoid.coe_mul, DoubleHadamard.gate, normSqMatrix, of_apply, ha]
  rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_eq_norm_sq (Complex.exp _)]
  norm_num [Complex.norm_exp_I_mul_ofReal, Complex.exp_re]
  ring

end ISM.CircuitGates
