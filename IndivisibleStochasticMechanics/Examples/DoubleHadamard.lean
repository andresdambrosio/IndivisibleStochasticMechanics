/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Circuit
public import IndivisibleStochasticMechanics.Examples.BellPair

/-!
# Two Hadamards, with and without an intermediate record

The coherent circuit restores every basis input. A computational-basis measurement
between the gates gives uniform outputs even if we discard the pointer. The coherent
circuit on n wires has division defect `1 - 1/2^n` at its middle cut.

The gate and circuit conventions follow Nielsen and Chuang (2010), ch. 1 and 4.
The division test uses Barandes (arXiv:2302.10778) and the defect from ch. 10.
-/

@[expose] public section

open Kronecker
open Matrix hiding hadamard
namespace ISM.DoubleHadamard
open BellPair Circuit

theorem hermitian : hadamardᴴ = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard]

theorem square : hadamard * hadamard = 1 := by
  have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hx : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hs, one_div]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hx,
      neg_div, mul_neg, neg_mul]

/-- The ch. 11 Hadamard bundled with its unitarity proof. -/
noncomputable def gate : unitaryGroup (Fin 2) ℂ :=
  ⟨hadamard, mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, hermitian, square])⟩

theorem gatewise : normSqMatrix hadamard * normSqMatrix hadamard = normSqMatrix hadamard := by
  ext i j
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, normSq_hadamard]

theorem middle : (process [gate, gate]).Γ 1 = normSqMatrix hadamard := by
  change normSqMatrix (evolution [gate, gate] 1) = _
  rw [evolution_pair_one]
  rfl

theorem coherent : (process [gate, gate]).Γ 2 = 1 := by
  change normSqMatrix (evolution [gate, gate] 2) = _
  rw [evolution_pair_two]
  exact (congrArg normSqMatrix square).trans normSqMatrix_one

/-- Even an arbitrary real matrix cannot distinguish the two identical columns. -/
theorem no_factor (Δ : Matrix (Fin 2) (Fin 2) ℝ) :
    (process [gate, gate]).Γ 2 ≠ Δ * (process [gate, gate]).Γ 1 := by
  rw [coherent, middle]
  intro h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  norm_num [Matrix.mul_apply, normSq_hadamard, Matrix.one_apply] at h0 h1
  linarith

theorem not_division : ¬ (process [gate, gate]).IsDivisionEvent 1 := by
  rintro ⟨_, Δ, hΔ⟩
  exact no_factor (Δ 2) (hΔ 2 (by norm_num)).2

/-- An ideal record creates a division event and leaves a uniform system marginal. -/
theorem measured {M : Matrix (Fin 2 × Option (Fin 2)) (Fin 2 × Option (Fin 2)) ℂ}
    (hM : IsIdealMeasurement 1 M) :
    let P := GenStochasticProcess.measuredAt (evolution [gate, gate])
      (evolution_mem _) (evolution_zero _) M hM.1 1 (by norm_num)
    P.IsDivisionEvent 1 ∧ P.Γ 2 = normSqMatrix hadamard := by
  refine ⟨GenStochasticProcess.measuredAt_isDivisionEvent hM, ?_⟩
  rw [GenStochasticProcess.measuredAt_Γ_of_le hM (by norm_num), evolution_pair_two,
    evolution_pair_one]
  change normSqMatrix (hadamard * hadamard * hadamardᴴ) * normSqMatrix hadamard = _
  rw [square, one_mul, hermitian, gatewise]

/-- One parallel layer of Hadamards on n wires, including the empty register. -/
noncomputable def layer : (n : ℕ) → unitaryGroup (Fin n → Fin 2) ℂ
  | 0 => 1
  | n + 1 => onHead gate (layer n)

theorem layer_square (n : ℕ) : (layer n).val * (layer n).val = 1 := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer, onHead_mul]
    have hs : gate.val * gate.val = 1 := square
    simp [onHead, hs, ih]

theorem layer_flat (n : ℕ) (i j : Fin n → Fin 2) :
    normSqMatrix (layer n).val i j = 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [layer]
    change normSqMatrix (1 : Matrix (Fin 0 → Fin 2) _ ℂ) i j = _
    simp [normSqMatrix_one, Subsingleton.elim i j]
  | succ n ih =>
    let e := (Fin.consEquiv (n := n) (fun _ => Fin 2)).symm
    change normSqMatrix (hadamard ⊗ₖ (layer n).val) (e i) (e j) = _
    rw [normSqMatrix_kronecker, kroneckerMap_apply, normSq_hadamard, ih, pow_succ]
    ring

/-- A large defect despite exact cancellation of the two layers. -/
theorem layers_defect (n : ℕ) :
    (process [layer n, layer n]).divisionDefect 1 = 1 - 1 / (2 : ℝ) ^ n := by
  rw [flat_return_defect _ _ _ (layer_square n)]
  · simp
  · intro i j
    simp [layer_flat]

end ISM.DoubleHadamard
