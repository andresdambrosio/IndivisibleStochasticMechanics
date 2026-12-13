/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.CircuitReadout
public import IndivisibleStochasticMechanics.Examples.DoubleHadamard

/-!
# A Bell pair prepared by an ordered list of gates

Read both outputs or just the control, with and without an ideal record after
preparation. Reuse the Bell pair calculations from chapter 11.
See Nielsen and Chuang (2010), §1.3.6, and Barandes, arXiv:2302.10778, §3.9.
-/

@[expose] public section

open Matrix hiding hadamard
open Kronecker

namespace ISM.BellCircuit
open Circuit BellPair

/-- Classical controlled NOT with the first bit as control. -/
def toggle : Equiv.Perm (Fin 2 × Fin 2) :=
  let f : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun x => (x.1, x.2 + x.1)
  ⟨f, f, by decide, by decide⟩

theorem cnot_eq : (permutation toggle).val = cnot := by
  ext i j
  simp [permutation, Matrix.one_apply, cnot, toggle]

/-- First a Hadamard on the control, then CNOT. -/
noncomputable def prepare : List (unitaryGroup (Fin 2 × Fin 2) ℂ) :=
  [place (Equiv.refl _) DoubleHadamard.gate, permutation toggle]

theorem prepare_eq : prefixMatrix prepare prepare.length = prep := by
  simp [prepare, prefixMatrix, cnot_eq, place, DoubleHadamard.gate, prep]

/-- Read either in the computational basis or after rotating both qubits. -/
noncomputable def basis (rotate : Bool) : unitaryGroup (Fin 2 × Fin 2) ℂ :=
  if rotate then
    ⟨hadamard ⊗ₖ hadamard, kronecker_mem_unitary DoubleHadamard.gate.property
      DoubleHadamard.gate.property⟩
  else 1

theorem output (rotate : Bool) (i : Fin 2 × Fin 2) :
    (process (prepare ++ [basis rotate])).Γ 3 i (0, 0) =
      if i.1 = i.2 then 1 / 2 else 0 := by
  rw [show (3 : ℝ) = ↑(prepare.length + [basis rotate].length) by simp [prepare],
    process_nat, prefixMatrix_append, prepare_eq]
  cases rotate
  · simpa [prefixMatrix, basis] using normSq_prep i
  · simpa [prefixMatrix, basis] using coherent i

theorem recorded {M : Matrix ((Fin 2 × Fin 2) × Option (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) × Option (Fin 2 × Fin 2)) ℂ}
    (hM : IsIdealMeasurement 1 M) (rotate : Bool) (i : Fin 2 × Fin 2) :
    pointerMarginal (measuredEvolution (basis rotate).val M
      (prefixMatrix prepare prepare.length)) i (0, 0) =
      if rotate then 1 / 4 else if i.1 = i.2 then 1 / 2 else 0 := by
  rw [prepare_eq, hM.pointerMarginal_measuredEvolution, Matrix.mul_one,
    conjTranspose_one, Matrix.one_mul]
  cases rotate
  · simp [basis, normSqMatrix_one, normSq_prep]
  · exact decohered i

theorem first_bit (rotate : Bool) (a : Fin 2) :
    readout (prepare ++ [basis rotate]) a 0 = 1 / 2 := by
  rw [readout_apply, show (↑(prepare ++ [basis rotate]).length : ℝ) = 3 by
    norm_num [prepare]]
  fin_cases a <;> norm_num [Fin.sum_univ_two, output]

/-- Even when the joint law changes, either readout still gives a fair first bit. -/
theorem first_bit_recorded {M : Matrix ((Fin 2 × Fin 2) × Option (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) × Option (Fin 2 × Fin 2)) ℂ}
    (hM : IsIdealMeasurement 1 M) (rotate : Bool) (a : Fin 2) :
    (∑ b : Fin 2, pointerMarginal (measuredEvolution (basis rotate).val M
      (prefixMatrix prepare prepare.length)) (a, b) (0, 0)) = 1 / 2 := by
  cases rotate <;> fin_cases a <;> norm_num [Fin.sum_univ_two, recorded hM]

end ISM.BellCircuit
