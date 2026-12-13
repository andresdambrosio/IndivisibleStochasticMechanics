/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.DoubleHadamard

/-!
# Deutsch–Jozsa with a phase oracle (Cleve et al., quant-ph/9708016)

The zero amplitude is the average sign. Balance means zero signed sum.
-/

@[expose] public section

open Matrix
namespace ISM.DeutschJozsa
open Circuit DoubleHadamard
variable {n : ℕ}

noncomputable def oracle (f : (Fin n → Fin 2) → Bool) :
    unitaryGroup (Fin n → Fin 2) ℂ :=
  ⟨diagonal fun x => if f x then -1 else 1, mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
    split <;> simp)⟩

theorem amplitude (f : (Fin n → Fin 2) → Bool) :
    prefixMatrix [layer n, oracle f, star (layer n)] 3 0 0 =
      (∑ x, if f x then (-1 : ℂ) else 1) * ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) := by
  simp only [prefixMatrix, List.take_succ_cons, List.take_zero, List.reverse_cons,
    List.reverse_nil, List.prod_append, List.prod_nil, List.prod_singleton, one_mul]
  change ((layer n).valᴴ * (oracle f).val * (layer n).val) 0 0 = _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := layer_flat n x 0
  change ‖(layer n).val x 0‖ ^ 2 = _ at h
  rw [← h]
  simp only [oracle, Matrix.mul_diagonal, conjTranspose_apply]
  rw [mul_comm (star _), mul_assoc, mul_comm (star _), Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem constant (b : Bool) (n : ℕ) :
    (process [layer n, oracle (fun _ => b), star (layer n)]).Γ (↑(3 : ℕ)) 0 0 = 1 := by
  rw [process_nat]
  unfold normSqMatrix
  rw [of_apply, amplitude]
  cases b <;> simp

theorem balanced (f : (Fin n → Fin 2) → Bool)
    (h : (∑ x, if f x then (-1 : ℂ) else 1) = 0) :
    (process [layer n, oracle f, star (layer n)]).Γ (↑(3 : ℕ)) 0 0 = 0 := by
  rw [process_nat]
  simp [normSqMatrix, amplitude, h]

end ISM.DeutschJozsa
