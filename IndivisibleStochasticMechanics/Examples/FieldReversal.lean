/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.Qubit
public import IndivisibleStochasticMechanics.Quantum.Memory

/-!
# No autonomous law for `Γ`: the qubit with a reversed field

Take the qubit of `Examples/Qubit` and run it twice. In the first run the field is `σₓ` all
along. In the second it is `-σₓ` until `π/4`, and `σₓ` afterwards. Then:

* up to `π/4` the two runs have the **same** transition matrices `Γ(t)` (reversing the
  field only conjugates the phases, which `|·|²` cannot see);
* after `π/4` both evolve with the **same** unitary `W(t) = exp(-i(t - π/4)σₓ)`;
* yet at `π/2` the first run has swapped the two configurations with certainty, and the
  second has returned to its initial configuration with certainty.

So knowing `Γ` up to a time `t₁`, together with the complete later dynamics, does not
determine `Γ` afterwards: the theory needs some memory beyond `Γ(t₁)`. That memory sits in
the phases of `Θ(t₁)`. `ISM.Qubit.not_exists_law` states it without reference to any
particular process: no function `F` gives `|B A|² = F(B, |A|²)` for all unitaries.

That `Γ(t₁)` alone does not fix the future is what indivisibility means in Barandes'
framework (arXiv:2302.10778). The example and the formal "no law" statement are elementary
and ours; we know no reference that states them in this form.

## Main results

* `ISM.Qubit.reversedProcess`: the run with the field reversed before `π/4`.
* `ISM.Qubit.reversedProcess_Γ_eq`: it has the same `Γ(t)` as `process` for `t ≤ π/4`.
* `ISM.Qubit.U_eq_mul`, `ISM.Qubit.reversedU_eq_mul`: after `π/4` both evolve with the same
  `W(t) = U(t - π/4)`.
* `ISM.Qubit.process_Γ_pi_div_two`, `ISM.Qubit.reversedProcess_Γ_pi_div_two`: at `π/2` one
  is the swap, the other the identity.
* `ISM.Qubit.not_exists_law`: there is no law `|B A|² = F(B, |A|²)`.
* `ISM.not_exists_law`: the same on any configuration space with at least two elements,
  by embedding the qubit in two of the configurations.

`Quantum/Memory` finds exactly what must be remembered: the states `ρⱼ(t₁)` conditioned on
each initial configuration.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open Matrix Complex

namespace ISM

namespace Qubit

/-- The one-parameter group law `U(s + t) = U(s) U(t)`. -/
theorem U_add (s t : ℝ) : U (s + t) = U s * U t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Reversing the field, `U(-t) = exp(itσₓ)`, leaves every `|U_{ij}|²` unchanged. -/
theorem normSq_U_neg (t : ℝ) (i j : Fin 2) : ‖U (-t) i j‖ ^ 2 = ‖U t i j‖ ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [U, Real.cos_neg, Real.sin_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The evolution with field `-σₓ` until `π/4` and `σₓ` afterwards:
`U(-t)` for `t ≤ π/4`, and `U(t - π/4) U(-π/4) = U(t - π/2)` after. -/
noncomputable def reversedU (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if t ≤ Real.pi / 4 then U (-t) else U (t - Real.pi / 2)

theorem reversedU_mem_unitaryGroup (t : ℝ) :
    reversedU t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold reversedU
  split_ifs <;> exact U_mem_unitaryGroup _

theorem reversedU_zero : reversedU 0 = 1 := by
  have : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  simp [reversedU, this, U_zero]

/-- The process of the qubit whose field is reversed before `π/4`. -/
noncomputable def reversedProcess : GenStochasticProcess (Fin 2) :=
  GenStochasticProcess.ofUnitary reversedU reversedU_mem_unitaryGroup reversedU_zero

/-- After `π/4` the original run evolves with `W(t) = U(t - π/4)`. -/
theorem U_eq_mul (t : ℝ) : U t = U (t - Real.pi / 4) * U (Real.pi / 4) := by
  rw [← U_add]
  congr 1
  ring

/-- After `π/4` the reversed run evolves with the same `W(t) = U(t - π/4)`. -/
theorem reversedU_eq_mul (t : ℝ) (ht : Real.pi / 4 ≤ t) :
    reversedU t = U (t - Real.pi / 4) * reversedU (Real.pi / 4) := by
  have h4 : reversedU (Real.pi / 4) = U (-(Real.pi / 4)) := by simp [reversedU]
  rw [h4, ← U_add]
  rcases ht.lt_or_eq with h | h
  · simp only [reversedU, not_le.2 h, ite_false]
    congr 1
    ring
  · subst h
    simp only [reversedU, le_refl, ite_true]
    congr 1
    ring

/-- Up to `π/4` the two runs have the same transition matrices. -/
theorem reversedProcess_Γ_eq (t : ℝ) (ht : t ≤ Real.pi / 4) :
    reversedProcess.Γ t = process.Γ t := by
  ext i j
  simp [reversedProcess, process, reversedU, ht, normSq_U_neg]

/-- At `π/2` the original run has swapped the configurations with certainty. -/
theorem process_Γ_pi_div_two : process.Γ (Real.pi / 2) = !![0, 1; 1, 0] := by
  rw [process_Γ]
  simp

/-- At `π/2` the reversed run is back at its initial configuration with certainty. -/
theorem reversedProcess_Γ_pi_div_two : reversedProcess.Γ (Real.pi / 2) = 1 := by
  have : ¬ Real.pi / 2 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reversedProcess, reversedU, this, U_zero]

/-- The two runs: the same `Γ` up to `π/4`, the same evolution `W(t)` after `π/4`, and
different `Γ` at `π/2`. -/
theorem reversedProcess_spec :
    (∀ t ≤ Real.pi / 4, reversedProcess.Γ t = process.Γ t) ∧
    (∀ t ≥ Real.pi / 4, U t = U (t - Real.pi / 4) * U (Real.pi / 4) ∧
      reversedU t = U (t - Real.pi / 4) * reversedU (Real.pi / 4)) ∧
    reversedProcess.Γ (Real.pi / 2) ≠ process.Γ (Real.pi / 2) := by
  refine ⟨reversedProcess_Γ_eq, fun t ht => ⟨U_eq_mul t, reversedU_eq_mul t ht⟩, ?_⟩
  rw [process_Γ_pi_div_two, reversedProcess_Γ_pi_div_two]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- **No autonomous law for `Γ`.** No function `F` predicts `|B A|²` from the later unitary
`B` and the earlier transition matrix `|A|²`: two unitaries with the same `|A|²` can give
different `|B A|²`. -/
theorem not_exists_law :
    ¬ ∃ F : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ A ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ B ∈ Matrix.unitaryGroup (Fin 2) ℂ,
        (Matrix.of fun i j => ‖(B * A) i j‖ ^ 2) = F B (Matrix.of fun i j => ‖A i j‖ ^ 2) := by
  rintro ⟨F, hF⟩
  have h1 := hF _ (U_mem_unitaryGroup (Real.pi / 4)) _ (U_mem_unitaryGroup (Real.pi / 4))
  have h2 := hF _ (U_mem_unitaryGroup (-(Real.pi / 4))) _ (U_mem_unitaryGroup (Real.pi / 4))
  have e : (Matrix.of fun i j => ‖U (-(Real.pi / 4)) i j‖ ^ 2) =
      Matrix.of fun i j => ‖U (Real.pi / 4) i j‖ ^ 2 := by
    ext i j
    exact normSq_U_neg _ i j
  rw [e, ← h1, ← U_add, ← U_add, add_neg_cancel, U_zero,
    show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] at h2
  have := congrFun (congrFun h2 0) 0
  simp [U] at this

end Qubit

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Auxiliary: a `2 × 2` matrix acting on two of the configurations (through `e`), identity
on the others. -/
noncomputable def blockEmbed {r : ℕ} (e : n ≃ Fin 2 ⊕ Fin r) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix n n ℂ :=
  (fromBlocks Q 0 0 1).submatrix e e

omit [DecidableEq n] in
theorem blockEmbed_mul {r : ℕ} (e : n ≃ Fin 2 ⊕ Fin r) (Q Q' : Matrix (Fin 2) (Fin 2) ℂ) :
    blockEmbed e Q * blockEmbed e Q' = blockEmbed e (Q * Q') := by
  rw [blockEmbed, blockEmbed, blockEmbed, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem blockEmbed_mem_unitaryGroup {r : ℕ} (e : n ≃ Fin 2 ⊕ Fin r)
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q ∈ unitaryGroup (Fin 2) ℂ) :
    blockEmbed e Q ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff']
  have : star (blockEmbed e Q) = blockEmbed e (star Q) := by
    simp [blockEmbed, star_eq_conjTranspose, conjTranspose_submatrix, fromBlocks_conjTranspose]
  rw [this, blockEmbed_mul, mem_unitaryGroup_iff'.1 hQ]
  simp [blockEmbed]

/-- **No autonomous law for `Γ`, on any configuration space with at least two elements.** -/
theorem not_exists_law [Nontrivial n] :
    ¬ ∃ F : Matrix n n ℂ → Matrix n n ℝ → Matrix n n ℝ,
      ∀ A ∈ unitaryGroup n ℂ, ∀ B ∈ unitaryGroup n ℂ,
        (Matrix.of fun i j => ‖(B * A) i j‖ ^ 2) = F B (Matrix.of fun i j => ‖A i j‖ ^ 2) := by
  rintro ⟨F, hF⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Fintype.one_lt_card (α := n))
  let e : n ≃ Fin 2 ⊕ Fin r :=
    (Fintype.equivFinOfCardEq (by omega : Fintype.card n = 2 + r)).trans finSumFinEquiv.symm
  let E := blockEmbed e
  have hu : ∀ t, E (Qubit.U t) ∈ unitaryGroup n ℂ :=
    fun t => blockEmbed_mem_unitaryGroup e (Qubit.U_mem_unitaryGroup t)
  have h1 := hF _ (hu (Real.pi / 4)) _ (hu (Real.pi / 4))
  have h2 := hF _ (hu (-(Real.pi / 4))) _ (hu (Real.pi / 4))
  have eq : (Matrix.of fun i j => ‖E (Qubit.U (-(Real.pi / 4))) i j‖ ^ 2) =
      Matrix.of fun i j => ‖E (Qubit.U (Real.pi / 4)) i j‖ ^ 2 := by
    ext i j
    simp only [E, blockEmbed, of_apply, submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;> simp [Qubit.normSq_U_neg]
  rw [eq, ← h1, blockEmbed_mul, blockEmbed_mul, ← Qubit.U_add, ← Qubit.U_add,
    add_neg_cancel, Qubit.U_zero, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] at h2
  have := congrFun (congrFun h2 (e.symm (Sum.inl 0))) (e.symm (Sum.inl 0))
  simp [blockEmbed, Qubit.U] at this

end General

end ISM
