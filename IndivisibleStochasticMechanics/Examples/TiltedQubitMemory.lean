/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.GenericMemory

/-!
# A qubit in a tilted field needs the full memory

`Examples/QubitMemory` shows that the qubit with the transverse field `σₓ` needs less memory than
an arbitrary future: the sign of the conserved `⟨σₓ⟩` is never seen. Here we show that this is due
to the field being exactly transverse. For any qubit Hamiltonian
`H = h₀ 1 + hₓ σₓ + h_y σ_y + h_z σ_z` with a transverse part (`H₀₁ = hₓ - i h_y ≠ 0`) and a
longitudinal part (`H₀₀ - H₁₁ = 2 h_z ≠ 0`), the conditions of `Quantum/GenericMemory` hold, so
two Born representations have the same future under `H` iff they differ by column phases
(`ISM.TiltedQubit.forall_normSq_hamiltonianEvolution_mul_eq_iff`).

The proof needs no explicit eigenvectors. The eigenvector equations show that both entries of each
eigenvector are nonzero (because `H₀₁ ≠ 0`), that the two entries never have equal moduli (because
`H₀₀ ≠ H₁₁`), and that the two eigenvalues differ. The statement is ours.

## Main results

* `ISM.TiltedQubit.isGeneric`: the three genericity conditions.
* `ISM.TiltedQubit.forall_normSq_hamiltonianEvolution_mul_eq_iff`: full memory.
-/

@[expose] public section

open Matrix Complex

namespace ISM.TiltedQubit

variable {H : Matrix (Fin 2) (Fin 2) ℂ}


/-- A column of the eigenvector matrix of a qubit Hamiltonian with `H₀₁ ≠ 0` has both entries
nonzero. -/
theorem eigenvector_ne_zero (hH : H.IsHermitian) (h01 : H 0 1 ≠ 0) (i j : Fin 2) :
    (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ 0 := by
  have ev := sum_mul_eigenvectorUnitary hH
  have col := unitary_col_normSq_sum hH.eigenvectorUnitary.2 j
  have h10 : H 1 0 ≠ 0 := by
    rw [← hH.apply 1 0]; exact star_ne_zero.2 h01
  set V : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [Fin.sum_univ_two] at ev col
  have key : V 0 j = 0 ↔ V 1 j = 0 := by
    constructor
    · intro hz
      have e := ev 0 j
      rw [hz, mul_zero, zero_add, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left h01
    · intro hz
      have e := ev 1 j
      rw [hz, mul_zero, add_zero, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left h10
  have both : V 0 j = 0 → False := by
    intro hz
    rw [hz, key.1 hz] at col
    simp at col
  intro hz
  fin_cases i
  · exact both hz
  · exact both (key.2 hz)

/-- In a qubit with `H₀₀ ≠ H₁₁`, no eigenvector is balanced: `|v₀|² ≠ |v₁|²`. -/
theorem eigenvector_normSq_ne (hH : H.IsHermitian) (h01 : H 0 1 ≠ 0) (hd : H 0 0 ≠ H 1 1)
    (j : Fin 2) :
    ‖(hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) 0 j‖ ^ 2 ≠
      ‖(hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) 1 j‖ ^ 2 := by
  have ev := sum_mul_eigenvectorUnitary hH
  have hx0 := eigenvector_ne_zero hH h01 0 j
  have h00 : (H 0 0).im = 0 := by
    have := congrArg Complex.im (hH.apply 0 0); simp at this; linarith
  have h11 : (H 1 1).im = 0 := by
    have := congrArg Complex.im (hH.apply 1 1); simp at this; linarith
  have h10 : H 1 0 = star (H 0 1) := (hH.apply 1 0).symm
  set V : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  set l : ℝ := hH.eigenvalues j
  simp only [Fin.sum_univ_two] at ev
  have e1 := ev 0 j
  have e2 := ev 1 j
  rw [h10] at e2
  have e1r := congrArg Complex.re e1
  have e1i := congrArg Complex.im e1
  have e2r := congrArg Complex.re e2
  have e2i := congrArg Complex.im e2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, h00, h11]
    at e1r e1i e2r e2i
  intro hn
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hn
  have hs : 0 < (V 0 j).re * (V 0 j).re + (V 0 j).im * (V 0 j).im := by
    have := Complex.normSq_pos.2 hx0
    rwa [Complex.normSq_apply] at this
  have hre : ((H 0 0).re - (H 1 1).re) *
      ((V 0 j).re * (V 0 j).re + (V 0 j).im * (V 0 j).im) = 0 := by
    linear_combination (V 0 j).re * e1r + (V 0 j).im * e1i - (V 1 j).re * e2r -
      (V 1 j).im * e2i + (l - (H 1 1).re) * hn
  apply hd
  apply Complex.ext
  · have := (mul_eq_zero.1 hre).resolve_right hs.ne'
    linarith
  · rw [h00, h11]

/-- The two eigenvalues of a qubit Hamiltonian with `H₀₁ ≠ 0` are different. -/
theorem eigenvalues_ne (hH : H.IsHermitian) (h01 : H 0 1 ≠ 0) :
    hH.eigenvalues 0 ≠ hH.eigenvalues 1 := by
  intro hl
  have ev := sum_mul_eigenvectorUnitary hH
  have h1 : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
      star (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  set V : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hHV : H * V = ((hH.eigenvalues 0 : ℝ) : ℂ) • V := by
    ext i j
    rw [Matrix.mul_apply, ev, Matrix.smul_apply, smul_eq_mul]
    fin_cases j
    · rfl
    · simp [hl]
  have : H = ((hH.eigenvalues 0 : ℝ) : ℂ) • 1 := by
    calc H = H * (V * star V) := by rw [h1, Matrix.mul_one]
      _ = (H * V) * star V := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hHV, Matrix.smul_mul, h1]
  apply h01
  rw [this]
  simp

/-- **A qubit in a tilted field is generic.** If `H₀₁ ≠ 0` and `H₀₀ ≠ H₁₁`, the three conditions
of `eq_zero_of_forall_trace_mul_eq_zero_of_generic` hold. -/
theorem isGeneric (hH : H.IsHermitian) (h01 : H 0 1 ≠ 0) (hd : H 0 0 ≠ H 1 1) :
    (∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d) ∧
    (∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i b ≠ 0) ∧
    (Matrix.of fun i a => ‖(hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i a‖ ^ 2 :
      Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
  refine ⟨?_, fun a b _ => ⟨0, eigenvector_ne_zero hH h01 0 a,
    eigenvector_ne_zero hH h01 0 b⟩, ?_⟩
  · have hne := eigenvalues_ne hH h01
    intro a b c d hab h
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all <;> linarith
  · have col0 := unitary_col_normSq_sum hH.eigenvectorUnitary.2 0
    have col1 := unitary_col_normSq_sum hH.eigenvectorUnitary.2 1
    have row0 := unitary_row_normSq_sum hH.eigenvectorUnitary.2 0
    have hn := eigenvector_normSq_ne hH h01 hd 0
    simp only [Fin.sum_univ_two] at col0 col1 row0
    rw [Matrix.det_fin_two]
    simp only [of_apply]
    intro h
    apply hn
    nlinarith

/-- **A qubit in a tilted field needs the full memory.** For a qubit Hamiltonian with
`H₀₁ ≠ 0` (a transverse component) and `H₀₀ ≠ H₁₁` (a longitudinal one), two Born
representations have the same future under `H` if and only if they have the same future under
every unitary, that is, iff they differ by column phases. -/
theorem forall_normSq_hamiltonianEvolution_mul_eq_iff (hH : H.IsHermitian)
    (h01 : H 0 1 ≠ 0) (hd : H 0 0 ≠ H 1 1) {A A' : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∃ d : Fin 2 → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d := by
  obtain ⟨hgap, hover, hdet⟩ := isGeneric hH h01 hd
  rw [forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic hH hgap hover hdet hA,
    forall_normSq_mul_eq_iff hA]

end ISM.TiltedQubit
