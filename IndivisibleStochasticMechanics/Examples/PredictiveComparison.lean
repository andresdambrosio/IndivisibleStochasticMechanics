/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.PredictiveQubit
public import IndivisibleStochasticMechanics.Examples.QubitMemory

/-!
# Checking the two predictions against the quantum reference

The predictor is independent of this file. Compare its controls with the standard
Bloch representation (Nielsen and Chuang, ch. 2), and with the fixed and unrestricted
continuation theorems in QubitMemory and Quantum/Memory. The x coordinate is invisible
under the allowed controls. The comparison and choice of tests are ours.
-/

@[expose] public section

open Matrix Complex
namespace ISM.Predictive
noncomputable section

/-- Bloch coordinates of a reference matrix. Use physical inputs (e.g. unitary columns
below). The algebraic identities also hold outside the physical ball. -/
def bloch (x : Disk) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + x.z)/2 : ℝ), ((r : ℂ) - I*x.y)/2;
    ((r : ℂ) + I*x.y)/2, ((1 - x.z)/2 : ℝ)]

theorem diagonal_read (x : Disk) (r : ℝ) (i : Fin 2) :
    bloch x r i i = (read x i : ℂ) := by
  fin_cases i <;> simp [bloch, read]

theorem rotate_bloch (x : Disk) (r c s t : ℝ) (h : c^2 + s^2 = 1)
    (hc : Real.cos (2*t) = c) (hs : Real.sin (2*t) = s) :
    Qubit.U t * bloch x r * (Qubit.U t)ᴴ = bloch (step x (.turn c s h)) r := by
  subst c s
  have hp := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bloch, Qubit.U, step, Real.cos_two_mul',
      Real.sin_two_mul, -Complex.ofReal_cos, -Complex.ofReal_sin, pow_two] <;>
    ring_nf <;> first | linear_combination hp / 2 | linear_combination r * hp / 2

/-- The field parameter is half the rotation angle. -/
def time (c s : ℝ) : ℝ := arg ⟨c,s⟩ / 2

theorem time_spec (c s : ℝ) (h : c^2 + s^2 = 1) :
    Real.cos (2*time c s) = c ∧ Real.sin (2*time c s) = s := by
  have hn : ‖(⟨c,s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [← sq, h, Real.sqrt_one]
  have hz : (⟨c,s⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  unfold time
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), cos_arg hz, sin_arg, hn]
  simp

/-- Quantum reference. Discarding a basis record drops the off-diagonal entries. -/
def reference (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Control → Matrix (Fin 2) (Fin 2) ℂ
  | .turn c s _ => Qubit.U (time c s) * ρ * (Qubit.U (time c s))ᴴ
  | .forget => diagonal ρ.diag
  | .reset i => diagonal (Pi.single i 1)

theorem reference_step (x : Disk) (r : ℝ) (a : Control) :
    ∃ r', reference (bloch x r) a = bloch (step x a) r' := by
  cases a with
  | turn c s h =>
    obtain ⟨hc, hs⟩ := time_spec c s h
    exact ⟨r, rotate_bloch x r c s _ h hc hs⟩
  | forget =>
    refine ⟨0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reference, step, bloch]
  | reset k =>
    refine ⟨0, ?_⟩
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [reference, step, basis, bloch, diagonal_apply, Pi.single_apply]

/-- Agreement for every finite word of rotations, erasures and resets. -/
theorem reference_run (x : Disk) (r : ℝ) (w : List Control) (i : Fin 2) :
    w.foldl reference (bloch x r) i i = (read (model.run x w) i : ℂ) := by
  induction w generalizing x r with
  | nil => exact diagonal_read x r i
  | cons a w ih =>
    obtain ⟨t, ht⟩ := reference_step x r a
    rw [List.foldl_cons, ht]
    exact ih (step x a) t

variable {A B : Matrix (Fin 2) (Fin 2) ℂ}

theorem unit_column (hA : A ∈ unitaryGroup (Fin 2) ℂ) (j : Fin 2) :
    ‖A 0 j‖^2 + ‖A 1 j‖^2 = 1 := by
  simpa only [Fin.sum_univ_two] using unitary_col_normSq_sum hA j

/-- Project a pure preparation to the two accessible coordinates. -/
def column (hA : A ∈ unitaryGroup (Fin 2) ℂ) (j : Fin 2) : Disk where
  z := ‖A 0 j‖^2 - ‖A 1 j‖^2
  y := 2 * (star (A 0 j) * A 1 j).im
  bound := by
    have hn := unit_column hA j
    let v := star (A 0 j) * A 1 j
    have h : v.re^2 + v.im^2 = ‖A 0 j‖^2 * ‖A 1 j‖^2 := by
      rw [← mul_pow, ← norm_star (A 0 j), ← norm_mul, ← Complex.normSq_eq_norm_sq]
      simp only [normSq_apply, sq, v]
    change _ + (2 * v.im)^2 ≤ 1
    nlinarith [congrArg (fun t : ℝ => t^2) hn, sq_nonneg v.re]

theorem column_bloch (hA : A ∈ unitaryGroup (Fin 2) ℂ) (j : Fin 2) :
    bornDensity A (Pi.single j 1) =
      bloch (column hA j) (2 * (star (A 0 j) * A 1 j).re) := by
  have hn := unit_column hA j
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hn
  ext i k
  rw [bornDensity_single]
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [bloch, column, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    ring_nf <;> linear_combination hn / 2

/-- An initialized quantum column gives the same readout for every control word. -/
theorem column_run (hA : A ∈ unitaryGroup (Fin 2) ℂ) (j : Fin 2)
    (w : List Control) (i : Fin 2) :
    w.foldl reference (bornDensity A (Pi.single j 1)) i i =
      (read (model.run (column hA j) w) i : ℂ) := by
  rw [column_bloch hA, reference_run]

/-- All the extra erasures and resets distinguish exactly the same preparations
as the original fixed-axis family of future evolutions. -/
theorem same_field_iff (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) :
    (∀ j, model.Same (column hA j) (column hB j)) ↔
      ∀ t i j, ‖(Qubit.U t * A) i j‖^2 = ‖(Qubit.U t * B) i j‖^2 := by
  rw [Qubit.forall_normSq_U_mul_eq_iff]
  simp only [same_iff, tests_injective.eq_iff]
  constructor
  · intro h
    constructor
    · intro i j
      have hz := congrArg Disk.z (h j)
      simp only [column] at hz
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      all_goals linarith [unit_column hA j, unit_column hB j]
    · intro j
      have hy := congrArg Disk.y (h j)
      simp only [column] at hy
      linarith
  · rintro ⟨hz, hy⟩ j
    ext <;> simp only [column, hz, hy]

/-- Enlarging the alphabet to arbitrary unitaries invalidates the two-test summary. -/
theorem enlarged :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, ∃ (hA : A ∈ unitaryGroup (Fin 2) ℂ)
      (hB : B ∈ unitaryGroup (Fin 2) ℂ),
      (∀ j, model.Same (column hA j) (column hB j)) ∧
      ∃ W ∈ unitaryGroup (Fin 2) ℂ, ∃ i j, ‖(W*A) i j‖^2 ≠ ‖(W*B) i j‖^2 := by
  obtain ⟨A, hA, B, hB, same, hne⟩ := Qubit.exists_same_future_not_phase
  refine ⟨A, B, hA, hB, (same_field_iff hA hB).mpr same, ?_⟩
  rw [← forall_normSq_mul_eq_iff hA] at hne
  push Not at hne
  exact hne

end
end ISM.Predictive
