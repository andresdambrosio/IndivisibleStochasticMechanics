/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.RealDilation
public import IndivisibleStochasticMechanics.Quantum.HamiltonianDivision

/-!
# The triangle: a real Hamiltonian that needs the hidden bit

Three configurations, each connected to the other two, with the real symmetric
Hamiltonian `Hᵢⱼ = 1` for `i ≠ j` (the adjacency matrix of the complete graph `K₃`). Its
process is

  `Γᵢᵢ(t) = (5 + 4 cos 3t)/9`, `Γᵢⱼ(t) = (2 - 2 cos 3t)/9` (`i ≠ j`).

At `t = 2π/9` every entry is `1/3`: the walk mixes uniformly at that instant (instantaneous
uniform mixing on `K₃`, Ahmadi, Belk, Tamon and Wendler, arXiv:quant-ph/0209106). The
uniform `3 × 3` matrix is not orthostochastic, so:

* no real orthogonal matrix on the three configurations, let alone a one-parameter group,
  reproduces `Γ(2π/9)` (`not_exists_orthogonal_realization`);
* its division events are exactly the multiples of `2π/3` (`isDivisionEvent_iff`), by the
  general characterization `ISM.GenStochasticProcess.ofHamiltonian_isDivisionEvent_iff`;
* `H` is not gauge-equivalent to a purely imaginary matrix
  (`not_exists_gauge_imaginary`), although it is real. This is proved from the stochastic
  side. (Directly: the loop product `H₀₁ H₁₂ H₂₀ = 1` is gauge invariant, and is purely
  imaginary for `iS`.)

The hidden bit of `ISM.ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator` still realizes the
process, so in dimension `3` some extra real structure is necessary. Each ingredient is
known; the reading as a necessity of the hidden bit for indivisible processes is ours.

## References

* W. Ahmadi, R. Belk, C. Tamon and C. Wendler, *On mixing in continuous-time quantum walks
  on some circulant graphs*, arXiv:quant-ph/0209106.
* I. Bengtsson et al., *Birkhoff's polytope and unistochastic matrices, N = 3 and N = 4*,
  arXiv:math/0402325.
-/

@[expose] public section

open Matrix Complex

namespace ISM

namespace Triangle

/-- The Hamiltonian of the triangle: the adjacency matrix of the complete graph on three
configurations, `Hᵢⱼ = 1` for `i ≠ j`. It is real and symmetric. -/
def H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = j then 0 else 1

theorem H_isHermitian : H.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H]

/-- The evolution `exp(-itH)`, explicitly. `H` has eigenvalue `2` on `(1, 1, 1)` and `-1` on
its orthogonal complement. -/
theorem U_apply (t : ℝ) (i j : Fin 3) :
    hamiltonianEvolution H t i j =
      if i = j then (cexp (-(2 * t : ℂ) * I) + 2 * cexp ((t : ℂ) * I)) / 3
      else (cexp (-(2 * t : ℂ) * I) - cexp ((t : ℂ) * I)) / 3 := by
  set V : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 1; 1, -1, 0; 1, 0, -1]
  set W : Matrix (Fin 3) (Fin 3) ℂ := (1 / 3 : ℂ) • !![1, 1, 1; 1, -2, 1; 1, 1, -2]
  have h1 : V * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have h2 : W * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  let u : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨V, W, h1, h2⟩
  have hH : (-(t : ℂ) * I) • H =
      (u : Matrix (Fin 3) (Fin 3) ℂ) *
        diagonal ![-(2 * t : ℂ) * I, (t : ℂ) * I, (t : ℂ) * I] *
        (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, V, W, H, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal] <;> ring
  rw [hamiltonianEvolution, hH, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def,
    ← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> fin_cases j <;>
    simp [u, V, W, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal] <;> ring

/-- The process of the triangle. -/
noncomputable def process : GenStochasticProcess (Fin 3) :=
  GenStochasticProcess.ofHamiltonian H H_isHermitian

/-- `Γᵢᵢ(t) = (5 + 4 cos 3t)/9` and `Γᵢⱼ(t) = (2 - 2 cos 3t)/9` for `i ≠ j`. -/
theorem process_Γ (t : ℝ) (i j : Fin 3) :
    process.Γ t i j =
      if i = j then (5 + 4 * Real.cos (3 * t)) / 9 else (2 - 2 * Real.cos (3 * t)) / 9 := by
  have ea : cexp (-(2 * t : ℂ) * I) =
      ((Real.cos (2 * t) : ℝ) : ℂ) - ((Real.sin (2 * t) : ℝ) : ℂ) * I := by
    rw [neg_mul, ← neg_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.exp_mul_I]
    push_cast [Complex.cos_neg, Complex.sin_neg]; ring
  have eb : cexp ((t : ℂ) * I) = ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  have c2 := Real.cos_two_mul t
  have s2 := Real.sin_two_mul t
  have c3 := Real.cos_three_mul t
  have pyth := Real.sin_sq_add_cos_sq t
  rw [process, GenStochasticProcess.ofHamiltonian_Γ_apply, U_apply, ea, eb]
  split_ifs
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [c2, s2, c3]
    linear_combination (4 * (1 - Real.cos t) ^ 2 / 9) * pyth
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [c2, s2, c3]
    linear_combination ((2 * Real.cos t + 1) ^ 2 / 9) * pyth

/-- At `t = 2π/9` the triangle mixes uniformly: every entry of `Γ` is `1/3`. -/
theorem process_Γ_two_pi_div_nine :
    process.Γ (2 * Real.pi / 9) = Matrix.of fun _ _ => (1 / 3 : ℝ) := by
  have h : Real.cos (3 * (2 * Real.pi / 9)) = -(1 / 2) := by
    rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  ext i j
  rw [process_Γ, h, of_apply]
  split_ifs <;> norm_num

/-- `Γ(2π/9)` is not orthostochastic. -/
theorem not_isOrthostochastic_two_pi_div_nine :
    ¬ IsOrthostochastic (process.Γ (2 * Real.pi / 9)) := by
  rw [process_Γ_two_pi_div_nine]
  exact not_isOrthostochastic_uniform_three

/-- **The triangle needs the hidden bit:** no family of real orthogonal matrices on the
three configurations, a one-parameter group or not, has `Γ(t)` as its squared entries. -/
theorem not_exists_orthogonal_realization :
    ¬ ∃ O : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ t, O t ∈ orthogonalGroup (Fin 3) ℝ) ∧
      ∀ t i j, process.Γ t i j = O t i j ^ 2 :=
  fun ⟨O, hO, hΓ⟩ => not_isOrthostochastic_two_pi_div_nine ⟨O _, hO _, hΓ _⟩

/-- The real Hamiltonian of the triangle is not gauge-equivalent to a purely imaginary
matrix. -/
theorem not_exists_gauge_imaginary :
    ¬ ∃ (d : Fin 3 → ℂ) (S : Matrix (Fin 3) (Fin 3) ℝ), (∀ i, ‖d i‖ = 1) ∧
      ∀ i j, H i j = star (d i) * (I * S i j) * d j :=
  fun ⟨_, _, hd, hS⟩ => not_isOrthostochastic_two_pi_div_nine
    (isOrthostochastic_of_gauge H_isHermitian hd hS _)

/-- **The triangle's division events** are exactly the revival times, `cos 3t' = 1`, that is
the multiples of `2π/3`. -/
theorem isDivisionEvent_iff (t' : ℝ) :
    process.IsDivisionEvent t' ↔ 0 ≤ t' ∧ Real.cos (3 * t') = 1 := by
  rw [process, GenStochasticProcess.ofHamiltonian_isDivisionEvent_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i j => ?_⟩
  · have h00 := h 0 0
    rw [← process, process_Γ] at h00
    simp only [↓reduceIte] at h00
    rcases h00 with h00 | h00
    · nlinarith [Real.neg_one_le_cos (3 * t')]
    · linarith
  · rw [← process, process_Γ, h]
    split_ifs <;> norm_num

end Triangle

end ISM
