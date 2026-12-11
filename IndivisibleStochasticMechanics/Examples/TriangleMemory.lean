/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.Triangle
public import IndivisibleStochasticMechanics.Quantum.Memory

/-!
# The memory of the triangle

`Quantum/Memory` reduces the memory a process needs beyond `Γ`, for a fixed future, to the
observables that future can see, `ISM.futureObservables`. Here we compute them for the
triangle (`Examples/Triangle`, `H = J - 1` on three configurations).

The answer (`ISM.Triangle.trace_mul_eq_zero_iff`): the future of the triangle sees every
direction except the span of the cyclic shift `C = ISM.Triangle.shift` (`Cᵢⱼ = 1` iff
`j = i + 1` mod 3) and its inverse `Cᵀ`. In Hermitian terms, it never sees two
observables: the energy `H = C + Cᵀ` and the circulation `i(C - Cᵀ)`, which tells the two
ways around the triangle apart. Both are conserved and have zero diagonal, so `ISM.trace_mul_eq_zero_of_commute` gives one direction;
the other is the computation here.

So two Born representations have the same future under the triangle's dynamics if and only
if, for each initial configuration `j`, their conditioned states differ only along `C` and
`Cᵀ` (`ISM.Triangle.forall_normSq_mul_eq_iff`). Of the `6` real off-diagonal numbers of each
`ρⱼ`, the future needs `4` and never sees `2`. For the qubit under `σₓ` the count is `1` and
`1`, and the invisible direction is again the energy.

The proof writes `U(t) = e^{it} 1 + β(t) J`, so `(U X U†)ᵢᵢ` involves only `Xᵢᵢ`, the
row and column sums of `X` and its total, with coefficients in `z = e^{3it}`; the times
`t = 0`, `π/3`, `π/6` (`z = 1, -1, i`) separate them. The computation is elementary; the
reading as the minimal memory of an indivisible process is ours.

## Main results

* `ISM.Triangle.trace_mul_eq_zero_iff`: the invisible directions are `span {C, Cᵀ}`.
* `ISM.Triangle.forall_normSq_mul_eq_iff`: same future iff each `ρ'ⱼ - ρⱼ ∈ span {C, Cᵀ}`.
* `ISM.Triangle.H_eq`: `H = C + Cᵀ`, so the energy is one of them.
-/

@[expose] public section

open Matrix Complex

namespace ISM

namespace Triangle

/-- The cyclic shift on the three configurations: `Cᵢⱼ = 1` if `j = i + 1` (mod 3). -/
def shift : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if j = i + 1 then 1 else 0

/-- The Hamiltonian is the shift plus its inverse: `H = C + Cᵀ`. -/
theorem H_eq : H = shift + shiftᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H, shift]

/-- `U(t) = e^{it} 1 + β(t) J`, with `J` the all-ones matrix and
`β(t) = (e^{-2it} - e^{it})/3`. -/
theorem U_eq (t : ℝ) : hamiltonianEvolution H t =
    cexp ((t : ℂ) * I) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      ((cexp (-(2 * t : ℂ) * I) - cexp ((t : ℂ) * I)) / 3) •
        (Matrix.of fun _ _ => 1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  rw [U_apply]
  split_ifs with h
  · subst h; simp; ring
  · simp [one_apply_ne h]

/-- The diagonal of `M X M†` for `M = α 1 + β J`: only `Xᵢᵢ`, the row and column sums of `X`
and its total sum enter. -/
theorem diag_formula (α β : ℂ) (M X : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : M = α • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      β • (Matrix.of fun _ _ => 1 : Matrix (Fin 3) (Fin 3) ℂ)) (i : Fin 3) :
    (M * X * Mᴴ) i i =
      α * star α * X i i + α * star β * ∑ k, X i k + β * star α * ∑ k, X k i +
        β * star β * ∑ k, ∑ l, X k l := by
  subst hM
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply] <;> ring

/-- The future's view of `X`: `(U(t) X U(t)†)ᵢᵢ` in terms of `z = e^{3it}`. -/
theorem key (X : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (t : ℝ) :
    (hamiltonianEvolution H t * X * (hamiltonianEvolution H t)ᴴ) i i =
      X i i + (cexp (3 * ((t : ℂ) * I)) - 1) / 3 * ∑ k, X i k +
        (cexp (3 * (-((t : ℂ) * I))) - 1) / 3 * ∑ k, X k i +
        (2 - cexp (3 * ((t : ℂ) * I)) - cexp (3 * (-((t : ℂ) * I)))) / 9 *
          ∑ k, ∑ l, X k l := by
  rw [diag_formula _ _ _ X (U_eq t)]
  set w := cexp ((t : ℂ) * I)
  set v := cexp (-((t : ℂ) * I))
  have hw : star w = v := by
    simp only [w, v, Complex.star_def, ← Complex.exp_conj]; simp
  have hv : star v = w := by rw [← hw, star_star]
  have hb : cexp (-(2 * t : ℂ) * I) = v ^ 2 := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : cexp (3 * ((t : ℂ) * I)) = w ^ 3 := by
    rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
  have h3' : cexp (3 * (-((t : ℂ) * I))) = v ^ 3 := by
    rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hwv : w * v = 1 := by simp only [w, v, ← Complex.exp_add]; simp
  rw [hb, h3, h3']
  have e1 : star ((v ^ 2 - w) / 3) = (w ^ 2 - v) / 3 := by
    simp [star_div₀, hw, hv, star_pow]
  rw [e1, hw]
  linear_combination (X i i - (∑ k, X i k) / 3 - (∑ k, X k i) / 3 +
    (∑ k, ∑ l, X k l) * (w * v + 2) / 9) * hwv


/-- `z = -1` at `t = π/3`. -/
theorem cexp_three_pi_div_three : cexp (3 * (((Real.pi / 3 : ℝ) : ℂ) * I)) = -1 := by
  rw [show 3 * (((Real.pi / 3 : ℝ) : ℂ) * I) = Real.pi * I by push_cast; ring, exp_pi_mul_I]

theorem cexp_three_neg_pi_div_three : cexp (3 * (-(((Real.pi / 3 : ℝ) : ℂ) * I))) = -1 := by
  rw [show 3 * (-(((Real.pi / 3 : ℝ) : ℂ) * I)) = -(Real.pi * I) by push_cast; ring,
    exp_neg_pi_mul_I]

/-- `z = i` at `t = π/6`. -/
theorem cexp_three_pi_div_six : cexp (3 * (((Real.pi / 6 : ℝ) : ℂ) * I)) = I := by
  rw [show 3 * (((Real.pi / 6 : ℝ) : ℂ) * I) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem cexp_three_neg_pi_div_six : cexp (3 * (-(((Real.pi / 6 : ℝ) : ℂ) * I))) = -I := by
  rw [show 3 * (-(((Real.pi / 6 : ℝ) : ℂ) * I)) = -(3 * (((Real.pi / 6 : ℝ) : ℂ) * I)) by ring,
    Complex.exp_neg, cexp_three_pi_div_six, Complex.inv_I]

/-- **What the triangle's future never sees.** A matrix `X` is orthogonal to every
observable the triangle's future reveals if and only if it is a combination of the cyclic
shift `C` and its inverse `Cᵀ`. Hermitian combinations: the energy `H = C + Cᵀ` and the circulation
`i(C - Cᵀ)`. -/
theorem trace_mul_eq_zero_iff (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∃ p q : ℂ, X = p • shift + q • shiftᵀ := by
  constructor
  · intro h
    have E : ∀ t i, (hamiltonianEvolution H t * X * (hamiltonianEvolution H t)ᴴ) i i = 0 := by
      intro t i
      rw [← trace_conjTranspose_single_mul]
      exact h _ (Submodule.subset_span ⟨_, ⟨t, rfl⟩, i, rfl⟩)
    have E0 : ∀ i, X i i = 0 := fun i => by
      have := (key X i 0).symm.trans (E 0 i); norm_num at this; exact this
    have E1 := fun i => (key X i (Real.pi / 3)).symm.trans (E _ i)
    have E2 := fun i => (key X i (Real.pi / 6)).symm.trans (E _ i)
    simp only [cexp_three_pi_div_three, cexp_three_neg_pi_div_three, cexp_three_pi_div_six,
      cexp_three_neg_pi_div_six, Fin.sum_univ_three] at E1 E2
    have RC : ∀ i, ∑ k, X i k = (∑ k, ∑ l, X k l) / 3 ∧
        ∑ k, X k i = (∑ k, ∑ l, X k l) / 3 := by
      intro i
      have a := E0 i
      have b := E1 i
      have c := E2 i
      have hu : I * (∑ k, X i k - (∑ k, ∑ l, X k l) / 3) = 0 := by
        simp only [Fin.sum_univ_three] at a b c ⊢
        linear_combination (3 / 2) * c - (3 / 4) * (I + 1) * b + (3 / 4 * (I + 1) - 3 / 2) * a
      have hu' := (mul_eq_zero.1 hu).resolve_left I_ne_zero
      refine ⟨by linear_combination hu', ?_⟩
      simp only [Fin.sum_univ_three] at a b hu' ⊢
      linear_combination (3 / 2) * a - (3 / 2) * b - hu'
    obtain ⟨r0, c0⟩ := RC 0
    obtain ⟨r1, c1⟩ := RC 1
    obtain ⟨r2, c2⟩ := RC 2
    have a0 := E0 0; have a1 := E0 1; have a2 := E0 2
    simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
    refine ⟨X 0 1, X 0 2, ?_⟩
    have x21 : X 2 1 = X 0 2 := by linear_combination c1 - r0 - a1 + a0
    have x20 : X 2 0 = X 0 1 := by linear_combination r2 - r0 - x21 - a2 + a0
    have x10 : X 1 0 = X 0 2 := by linear_combination c0 - r0 - x20 - a0 + a0
    have x12 : X 1 2 = X 0 1 := by linear_combination r1 - r0 - x10 - a1 + a0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift, a0, a1, a2, x21, x20, x10, x12]
  · rintro ⟨p, q, rfl⟩
    refine trace_mul_eq_zero_of_commute ?_ ?_ ?_
    · rintro _ ⟨t, rfl⟩; exact hamiltonianEvolution_mem_unitaryGroup H_isHermitian t
    · rintro _ ⟨t, rfl⟩
      rw [U_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [shift, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · intro i; fin_cases i <;> simp [shift]

/-- **The memory of the triangle.** Two Born representations `A`, `A'` give the same
`|U(t) A|²` at every `t` under the triangle's dynamics if and only if, for each initial
configuration `j`, the conditioned states differ by a combination of the cyclic shift and
its inverse. -/
theorem forall_normSq_mul_eq_iff (A A' : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ j, ∃ p q : ℂ, bornDensity A' (Pi.single j 1) - bornDensity A (Pi.single j 1) =
        p • shift + q • shiftᵀ := by
  have e : (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ U ∈ Set.range (hamiltonianEvolution H), ∀ i j,
        ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2 := by
    simp
  rw [e, forall_normSq_mul_eq_iff_futureObservables]
  refine forall_congr' fun j => ?_
  rw [← trace_mul_eq_zero_iff]
  refine forall₂_congr fun X _ => ?_
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero, eq_comm]

end Triangle

end ISM
