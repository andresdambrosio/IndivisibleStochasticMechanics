/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.IdentifiabilityLevels

/-!
# A three-level system fixed by its transition probabilities

An example for `Quantum/IdentifiabilityLevels`: on three configurations, take the levels
`0, 1, 4` (the Golomb ruler with three marks: the differences `1, 3, 4` are distinct, and the only
three that add up to zero are `1 + 3 - 4`, around the triangle) and the eigenvectors of the
reflection `1 - (2/3) J`, which have no zero entry. Then any Hermitian `H'` with the same
transition probabilities at every time is `D H D† + c` or `c - D H̄ D†`
(`ISM.RulerQutrit.forall_normSq_hamiltonianEvolution_eq_iff`). Nothing is assumed about the levels
of `H'`. The example is ours.

## Main results

* `ISM.RulerQutrit.V_mem_unitaryGroup`, `ISM.RulerQutrit.V_ne_zero`: the eigenvectors.
* `ISM.RulerQutrit.levels_gap`, `ISM.RulerQutrit.levels_triangle`: the levels are in general
  position.
* `ISM.RulerQutrit.forall_normSq_hamiltonianEvolution_eq_iff`: `Γ(t)` fixes `H`.
-/

@[expose] public section

open Matrix Complex

namespace ISM.RulerQutrit

/-- The eigenvectors: the columns of the reflection `1 - (2/3) J`, `J` the all-ones matrix. -/
noncomputable def V : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 3, -2 / 3, -2 / 3; -2 / 3, 1 / 3, -2 / 3; -2 / 3, -2 / 3, 1 / 3]

/-- The levels `0, 1, 4`, a Golomb ruler. -/
noncomputable def levels : Fin 3 → ℝ := ![0, 1, 4]

/-- The Hamiltonian `H = V diag(0, 1, 4) V†`. -/
noncomputable def H : Matrix (Fin 3) (Fin 3) ℂ :=
  V * diagonal (fun a => (levels a : ℂ)) * star V

theorem V_mem_unitaryGroup : V ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V, Matrix.mul_apply, Fin.sum_univ_three, star_apply, map_ofNat] <;>
    norm_num

theorem V_ne_zero (i a : Fin 3) : V i a ≠ 0 := by
  fin_cases i <;> fin_cases a <;> simp [V]

/-- The levels as integers. -/
theorem levels_eq (a : Fin 3) : levels a = ((![0, 1, 4] : Fin 3 → ℤ) a : ℝ) := by
  fin_cases a <;> simp [levels]

/-- The differences of the levels are distinct. -/
theorem levels_gap (a b c d : Fin 3) (hab : a ≠ b) (h : levels a - levels b = levels c - levels d) :
    a = c ∧ b = d := by
  have hz : ∀ a b c d : Fin 3, a ≠ b → (![0, 1, 4] : Fin 3 → ℤ) a - ![0, 1, 4] b =
      ![0, 1, 4] c - ![0, 1, 4] d → a = c ∧ b = d := by decide
  simp only [levels_eq] at h
  exact hz a b c d hab (by exact_mod_cast h)

/-- Three differences of the levels add up to zero only around a triangle. -/
theorem levels_triangle (a b c d e f : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h : levels a - levels b + (levels c - levels d) + (levels e - levels f) = 0) :
    (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a) := by
  have hz : ∀ a b c d e f : Fin 3, a ≠ b → c ≠ d → e ≠ f →
      (![0, 1, 4] : Fin 3 → ℤ) a - ![0, 1, 4] b + (![0, 1, 4] c - ![0, 1, 4] d) +
        (![0, 1, 4] e - ![0, 1, 4] f) = 0 →
      (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a) := by decide
  simp only [levels_eq] at h
  exact hz a b c d e f hab hcd hef (by exact_mod_cast h)

/-- **The transition probabilities fix `H`.** A Hermitian `H'` has the same `Γ(t)` as `H` at
every time iff `H' = D H D† + c` or `H' = c - D H̄ D†`. -/
theorem forall_normSq_hamiltonianEvolution_eq_iff {H' : Matrix (Fin 3) (Fin 3) ℂ}
    (hH' : H'.IsHermitian) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : Fin 3 → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∃ c : ℝ,
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1 ∨
        H' = (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d) :=
  forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels V_mem_unitaryGroup rfl hH'
    levels_gap levels_triangle V_ne_zero (a₀ := 0) (b₀ := 1) (c₀ := 2) (by decide) (by decide)
    (by decide)

end ISM.RulerQutrit
