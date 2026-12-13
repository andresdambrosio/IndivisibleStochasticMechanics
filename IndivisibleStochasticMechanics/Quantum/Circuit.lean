/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Collapse
public import IndivisibleStochasticMechanics.Quantum.UnitaryProcess
public import IndivisibleStochasticMechanics.Stochastic.ApproxDivision

/-!
# Finite circuits as stochastic processes

A list stores gates in execution order. The integer clock counts completed gates.
Holding the last prefix between boundaries lets us reuse the real-time definition of
division events. No physical interpolation through a gate is assumed.

For two gates that mix all basis inputs uniformly and then undo the mixing,
the exact division defect at the first boundary is `1 - 1/N`. The proof compares
a point mass with a common output distribution (Le Cam deficiency, ch. 10 and 18).
-/

@[expose] public section

open Matrix Kronecker

namespace ISM.Circuit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Product of the first k gates, with the first gate acting on the right. -/
noncomputable def prefixMatrix (gates : List (unitaryGroup n ℂ)) (k : ℕ) :
    Matrix n n ℂ := ((gates.take k).reverse.prod : unitaryGroup n ℂ).val

theorem prefixMatrix_append (a b : List (unitaryGroup n ℂ)) :
    prefixMatrix (a ++ b) (a.length + b.length) =
      prefixMatrix b b.length * prefixMatrix a a.length := by
  simp [prefixMatrix, ← List.length_append, List.prod_append]

/-- Apply one gate at each positive integer and hold the output after the circuit ends. -/
noncomputable def evolution (gates : List (unitaryGroup n ℂ)) (t : ℝ) : Matrix n n ℂ :=
  prefixMatrix gates ⌊t⌋₊

theorem evolution_mem (gates : List (unitaryGroup n ℂ)) (t : ℝ) :
    evolution gates t ∈ unitaryGroup n ℂ := ((gates.take ⌊t⌋₊).reverse.prod).property

@[simp] theorem evolution_zero (gates : List (unitaryGroup n ℂ)) :
    evolution gates 0 = 1 := by simp [evolution, prefixMatrix]

/-- Born probabilities of the accumulated unitary for every basis input. -/
noncomputable def process (gates : List (unitaryGroup n ℂ)) : GenStochasticProcess n :=
  GenStochasticProcess.ofUnitary (evolution gates) (evolution_mem gates) (evolution_zero gates)

theorem process_nat (gates : List (unitaryGroup n ℂ)) (k : ℕ) :
    (process gates).Γ k = normSqMatrix (prefixMatrix gates k) := by
  change normSqMatrix (prefixMatrix gates ⌊(k : ℝ)⌋₊) = _
  rw [Nat.floor_natCast]

theorem process_after (gates : List (unitaryGroup n ℂ)) {t : ℝ}
    (ht : gates.length ≤ t) :
    (process gates).Γ t = normSqMatrix (prefixMatrix gates gates.length) := by
  change normSqMatrix (prefixMatrix gates ⌊t⌋₊) = _
  simp [prefixMatrix, List.take_of_length_le (Nat.le_floor ht)]

/-- A cut divides the process exactly when every later prefix factors through it. -/
theorem division_iff (gates : List (unitaryGroup n ℂ)) (k : ℕ) :
    (process gates).IsDivisionEvent k ↔
      ∀ l : ℕ, k ≤ l → ∃ Δ ∈ colStochastic ℝ n,
        normSqMatrix (prefixMatrix gates l) = Δ * normSqMatrix (prefixMatrix gates k) := by
  constructor
  · rintro ⟨_, Δ, hΔ⟩ l hl
    obtain ⟨hs, he⟩ := hΔ l (by exact_mod_cast hl)
    exact ⟨Δ l, hs, by simpa only [process_nat] using he⟩
  · intro h
    choose! Δ hΔ using h
    refine ⟨by positivity, fun t => Δ ⌊t⌋₊, fun t ht => ?_⟩
    rw [process_nat]
    exact hΔ _ (Nat.le_floor ht)

theorem evolution_pair_one (A B : unitaryGroup n ℂ) :
    evolution [A, B] 1 = A.val := by simp [evolution, prefixMatrix]

theorem evolution_pair_two (A B : unitaryGroup n ℂ) :
    evolution [A, B] 2 = B.val * A.val := by norm_num [evolution, prefixMatrix]

/-- Total variation from a point mass is the probability of missing its location. -/
private theorem tv_point {Q : Matrix n n ℝ} (hQ : Q ∈ colStochastic ℝ n) (j : n) :
    (∑ i, |(1 : Matrix n n ℝ) i j - Q i j|) / 2 = 1 - Q j j := by
  have he (i : n) : |(1 : Matrix n n ℝ) i j - Q i j| =
      Q i j + if i = j then 1 - 2 * Q j j else 0 := by
    by_cases h : i = j
    · subst i
      rw [Matrix.one_apply_eq, abs_of_nonneg (sub_nonneg.mpr
        (le_one_of_mem_colStochastic hQ)), ite_eq_left rfl]
      ring
    · simp [h, abs_of_nonneg (nonneg_of_mem_colStochastic hQ)]
  simp_rw [he]
  rw [Finset.sum_add_distrib, sum_col_of_mem_colStochastic hQ]
  simp
  ring

/-- Exact defect for a uniform first gate followed by its inverse. -/
theorem flat_return_defect [Nonempty n] (A B : unitaryGroup n ℂ)
    (hflat : ∀ i j, normSqMatrix A.val i j = 1 / (Fintype.card n : ℝ))
    (hreturn : B.val * A.val = 1) :
    (process [A, B]).divisionDefect 1 = 1 - 1 / (Fintype.card n : ℝ) := by
  let P := process [A, B]
  have hcard : (0 : ℝ) < Fintype.card n := by positivity
  have hm : P.Γ 1 = normSqMatrix A.val := by
    change normSqMatrix (evolution [A, B] 1) = _
    rw [evolution_pair_one]
  have hf (t : ℝ) (ht : 2 ≤ t) : P.Γ t = 1 := by
    have hlen : (([A, B].length : ℕ) : ℝ) ≤ t := by simpa using ht
    rw [show P = process [A, B] from rfl, process_after _ hlen]
    change normSqMatrix (B.val * (A.val * 1)) = 1
    rw [Matrix.mul_one, hreturn, normSqMatrix_one]
  have hc : 0 ≤ 1 - 1 / (Fintype.card n : ℝ) := by
    exact sub_nonneg.mpr ((div_le_one hcard).mpr (by exact_mod_cast Fintype.card_pos (α := n)))
  apply le_antisymm
  -- The identity postprocessing attains the upper bound at every later time.
  · refine P.divisionDefect_le hc fun t ht => ?_
    refine (P.factorDefect_le (one_mem _)).trans ?_
    rw [one_mul]
    by_cases h : 2 ≤ t
    · rw [hf t h]
      refine colTV_le hc fun j => ?_
      rw [tv_point (P.stochastic 1 zero_le_one), hm, hflat]
    · have he : P.Γ t = P.Γ 1 := by
        change normSqMatrix (prefixMatrix [A, B] ⌊t⌋₊) = _
        have hfloor : ⌊t⌋₊ = 1 := by
          rw [Nat.floor_eq_iff' (by decide : (1 : ℕ) ≠ 0)]
          norm_num
          exact ⟨ht, lt_of_not_ge h⟩
        rw [hfloor, hm]
        simp [prefixMatrix]
      rw [he, colTV_eq_zero_iff.mpr rfl]
      exact hc
  -- At time 2 all postprocessed columns agree. Average the errors over the inputs.
  · refine le_trans ?_ (P.factorDefect_le_divisionDefect zero_le_one
      (show (1 : ℝ) ≤ 2 by norm_num))
    obtain ⟨Δ, hΔ, he⟩ := P.exists_colTV_eq_factorDefect 1 2
    rw [← he, hf 2 le_rfl]
    let Q := Δ * P.Γ 1
    have hQ : Q ∈ colStochastic ℝ n := mul_mem hΔ (P.stochastic 1 zero_le_one)
    obtain ⟨k⟩ := ‹Nonempty n›
    have heq (j : n) : Q j j = Q j k := by simp [Q, Matrix.mul_apply, hm, hflat]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => le_colTV 1 Q j)
    simp_rw [tv_point hQ, heq] at hsum
    rw [Finset.sum_sub_distrib, sum_col_of_mem_colStochastic hQ] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    apply le_of_mul_le_mul_left _ hcard
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hcard.ne']
    exact hsum


/-- Run A on wire zero and B on the remaining wires of a bit-string register. -/
noncomputable def onHead {n : ℕ} (A : unitaryGroup (Fin 2) ℂ)
    (B : unitaryGroup (Fin n → Fin 2) ℂ) : unitaryGroup (Fin (n + 1) → Fin 2) ℂ :=
  let e := (Fin.consEquiv (n := n) (fun _ => Fin 2)).symm
  ⟨(A.val ⊗ₖ B.val).submatrix e e,
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary A.property B.property)⟩

theorem onHead_mul {n : ℕ} (A C : unitaryGroup (Fin 2) ℂ)
    (B D : unitaryGroup (Fin n → Fin 2) ℂ) :
    (onHead A B).val * (onHead C D).val =
      (onHead (A * C) (B * D)).val := by
  simp [onHead, ← mul_kronecker_mul]

end ISM.Circuit
