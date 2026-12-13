/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Circuit
public import IndivisibleStochasticMechanics.Examples.Qubit
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Simulation error at readout

Operator norm controls total variation, uniformly over basis inputs.
Errors accumulate at most linearly under unitary repetition (Lloyd, 1996).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
namespace ISM.Simulation
variable {X : Type} [Fintype X] [DecidableEq X]

theorem column (A : Matrix X X ℂ) (j : X) : (∑ i, ‖A i j‖ ^ 2) ≤ ‖A‖ ^ 2 := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [mulVec, dotProduct] using h2

theorem readout (U V : unitaryGroup X ℂ) :
    colTV (normSqMatrix U.val) (normSqMatrix V.val) ≤ ‖U.val - V.val‖ := by
  refine colTV_le (norm_nonneg _) fun j => ?_
  let f := fun i => ‖U.val i j - V.val i j‖
  let g := fun i => ‖U.val i j‖ + ‖V.val i j‖
  have hf : ∑ i, f i ^ 2 ≤ ‖U.val - V.val‖ ^ 2 := column (U.val - V.val) j
  have hg : ∑ i, g i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * ‖U.val i j‖ ^ 2 + 2 * ‖V.val i j‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        unfold g
        nlinarith [sq_nonneg (‖U.val i j‖ - ‖V.val i j‖)]
      _ = 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          unitary_col_normSq_sum U.property, unitary_col_normSq_sum V.property]
        norm_num
  have hc := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
    (mul_le_mul hf hg (by positivity) (by positivity))
  apply div_le_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr
  refine le_trans (b := ∑ i, f i * g i) (Finset.sum_le_sum fun i _ => ?_) ?_
  · simp only [normSqMatrix, of_apply, f, g]
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖U.val i j‖ + ‖V.val i j‖)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity) |>.trans_eq
      (mul_comm _ _)
  · nlinarith [norm_nonneg (U.val - V.val)]

theorem repeat_error (U V : unitaryGroup X ℂ) (r : ℕ) :
    ‖(U ^ r).val - (V ^ r).val‖ ≤ r * ‖U.val - V.val‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    change ‖(U ^ r).val * U.val - (V ^ r).val * V.val‖ ≤ _
    rw [show (U ^ r).val * U.val - (V ^ r).val * V.val =
        ((U ^ r).val - (V ^ r).val) * U.val + (V ^ r).val * (U.val - V.val) by
          rw [sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact add_le_add_left ih _

theorem exact_steps (H : Matrix X X ℂ) (t : ℝ) (r : ℕ) :
    hamiltonianEvolution H (r * t) = hamiltonianEvolution H t ^ r := by
  induction r with
  | zero => simp [hamiltonianEvolution_zero]
  | succ r ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hamiltonianEvolution_add, ih, pow_succ]

theorem qubit (t : ℝ) (r : ℕ) : Qubit.U (r * t) = Qubit.U t ^ r := by
  simp_rw [Qubit.U_eq_hamiltonianEvolution, exact_steps]

open NormedSpace
variable [Nonempty X]

theorem remainder (A : Matrix X X ℂ) (h : ‖A‖ ≤ 1 / 2) :
    ‖exp A - 1 - A‖ ≤ 2 * ‖A‖ ^ 2 := by
  let f := fun n : ℕ => (n.factorial : ℂ)⁻¹ • A ^ n
  have hf : Summable f := expSeries_summable' A
  have hn : Summable fun n => ‖f (n + 2)‖ :=
    (summable_nat_add_iff 2).mpr (norm_expSeries_summable' (𝕂 := ℂ) A)
  have hs : exp A - 1 - A = ∑' n, f (n + 2) := by
    rw [exp_eq_tsum ℂ]
    change (∑' n, f n) - 1 - A = _
    rw [← hf.sum_add_tsum_nat_add 2]
    have he : ∑ i ∈ Finset.range 2, f i = 1 + A := by simp [Finset.sum_range_succ, f]
    rw [he]
    abel
  rw [hs]
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum ?_ (hg.mul_right (‖A‖ ^ 2))).trans ?_)
  · intro n
    simp only [f, norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_pos (n + 2)
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans ?_
    refine (norm_pow_le A _).trans ?_
    rw [pow_add]
    gcongr
  · rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

theorem split_error (A B : Matrix X X ℂ) (h : ‖A‖ + ‖B‖ ≤ 1 / 2)
    (hu : exp B ∈ unitaryGroup X ℂ) :
    ‖exp (A + B) - exp A * exp B‖ ≤ 5 * (‖A‖ + ‖B‖) ^ 2 := by
  have ha := remainder A (by linarith [norm_nonneg B])
  have hb := remainder B (by linarith [norm_nonneg A])
  have hab := remainder (A + B) ((norm_add_le _ _).trans h)
  have hb' : ‖exp B - 1‖ ≤ 2 * ‖B‖ := by
    have hs := norm_sub_le (exp B - 1 - B) (-B)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hs
    nlinarith [norm_nonneg B, norm_nonneg A]
  have hu' : ‖(exp A - 1 - A) * exp B‖ = ‖exp A - 1 - A‖ :=
    CStarRing.norm_mul_coe_unitary _ ⟨_, hu⟩
  rw [show exp (A + B) - exp A * exp B =
      exp (A + B) - 1 - (A + B) - (exp A - 1 - A) * exp B -
      (exp B - 1 - B) - A * (exp B - 1) by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (norm_mul_le _ _)).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  rw [hu']
  nlinarith [mul_le_mul_of_nonneg_left hb' (norm_nonneg A),
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2,
    mul_nonneg (norm_nonneg A) (norm_nonneg B)]

/-- A single product-formula step, in matrix product order. -/
noncomputable def step (L : List (Matrix X X ℂ)) (t : ℝ) : Matrix X X ℂ :=
  (L.map (fun H => hamiltonianEvolution H t)).prod

omit [Nonempty X] in
theorem step_mem (L : List (Matrix X X ℂ)) (t : ℝ) (hh : ∀ H ∈ L, H.IsHermitian) :
    step L t ∈ unitaryGroup X ℂ := by
  induction L with
  | nil => simp [step]
  | cons H L ih =>
    exact mul_mem (hamiltonianEvolution_mem_unitaryGroup (hh H (by simp)) t)
      (ih fun A h => hh A (by simp [h]))

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem sum_hermitian (L : List (Matrix X X ℂ)) (hh : ∀ H ∈ L, H.IsHermitian) :
    L.sum.IsHermitian := by
  induction L with
  | nil => simp
  | cons H L ih =>
    rw [List.sum_cons]
    exact (hh H (by simp)).add (ih fun A h => hh A (by simp [h]))

theorem step_bound (L : List (Matrix X X ℂ)) (t : ℝ) (hh : ∀ H ∈ L, H.IsHermitian)
    (ht : |t| * (L.map norm).sum ≤ 1 / 2) :
    ‖hamiltonianEvolution L.sum t - step L t‖ ≤
      L.length * (5 * (|t| * (L.map norm).sum) ^ 2) := by
  induction L with
  | nil => simp [step, hamiltonianEvolution]
  | cons H L ih =>
    have hh' : ∀ A ∈ L, A.IsHermitian := fun A h => hh A (by simp [h])
    let c := -(t : ℂ) * Complex.I
    have hc : ‖c‖ = |t| := by simp [c]
    have hsum : ‖L.sum‖ ≤ (L.map norm).sum := by
      clear ih hh ht hh'
      induction L with
      | nil => simp
      | cons A L ih =>
        simp only [List.sum_cons, List.map_cons]
        exact (norm_add_le _ _).trans (add_le_add_right ih _)
    have hl : 0 ≤ (L.map norm).sum := le_trans (norm_nonneg _) hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ht ⊢
    have hm : |t| * (L.map norm).sum ≤ |t| * (‖H‖ + (L.map norm).sum) := by gcongr; simp
    have hx : ‖c • H‖ + ‖c • L.sum‖ ≤ |t| * (‖H‖ + (L.map norm).sum) := by
      rw [norm_smul, norm_smul, hc, mul_add]
      gcongr
    have hs := split_error (c • H) (c • L.sum) (hx.trans ht)
      (hamiltonianEvolution_mem_unitaryGroup (sum_hermitian L hh') t)
    rw [← smul_add] at hs
    let U : unitaryGroup X ℂ := ⟨_, hamiltonianEvolution_mem_unitaryGroup (hh H (by simp)) t⟩
    change ‖hamiltonianEvolution (H + L.sum) t - U.val * step L t‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U.val * hamiltonianEvolution L.sum t) _).trans ?_
    rw [← mul_sub, CStarRing.norm_coe_unitary_mul, add_mul, one_mul, add_comm (_ * _) (5 * _)]
    refine add_le_add (hs.trans ?_) ((ih hh' (hm.trans ht)).trans ?_)
    · gcongr
    · gcongr

theorem simulate (L : List (Matrix X X ℂ)) (t : ℝ) (r : ℕ) (hh : ∀ H ∈ L, H.IsHermitian)
    (ht : |t| * (L.map norm).sum ≤ 1 / 2) :
    colTV (normSqMatrix (hamiltonianEvolution L.sum (r * t))) (normSqMatrix (step L t ^ r)) ≤
      r * (L.length * (5 * (|t| * (L.map norm).sum) ^ 2)) := by
  let U : unitaryGroup X ℂ :=
    ⟨_, hamiltonianEvolution_mem_unitaryGroup (sum_hermitian L hh) t⟩
  let V : unitaryGroup X ℂ := ⟨_, step_mem L t hh⟩
  rw [exact_steps]
  exact (readout (U ^ r) (V ^ r)).trans ((repeat_error U V r).trans
    (mul_le_mul_of_nonneg_left (step_bound L t hh ht) (by positivity)))

/-- To target ε use r slices, each with one exponential per supplied term. -/
theorem precision (L : List (Matrix X X ℂ)) (T ε : ℝ) (r : ℕ) (hr : 0 < r)
    (hh : ∀ H ∈ L, H.IsHermitian)
    (hs : 2 * (|T| * (L.map norm).sum) ≤ r)
    (he : 5 * L.length * (|T| * (L.map norm).sum) ^ 2 ≤ ε * r) :
    colTV (normSqMatrix (hamiltonianEvolution L.sum T))
      (normSqMatrix (step L (T / r) ^ r)) ≤ ε := by
  have hr' : (0 : ℝ) < r := by positivity
  have ht : |T / r| * (L.map norm).sum ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hr', div_mul_eq_mul_div, div_le_iff₀ hr']
    linarith
  have h := simulate L (T / r) r hh ht
  rw [mul_div_cancel₀ _ hr'.ne', abs_div, abs_of_pos hr'] at h
  apply h.trans
  field_simp
  nlinarith only [he]

end ISM.Simulation
