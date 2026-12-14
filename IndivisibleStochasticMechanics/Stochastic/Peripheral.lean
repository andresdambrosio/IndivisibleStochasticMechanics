/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A peripheral root of a finite stochastic matrix is a root of unity

Elementary maximum-modulus proof of the peripheral-spectrum restriction used
by Wolf and Pérez-García (arXiv:0901.2542). No irreducibility assumption.
Taking powers of a single column generates a finite orbit of a left eigenvector entry.
-/

@[expose] public section

open Matrix Complex Polynomial Finset

namespace ISM

variable {n : Type*} [Fintype n]

/-- A convex average on the boundary of a disk equals one of the averaged points. -/
theorem boundary_average (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (v : n → ℂ) (w : ℂ) (hm : ∀ i, ‖v i‖ ≤ ‖w‖)
    (he : ∑ i, v i * (p i : ℂ) = w) : ∃ i, v i = w := by
  by_contra! hn
  have ht (i : n) : (v i * star w).re < normSq w := by
    have a := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hm i)
    have b := normSq_pos.mpr (sub_ne_zero.mpr (hn i))
    rw [normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq] at b
    rw [normSq_eq_norm_sq, Complex.star_def]
    linarith
  have hn' : (univ : Finset n).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => (v i * star w).re) hn'
  have bound := sum_le_sum (s := univ) fun i hi => mul_le_mul_of_nonneg_right (hj i hi) (hp i)
  rw [← Finset.mul_sum, hs, mul_one] at bound
  have hw : (∑ i, (v i * star w).re * p i) = normSq w := by
    calc
      _ = ((∑ i, v i * (p i : ℂ)) * star w).re := by
        rw [Finset.sum_mul, re_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_right_comm]
        simp
      _ = _ := by rw [he, Complex.star_def, mul_conj, ofReal_re]
  exact (ht j).not_ge (hw ▸ bound)

variable [DecidableEq n] {M : Matrix n n ℝ}

/-- In dimension m a peripheral root has order at most m. -/
theorem stochastic_period (hM : M ∈ colStochastic ℝ n) {z : ℂ} (hz : ‖z‖ = 1)
    (he : eval₂ ofRealHom z M.charpoly = 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card n ∧ z^k = 1 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_vecMul_eq_zero_iff] at he
  obtain ⟨v, hv, he⟩ := he
  rw [vecMul_sub, sub_eq_zero] at he
  have hv' : v ᵥ* M.map ofRealHom = z • v := by
    rw [← he]
    ext i
    simp [scalar_apply, mul_comm]
  have step (k : ℕ) : v ᵥ* (M^k).map ofRealHom = z^k • v := by
    rw [Matrix.map_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hv', smul_smul, pow_succ]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun t => ‖v t‖) ⟨i, mem_univ i⟩
  have hj0 : v j ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le (hj i (mem_univ i)))
  have orbit (k : ℕ) : ∃ t, v t = z^k * v j := by
    have hk := Submonoid.pow_mem (colStochastic ℝ n) hM k
    refine boundary_average (fun t => (M^k) t j) (fun t => nonneg_of_mem_colStochastic hk)
      (sum_col_of_mem_colStochastic hk j) v _ (fun t => ?_) (congrFun (step k) j)
    simpa only [norm_mul, norm_pow, hz, one_pow, one_mul] using hj t (mem_univ t)
  choose f hf using orbit
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card n + 1) => f i.val) (by simp)
  wlog h : b.val < a.val generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  refine ⟨a.val - b.val, by omega, by omega, ?_⟩
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  apply mul_right_cancel₀ (pow_ne_zero b.val hne)
  rw [← pow_add, Nat.sub_add_cancel h.le, one_mul]
  apply mul_right_cancel₀ hj0
  rw [← hf, ← hf, show f a.val = f b.val from heq]

/-- Cayley–Hamilton applied to a scalar output signal. -/
theorem moment_zero (M : Matrix n n ℝ) (a b : n → ℝ) :
    ∑ k ∈ range (Fintype.card n + 1),
      (M.charpoly.coeff k : ℂ) * ((b ⬝ᵥ (M^k *ᵥ a) : ℝ) : ℂ) = 0 := by
  have h := congrArg (fun A : Matrix n n ℝ => b ⬝ᵥ (A *ᵥ a)) M.aeval_self_charpoly
  simp only [aeval_eq_sum_range, charpoly_natDegree_eq_dim, sum_mulVec, smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, zero_mulVec, dotProduct_zero] at h
  exact_mod_cast h

/-- Recover the complex exponential from two successive real readouts.
Only the first m+2 scalar samples are needed to force a characteristic root. -/
theorem root_of_samples (M : Matrix n n ℝ) (a b : n → ℝ) (u v z : ℂ)
    (samples : ∀ k ≤ Fintype.card n, z^k =
      u * ((b ⬝ᵥ (M^k *ᵥ a) : ℝ) : ℂ) + v * ((b ⬝ᵥ (M^(k+1) *ᵥ a) : ℝ) : ℂ)) :
    eval₂ ofRealHom z M.charpoly = 0 := by
  rw [eval₂_eq_sum_range, charpoly_natDegree_eq_dim]
  have h := moment_zero M (M *ᵥ a) b
  simp only [mulVec_mulVec, ← pow_succ] at h
  calc
    _ = u * (∑ k ∈ range (Fintype.card n + 1),
          (M.charpoly.coeff k : ℂ) * ((b ⬝ᵥ (M^k *ᵥ a) : ℝ) : ℂ)) +
        v * (∑ k ∈ range (Fintype.card n + 1),
          (M.charpoly.coeff k : ℂ) * ((b ⬝ᵥ (M^(k+1) *ᵥ a) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [samples k (Nat.le_of_lt_succ (mem_range.mp hk))]
      simp only [ofRealHom_eq_coe]
      ring
    _ = 0 := by rw [moment_zero, h]; ring

end ISM
