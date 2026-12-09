/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Indivisible

/-!
# Identical particles

Two identical particles hopping on the sites `n` have, as configurations, **unordered
pairs** of sites: `Sym2 n` for bosons, and the pairs of *distinct* sites (`FermiConfig n`) for
fermions. Labels are not part of the configuration: this is the configuration-space view of
identical particles of Leinaas and Myrheim (1977), and it fits Barandes' framework, where a
system is described by its configurations alone (arXiv:2302.10778).

If each particle alone evolves by the unitary `U`, the two-particle amplitude from `{k, l}`
to `{i, j}` is the (anti)symmetrized product `Uᵢₖ Uⱼₗ ± Uᵢₗ Uⱼₖ`, a permanent or a
determinant of a `2 × 2` minor. We take its squared modulus, with the usual normalization
for doubly occupied sites, as the transition probability, and prove that the result is a
**stochastic** matrix: a generalized stochastic process on the configurations of
indistinguishable particles. For fermions, the diagonal is excluded and its amplitude vanishes
anyway: Pauli exclusion.

## Main results

* `ISM.fermiMatrix_mem_colStochastic`, `ISM.boseMatrix_mem_colStochastic`.
* `ISM.fermiProcess`, `ISM.boseProcess`: the two-particle processes of a one-particle
  unitary family.
* `ISM.boseMatrixN_mem_colStochastic`, `ISM.boseProcessN`: `N` bosons, with transition
  probabilities `|perm U[q, p]|² / (#Stab q · #Stab p)` (permanents; the stabilizer sizes are
  the products of occupation factorials, a fact we do not formalize), via an orbit-counting
  argument.
* `ISM.slaterMatrix_mem_colStochastic`, `ISM.slaterProcess`: `N` fermions, with transition
  probabilities `|det U[S, T]|²` (Slater determinants). The proof sums over ordered tuples
  and uses unitarity, without the Cauchy–Binet formula, which Mathlib lacks.

The formulas are textbook second quantization restricted to two particles; the
stochastic reading and the formalization are ours. Why only these two symmetry types
occur is still open.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
* J. M. Leinaas and J. Myrheim, *On the theory of identical particles*, Nuovo Cimento B 37,
  1 (1977).
-/

@[expose] public section

open Finset Matrix

namespace ISM

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- Summing a symmetric function over unordered pairs of distinct points counts each ordered
pair once: `2 ∑_{i<j} f = ∑_{i ≠ j} f`. -/
theorem two_mul_sum_lt {f : n → n → ℝ} (hf : ∀ i j, f i j = f j i) :
    2 * ∑ p ∈ (univ : Finset (n × n)) with p.1 < p.2, f p.1 p.2 =
      ∑ p ∈ (univ : Finset (n × n)) with p.1 ≠ p.2, f p.1 p.2 := by
  have h1 : ∑ p ∈ (univ : Finset (n × n)) with p.1 < p.2, f p.1 p.2 =
      ∑ p ∈ (univ : Finset (n × n)) with p.2 < p.1, f p.1 p.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h2 : (univ : Finset (n × n)).filter (fun p => p.1 ≠ p.2) =
      (univ.filter fun p : n × n => p.1 < p.2) ∪ (univ.filter fun p : n × n => p.2 < p.1) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ne_iff_lt_or_gt
  rw [h2, sum_union, ← h1]
  · ring
  · rw [disjoint_filter]; intro p _ h h'; exact lt_asymm h h'

/-- Sum over the unordered pairs of distinct points. -/
theorem sum_not_isDiag_lift {f : n → n → ℝ} (hf : ∀ i j, f i j = f j i) :
    2 * ∑ z : {z : Sym2 n // ¬ z.IsDiag}, Sym2.lift ⟨f, hf⟩ z.1 =
      ∑ i, ∑ j, if i = j then 0 else f i j := by
  rw [← Finset.sum_subtype (univ.filter fun z : Sym2 n => ¬ z.IsDiag) (by simp),
    ← Finset.sym2_univ, sum_sym2_filter_not_isDiag]
  simp only [Sym2.lift_mk]
  have h : (univ : Finset n).offDiag.filter (fun p => p.1 < p.2) =
      (univ : Finset (n × n)).filter (fun p => p.1 < p.2) := by
    ext p; simp only [mem_filter, mem_offDiag, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  rw [h, two_mul_sum_lt hf, Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

open Matrix

/-- Columns of a unitary are orthonormal. -/
theorem unitary_col_inner {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (k l : n) :
    ∑ i, star (U i k) * U i l = if k = l then 1 else 0 := by
  have := congr_fun (congr_fun (mem_unitaryGroup_iff'.mp hU) k) l
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- The two-particle column norms: for `|s| = 1`,
`∑ᵢⱼ |Uᵢₖ Uⱼₗ + s Uᵢₗ Uⱼₖ|² = 2 + (s + s̄) δₖₗ`. -/
theorem sum_norm_sq_two (U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) (s : ℂ)
    (hs : s * star s = 1) (k l : n) :
    ((∑ i, ∑ j, ‖U i k * U j l + s * (U i l * U j k)‖ ^ 2 : ℝ) : ℂ) =
      2 + (s + star s) * (if k = l then 1 else 0) := by
  have h1 := unitary_col_inner hU
  have e : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = star z * z := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
  push_cast
  simp_rw [e]
  simp_rw [star_add, star_mul, add_mul, mul_add, Finset.sum_add_distrib]
  have F : ∀ (c : ℂ) (f g : n → ℂ) (X : n → n → ℂ), (∀ i j, X i j = c * f i * g j) →
      ∑ i, ∑ j, X i j = c * (∑ i, f i) * ∑ j, g j := by
    intro c f g X hX
    simp only [hX, ← Finset.mul_sum, ← Finset.sum_mul]
  have a1 := F 1 (fun i => star (U i k) * U i k) (fun j => star (U j l) * U j l)
    (fun i j => star (U j l) * star (U i k) * (U i k * U j l)) fun i j => by ring
  have a2 := F s (fun i => star (U i k) * U i l) (fun j => star (U j l) * U j k)
    (fun i j => star (U j l) * star (U i k) * (s * (U i l * U j k))) fun i j => by ring
  have a3 := F (star s) (fun i => star (U i l) * U i k) (fun j => star (U j k) * U j l)
    (fun i j => star (s * (U i l * U j k)) * (U i k * U j l)) fun i j => by
      simp only [star_mul]; ring
  have a4 := F (s * star s) (fun i => star (U i l) * U i l) (fun j => star (U j k) * U j k)
    (fun i j => star (s * (U i l * U j k)) * (s * (U i l * U j k))) fun i j => by
      simp only [star_mul]; ring
  simp only [h1, hs, star_mul] at a1 a2 a3 a4
  rw [a1, a2, a3, a4]
  by_cases hkl : k = l
  · subst hkl; simp; ring
  · simp [hkl, Ne.symm hkl]; norm_num

/-- Configurations of two identical fermions: unordered pairs of distinct sites. -/
abbrev FermiConfig (n : Type*) := {z : Sym2 n // ¬ z.IsDiag}

/-- `|Uᵢₖ Uⱼₗ - Uᵢₗ Uⱼₖ|²`, symmetric in `(i, j)` and in `(k, l)`. -/
noncomputable def fermiWeight (U : Matrix n n ℂ) :
    {f : n → n → n → n → ℝ // ∀ a₁ a₂ b₁ b₂, f a₁ a₂ b₁ b₂ = f a₂ a₁ b₁ b₂ ∧
      f a₁ a₂ b₁ b₂ = f a₁ a₂ b₂ b₁} :=
  ⟨fun i j k l => ‖U i k * U j l - U i l * U j k‖ ^ 2, fun i j k l =>
    ⟨by dsimp only; rw [← norm_neg]; congr 2; ring,
      by dsimp only; rw [← norm_neg]; congr 2; ring⟩⟩

/-- The two-fermion transition probabilities: from `{k, l}` to `{i, j}`. -/
noncomputable def fermiMatrix (U : Matrix n n ℂ) : Matrix (FermiConfig n) (FermiConfig n) ℝ :=
  Matrix.of fun z w => Sym2.lift₂ (fermiWeight U) z.1 w.1

/-- **Pauli exclusion gives a stochastic process**: the two-fermion matrix is stochastic. -/
theorem fermiMatrix_mem_colStochastic {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    fermiMatrix U ∈ colStochastic ℝ (FermiConfig n) := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun z w => ?_, fun w => ?_⟩
  · obtain ⟨z, -⟩ := z; obtain ⟨w, -⟩ := w
    induction z using Sym2.ind; induction w using Sym2.ind
    simp only [fermiMatrix, of_apply, Sym2.lift₂_mk, fermiWeight]; positivity
  · obtain ⟨w, hw⟩ := w
    induction w using Sym2.ind with | _ k l => ?_
    have hkl : k ≠ l := fun h => hw (by simp [h])
    have hsym : ∀ i j, (fermiWeight U).1 i j k l = (fermiWeight U).1 j i k l :=
      fun i j => ((fermiWeight U).2 i j k l).1
    have key := sum_not_isDiag_lift hsym
    have hval : ∑ z : FermiConfig n, fermiMatrix U z ⟨s(k, l), hw⟩ =
        ∑ z : FermiConfig n, Sym2.lift ⟨fun i j => (fermiWeight U).1 i j k l, hsym⟩ z.1 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      obtain ⟨z, -⟩ := z
      induction z using Sym2.ind
      rfl
    have h2 := sum_norm_sq_two U hU (-1) (by simp) k l
    simp only [hkl, ite_false, mul_zero, add_zero] at h2
    have h2' : ∑ i, ∑ j, (fermiWeight U).1 i j k l = 2 := by
      have : ∀ i j, (fermiWeight U).1 i j k l = ‖U i k * U j l + -1 * (U i l * U j k)‖ ^ 2 :=
        fun i j => by simp [fermiWeight, sub_eq_add_neg]
      simp_rw [this]; exact_mod_cast h2
    have hdiag : ∀ i, (fermiWeight U).1 i i k l = 0 := fun i => by
      simp [fermiWeight, mul_comm]
    rw [hval]
    have : ∑ i, ∑ j, (if i = j then 0 else (fermiWeight U).1 i j k l) =
        ∑ i, ∑ j, (fermiWeight U).1 i j k l := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · subst h; rw [hdiag]
      · rfl
    linarith

/-- `n` is in bijection with the diagonal of `Sym2 n`. -/
noncomputable def sym2DiagEquiv : n ≃ {z : Sym2 n // z.IsDiag} :=
  Equiv.ofBijective (fun i => ⟨Sym2.diag i, Sym2.diag_isDiag i⟩)
    ⟨fun i j h => Sym2.diag_injective (congr_arg Subtype.val h), fun ⟨z, hz⟩ => by
      exact ⟨z.diagElem hz, Subtype.ext (Sym2.diag_diagElem hz)⟩⟩

/-- Sum over all unordered pairs: `2 ∑_z F z = ∑_{i,j} F s(i,j) + ∑_i F s(i,i)`. -/
theorem two_mul_sum_sym2 (F : Sym2 n → ℝ) :
    2 * ∑ z, F z = ∑ i, ∑ j, F s(i, j) + ∑ i, F s(i, i) := by
  have hsym : ∀ i j, F s(i, j) = F s(j, i) := fun i j => by rw [Sym2.eq_swap]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z : Sym2 n => z.IsDiag) F, mul_add]
  have hnd : 2 * ∑ z : {z : Sym2 n // ¬ z.IsDiag}, F z.1 =
      ∑ i, ∑ j, if i = j then 0 else F s(i, j) := by
    rw [← sum_not_isDiag_lift hsym]
    congr 2; ext ⟨z, _⟩; induction z using Sym2.ind; rfl
  have hd : ∑ z : {z : Sym2 n // z.IsDiag}, F z.1 = ∑ i, F s(i, i) :=
    (Fintype.sum_equiv sym2DiagEquiv _ _ fun i => rfl).symm
  rw [hnd, hd]
  have : ∑ i, ∑ j, F s(i, j) = ∑ i, ∑ j, (if i = j then 0 else F s(i, j)) + ∑ i, F s(i, i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_univ i)]
    simp only [ite_true]
    rw [Finset.sum_congr rfl fun j hj =>
      ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hj).symm)]
    ring
  rw [this]; ring

/-- `|Uᵢₖ Uⱼₗ + Uᵢₗ Uⱼₖ|² / ((1 + δᵢⱼ)(1 + δₖₗ))`, the two-boson weight. -/
noncomputable def boseWeight (U : Matrix n n ℂ) :
    {f : n → n → n → n → ℝ // ∀ a₁ a₂ b₁ b₂, f a₁ a₂ b₁ b₂ = f a₂ a₁ b₁ b₂ ∧
      f a₁ a₂ b₁ b₂ = f a₁ a₂ b₂ b₁} :=
  ⟨fun i j k l => ‖U i k * U j l + U i l * U j k‖ ^ 2 /
      ((if i = j then 2 else 1) * (if k = l then 2 else 1)), fun i j k l =>
    ⟨by dsimp only; simp only [@eq_comm _ j i]; congr 3; ring,
      by dsimp only; simp only [@eq_comm _ l k]; congr 3; ring⟩⟩

/-- The two-boson transition probabilities on unordered pairs of sites. -/
noncomputable def boseMatrix (U : Matrix n n ℂ) : Matrix (Sym2 n) (Sym2 n) ℝ :=
  Matrix.of fun z w => Sym2.lift₂ (boseWeight U) z w

/-- The two-boson matrix is stochastic. -/
theorem boseMatrix_mem_colStochastic {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    boseMatrix U ∈ colStochastic ℝ (Sym2 n) := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun z w => ?_, fun w => ?_⟩
  · induction z using Sym2.ind; induction w using Sym2.ind
    simp only [boseMatrix, of_apply, Sym2.lift₂_mk, boseWeight]; positivity
  · induction w using Sym2.ind with | _ k l => ?_
    have h2 := sum_norm_sq_two U hU 1 (by simp) k l
    simp only [one_mul] at h2
    have key := two_mul_sum_sym2 fun z => boseMatrix U z s(k, l)
    simp only [boseMatrix, of_apply, Sym2.lift₂_mk, boseWeight, ite_true] at key
    set c : ℝ := if k = l then 2 else 1
    have hc : c ≠ 0 := by simp only [c]; split_ifs <;> norm_num
    have h2' : ∑ i, ∑ j, ‖U i k * U j l + U i l * U j k‖ ^ 2 = 2 * c := by
      have : ((2 * c : ℝ) : ℂ) = 2 + (1 + star 1) * (if k = l then 1 else 0) := by
        simp only [c]; split_ifs <;> norm_num
      exact_mod_cast h2.trans this.symm
    have hsplit : ∑ i, ∑ j, ‖U i k * U j l + U i l * U j k‖ ^ 2 / ((if i = j then 2 else 1) * c)
        + ∑ i, ‖U i k * U i l + U i l * U i k‖ ^ 2 / (2 * c) =
        (∑ i, ∑ j, ‖U i k * U j l + U i l * U j k‖ ^ 2) / c := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_univ i)]
      simp only [ite_true]
      rw [Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hj).symm)]]
      field_simp
      ring
    rw [hsplit, h2', mul_div_assoc, div_self hc] at key
    simp only [boseMatrix, of_apply]
    unfold boseWeight
    linarith

omit [Fintype n] in
/-- No motion, no transitions. -/
theorem fermiMatrix_one : fermiMatrix (1 : Matrix n n ℂ) = 1 := by
  ext ⟨z, hz⟩ ⟨w, hw⟩
  induction z using Sym2.ind with | _ i j => ?_
  induction w using Sym2.ind with | _ k l => ?_
  have hij : i ≠ j := fun h => hz (by simp [h])
  have hkl : k ≠ l := fun h => hw (by simp [h])
  simp only [fermiMatrix, of_apply, Sym2.lift₂_mk, fermiWeight, Matrix.one_apply,
    Subtype.mk.injEq, Sym2.eq_iff]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : i = l <;> by_cases h4 : j = k <;>
    simp_all

omit [Fintype n] in
/-- No motion, no transitions. -/
theorem boseMatrix_one : boseMatrix (1 : Matrix n n ℂ) = 1 := by
  ext z w
  induction z using Sym2.ind with | _ i j => ?_
  induction w using Sym2.ind with | _ k l => ?_
  simp only [boseMatrix, of_apply, Sym2.lift₂_mk, boseWeight, Matrix.one_apply, Sym2.eq_iff]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : i = l <;> by_cases h4 : j = k <;>
    by_cases h5 : i = j <;> simp_all
  norm_num [one_add_one_eq_two]

/-- Two identical fermions moving under a one-particle unitary family. -/
noncomputable def fermiProcess (U : ℝ → Matrix n n ℂ) (hU : ∀ t, U t ∈ unitaryGroup n ℂ)
    (h0 : U 0 = 1) : GenStochasticProcess (FermiConfig n) where
  Γ t := fermiMatrix (U t)
  stochastic t _ := fermiMatrix_mem_colStochastic (hU t)
  init := by rw [h0, fermiMatrix_one]

/-- Two identical bosons moving under a one-particle unitary family. -/
noncomputable def boseProcess (U : ℝ → Matrix n n ℂ) (hU : ∀ t, U t ∈ unitaryGroup n ℂ)
    (h0 : U 0 = 1) : GenStochasticProcess (Sym2 n) where
  Γ t := boseMatrix (U t)
  stochastic t _ := boseMatrix_mem_colStochastic (hU t)
  init := by rw [h0, boseMatrix_one]


/-! ### `N` identical fermions -/

variable {N : ℕ}

/-- The determinant as a sum over permutations, with the permutation on the columns. -/
theorem det_eq_sum_prod_perm_col {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) * ∏ i, M i (σ i) := by
  rw [← det_transpose, det_apply]
  simp [Units.smul_def]

/-- `∑_r |det U[r, c]|² = N!` over all ordered `N`-tuples of rows. -/
theorem sum_normSq_det_submatrix {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {N : ℕ}
    {c : Fin N → n} (hc : Function.Injective c) :
    ∑ r : Fin N → n, star (U.submatrix r c).det * (U.submatrix r c).det = N.factorial := by
  simp_rw [det_eq_sum_prod_perm_col, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ τ σ : Equiv.Perm (Fin N), ∑ r : Fin N → n,
      star ((Equiv.Perm.sign τ : ℂ) * ∏ i, U (r i) (c (τ i))) *
        ((Equiv.Perm.sign σ : ℂ) * ∏ i, U (r i) (c (σ i))) =
      if τ = σ then 1 else 0 := by
    intro τ σ
    have hs : ∀ (s : Equiv.Perm (Fin N)), star (Equiv.Perm.sign s : ℂ) = Equiv.Perm.sign s := by
      intro s; rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    simp_rw [star_mul', hs, star_prod]
    have : ∀ r : Fin N → n, (Equiv.Perm.sign τ : ℂ) * (∏ i, star (U (r i) (c (τ i)))) *
        ((Equiv.Perm.sign σ : ℂ) * ∏ i, U (r i) (c (σ i))) =
        (Equiv.Perm.sign τ : ℂ) * Equiv.Perm.sign σ *
          ∏ i, (star (U (r i) (c (τ i))) * U (r i) (c (σ i))) := by
      intro r; rw [Finset.prod_mul_distrib]; ring
    simp_rw [this, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun i k => star (U k (c (τ i))) * U k (c (σ i)))]
    simp_rw [unitary_col_inner hU, hc.eq_iff]
    by_cases h : τ = σ
    · subst h
      simp only [ite_true, Finset.prod_const_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    · obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := by
        by_contra! h'; exact h (Equiv.ext h')
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' h),
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  simp only [submatrix_apply, ← star_mul']
  have : ∀ τ : Equiv.Perm (Fin N), ∑ r : Fin N → n, ∑ σ : Equiv.Perm (Fin N),
      star ((Equiv.Perm.sign τ : ℂ) * ∏ i, U (r i) (c (τ i))) *
        ((Equiv.Perm.sign σ : ℂ) * ∏ i, U (r i) (c (σ i))) = 1 := by
    intro τ
    rw [Finset.sum_comm]; simp_rw [key]; simp
  rw [Finset.sum_congr rfl fun τ _ => this τ]
  simp [Fintype.card_perm]

/-- Configurations of `N` identical fermions: sets of `N` occupied sites. -/
abbrev FermiConfigN (n : Type*) (N : ℕ) := {s : Finset n // s.card = N}


/-- The occupied sites of a configuration, in increasing order. -/
noncomputable def FermiConfigN.sites (S : FermiConfigN n N) : Fin N ↪o n :=
  S.1.orderEmbOfFin S.2

omit [Fintype n] in
/-- Ordered tuples with distinct entries are sets with an ordering. -/
theorem bijective_sites_comp :
    Function.Bijective fun p : FermiConfigN n N × Equiv.Perm (Fin N) =>
      (⟨p.1.sites ∘ p.2, p.1.sites.injective.comp p.2.injective⟩ :
        {r : Fin N → n // Function.Injective r}) := by
  constructor
  · rintro ⟨S, σ⟩ ⟨T, τ⟩ h
    have h' : S.sites ∘ σ = T.sites ∘ τ := congr_arg Subtype.val h
    have hST : S = T := by
      apply Subtype.ext
      apply Finset.coe_injective
      have hr := congr_arg Set.range h'
      simpa [Set.range_comp, FermiConfigN.sites, Finset.range_orderEmbOfFin] using hr
    subst hST
    have : σ = τ := Equiv.ext fun i => S.sites.injective (congr_fun h' i)
    rw [this]
  · rintro ⟨r, hr⟩
    let S : FermiConfigN n N := ⟨Finset.univ.image r, by
      rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]⟩
    have mem : ∀ i, r i ∈ S.1 := fun i => Finset.mem_image_of_mem r (Finset.mem_univ i)
    let f : Fin N → Fin N := fun i => (S.1.orderIsoOfFin S.2).symm ⟨r i, mem i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have := congr_arg (fun x => ((S.1.orderIsoOfFin S.2) x : n)) hij
      simp only [f, OrderIso.apply_symm_apply] at this
      exact hr this
    refine ⟨(S, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)), ?_⟩
    apply Subtype.ext
    funext i
    simp only [Function.comp_apply, Equiv.ofBijective_apply, FermiConfigN.sites, f]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- `N` fermions: the probability of `T → S` is `|det U[S, T]|²`, a Slater determinant. -/
noncomputable def slaterMatrix (U : Matrix n n ℂ) :
    Matrix (FermiConfigN n N) (FermiConfigN n N) ℝ :=
  Matrix.of fun S T => ‖(U.submatrix S.sites T.sites).det‖ ^ 2

/-- Unitarity of `U` gives `∑_S |det U[S, T]|² = 1`. -/
theorem sum_star_det_sites {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (T : FermiConfigN n N) :
    ∑ S : FermiConfigN n N, star (U.submatrix S.sites T.sites).det *
      (U.submatrix S.sites T.sites).det = 1 := by
  set g : (Fin N → n) → ℂ := fun r =>
    star (U.submatrix r T.sites).det * (U.submatrix r T.sites).det
  have h1 : ∑ r, g r = N.factorial := sum_normSq_det_submatrix hU T.sites.injective
  have h0 : ∀ r : Fin N → n, ¬ Function.Injective r → g r = 0 := by
    intro r hr
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hr
    have : (U.submatrix r T.sites).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])
    simp [g, this]
  have h2 : ∑ r, g r = ∑ r : {r : Fin N → n // Function.Injective r}, g r := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun r => Function.Injective r) g]
    rw [Finset.sum_eq_zero (s := Finset.univ)
      (fun (r : {r : Fin N → n // ¬ Function.Injective r}) _ => h0 r.1 r.2), add_zero]
  have h3 : ∑ r : {r : Fin N → n // Function.Injective r}, g r =
      ∑ p : FermiConfigN n N × Equiv.Perm (Fin N), g (p.1.sites ∘ p.2) :=
    (Fintype.sum_bijective _ bijective_sites_comp _ _ fun _ => rfl).symm
  have h4 : ∀ (S : FermiConfigN n N) (σ : Equiv.Perm (Fin N)),
      g (S.sites ∘ σ) = g S.sites := by
    intro S σ
    have e : U.submatrix (S.sites ∘ σ) T.sites =
        (U.submatrix S.sites T.sites).submatrix σ id := rfl
    simp only [g, e, Matrix.det_permute, star_mul']
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h2, h3, Fintype.sum_prod_type] at h1
  simp_rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at h1
  rw [← Finset.mul_sum] at h1
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  exact mul_right_injective₀ hN (h1.trans (mul_one _).symm)

/-- **`N` fermions under any unitary give a stochastic matrix.** -/
theorem slaterMatrix_mem_colStochastic {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    slaterMatrix (N := N) U ∈ colStochastic ℝ (FermiConfigN n N) := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun _ _ => by simp [slaterMatrix],
    fun T => ?_⟩
  have h := sum_star_det_sites hU T
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  simp_rw [e] at h
  simp only [slaterMatrix, of_apply]
  exact_mod_cast h

omit [Fintype n] in
/-- The listed sites are occupied. -/
theorem mem_sites (S : FermiConfigN n N) (i : Fin N) : S.sites i ∈ S.1 :=
  Finset.orderEmbOfFin_mem _ _ _

omit [Fintype n] in
/-- No motion, no transitions. -/
theorem slaterMatrix_one : slaterMatrix (N := N) (1 : Matrix n n ℂ) = 1 := by
  ext S T
  by_cases h : S = T
  · subst h
    have : (1 : Matrix n n ℂ).submatrix S.sites S.sites = 1 :=
      Matrix.submatrix_one _ S.sites.injective
    simp [slaterMatrix, this]
  · have hsub : ¬ S.1 ⊆ T.1 := fun hs =>
      h (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [S.2, T.2])))
    obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hsub
    have hx : x ∈ Set.range S.sites := by
      simpa [FermiConfigN.sites, Finset.range_orderEmbOfFin] using hxS
    obtain ⟨i, rfl⟩ := hx
    have : ((1 : Matrix n n ℂ).submatrix S.sites T.sites).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
      simp only [submatrix_apply, Matrix.one_apply]
      exact ite_eq_right_iff.mpr fun e => absurd (e ▸ mem_sites T j) hxT
    simp [slaterMatrix, this, h]

/-- `N` identical fermions moving under a one-particle unitary family. -/
noncomputable def slaterProcess (N : ℕ) (U : ℝ → Matrix n n ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup n ℂ) (h0 : U 0 = 1) :
    GenStochasticProcess (FermiConfigN n N) where
  Γ t := slaterMatrix (U t)
  stochastic t _ := slaterMatrix_mem_colStochastic (hU t)
  init := by rw [h0, slaterMatrix_one]


/-! ### `N` identical bosons -/

/-- Number of permutations fixing a tuple. -/
def stabCard (c : Fin N → n) : ℕ := #{π : Equiv.Perm (Fin N) | c ∘ π = c}

/-- The permanent as a sum over permutations of the columns. -/
theorem permanent_eq_sum_prod_col (M : Matrix (Fin N) (Fin N) ℂ) :
    M.permanent = ∑ σ : Equiv.Perm (Fin N), ∏ i, M i (σ i) := by
  rw [← permanent_transpose]; rfl

omit [Fintype n] in
/-- The permutations sending `c` to `c ∘ τ` are a coset of the stabilizer. -/
theorem card_comp_eq (c : Fin N → n) (τ : Equiv.Perm (Fin N)) :
    #{σ : Equiv.Perm (Fin N) | c ∘ σ = c ∘ τ} = stabCard c := by
  refine Finset.card_nbij' (fun σ => σ * τ⁻¹) (fun π => π * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hσ ⊢
    funext x
    have := congr_fun hσ (τ⁻¹ x)
    simpa using this
  · intro π hπ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hπ ⊢
    funext x
    have := congr_fun hπ (τ x)
    simpa using this
  · intro σ _; simp
  · intro π _; simp

/-- `∑_r |perm U[r, c]|² = N! · #Stab(c)` over all ordered tuples of rows. -/
theorem sum_star_permanent {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (c : Fin N → n) :
    ∑ r : Fin N → n, star (U.submatrix r c).permanent * (U.submatrix r c).permanent =
      N.factorial * stabCard c := by
  simp_rw [permanent_eq_sum_prod_col, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ τ σ : Equiv.Perm (Fin N), ∑ r : Fin N → n,
      star (∏ i, U (r i) (c (τ i))) * ∏ i, U (r i) (c (σ i)) =
      if c ∘ σ = c ∘ τ then 1 else 0 := by
    intro τ σ
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i k => star (U k (c (τ i))) * U k (c (σ i)))]
    simp_rw [unitary_col_inner hU]
    by_cases h : c ∘ σ = c ∘ τ
    · simp only [h, ite_true]; refine Finset.prod_eq_one fun i _ => ?_
      have := (congr_fun h i).symm
      simp only [Function.comp_apply] at this
      simp [this]
    · simp only [h, ite_false]
      obtain ⟨i, hi⟩ : ∃ i, c (τ i) ≠ c (σ i) := by
        by_contra! h'; exact h (funext fun i => (h' i).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [submatrix_apply]
  have : ∀ τ : Equiv.Perm (Fin N), ∑ r : Fin N → n, ∑ σ : Equiv.Perm (Fin N),
      star (∏ i, U (r i) (c (τ i))) * ∏ i, U (r i) (c (σ i)) = stabCard c := by
    intro τ
    rw [Finset.sum_comm]; simp_rw [key]
    rw [Finset.sum_boole]; exact_mod_cast card_comp_eq c τ
  rw [Finset.sum_congr rfl fun τ _ => this τ]
  simp [Fintype.card_perm]

/-- Two tuples are the same boson configuration if they differ by a permutation. -/
def tupleSetoid (n : Type*) (N : ℕ) : Setoid (Fin N → n) where
  r r s := ∃ π : Equiv.Perm (Fin N), s = r ∘ π
  iseqv :=
    ⟨fun r => ⟨1, by simp⟩,
     fun ⟨π, h⟩ => ⟨π⁻¹, by rw [h]; funext x; simp⟩,
     fun ⟨π, h⟩ ⟨ρ, h'⟩ => ⟨π * ρ, by rw [h', h]; rfl⟩⟩

/-- Configurations of `N` identical bosons: tuples up to permutation (multisets of sites). -/
abbrev BoseConfigN (n : Type*) (N : ℕ) := Quotient (tupleSetoid n N)

noncomputable instance : Fintype (BoseConfigN n N) := by
  classical exact Quotient.fintype _

noncomputable instance : DecidableEq (BoseConfigN n N) := Classical.decEq _

omit [Fintype n] [LinearOrder n] in
/-- A permuted representative determines its configuration. -/
theorem out_comp_eq_out {q p : BoseConfigN n N} {π : Equiv.Perm (Fin N)}
    (h : q.out ∘ π = p.out) : q = p := by
  rw [← Quotient.out_eq q, ← Quotient.out_eq p]
  exact Quotient.sound ⟨π, h.symm⟩

/-- Number of ways to write `r` as `q.out ∘ π`. -/
noncomputable def fiberCard (r : Fin N → n) : ℕ :=
  #{p : BoseConfigN n N × Equiv.Perm (Fin N) | p.1.out ∘ p.2 = r}

/-- At a representative, the fiber has the size of the stabilizer. -/
theorem fiberCard_out (q : BoseConfigN n N) : fiberCard q.out = stabCard q.out := by
  classical
  refine Finset.card_nbij' (fun p => p.2) (fun π => (q, π)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
    have := out_comp_eq_out hp; rw [this] at hp; exact hp
  · intro π hπ; simpa using hπ
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp
    have := out_comp_eq_out hp
    ext <;> simp [this]
  · intro π _; rfl

/-- The fiber size is invariant under permutations. -/
theorem fiberCard_comp (r : Fin N → n) (π₀ : Equiv.Perm (Fin N)) :
    fiberCard (r ∘ π₀) = fiberCard r := by
  classical
  refine Finset.card_nbij' (fun p => (p.1, p.2 * π₀⁻¹)) (fun p => (p.1, p.2 * π₀)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
    funext x; have := congr_fun hp (π₀⁻¹ x); simpa using this
  · intro p hp; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp ⊢
    rw [← hp]; rfl
  · intro p _; simp
  · intro p _; simp

/-- Every tuple is a permuted representative. -/
theorem fiberCard_pos (r : Fin N → n) : 0 < fiberCard r := by
  classical
  obtain ⟨π, hπ⟩ := Quotient.exact (Quotient.out_eq (⟦r⟧ : BoseConfigN n N))
  refine Finset.card_pos.mpr ⟨(⟦r⟧, π), ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  exact hπ.symm

/-- Orbit counting: `∑_r fiberCard r · F r = ∑_{q, π} F (q.out ∘ π)`. -/
theorem sum_fiberCard_mul (F : (Fin N → n) → ℝ) :
    ∑ r, (fiberCard r : ℝ) * F r =
      ∑ p : BoseConfigN n N × Equiv.Perm (Fin N), F (p.1.out ∘ p.2) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun p : BoseConfigN n N × Equiv.Perm (Fin N) =>
    p.1.out ∘ p.2)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
  simp [fiberCard, Finset.sum_const, nsmul_eq_mul]

/-- `N` bosons: the probability of `p → q` is `|perm U[q, p]|² / (#Stab q · #Stab p)`. -/
noncomputable def boseMatrixN (U : Matrix n n ℂ) :
    Matrix (BoseConfigN n N) (BoseConfigN n N) ℝ :=
  Matrix.of fun q p => ‖(U.submatrix q.out p.out).permanent‖ ^ 2 /
    ((stabCard q.out : ℝ) * stabCard p.out)

/-- Stabilizers are nonempty. -/
theorem stabCard_out_pos (q : BoseConfigN n N) : 0 < stabCard q.out := by
  rw [← fiberCard_out]; exact fiberCard_pos _

/-- **`N` bosons under any unitary give a stochastic matrix.** -/
theorem boseMatrixN_mem_colStochastic {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    boseMatrixN (N := N) U ∈ colStochastic ℝ (BoseConfigN n N) := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun _ _ => ?_, fun p => ?_⟩
  · simp only [boseMatrixN, of_apply]; positivity
  set c := p.out
  set P : (Fin N → n) → ℝ := fun r => ‖(U.submatrix r c).permanent‖ ^ 2
  have ha : ∑ r, P r = N.factorial * stabCard c := by
    have h := sum_star_permanent hU c
    have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    simp_rw [e] at h
    exact_mod_cast h
  have hb : ∀ r (π : Equiv.Perm (Fin N)), P (r ∘ π) = P r := by
    intro r π
    have : U.submatrix (r ∘ π) c = (U.submatrix r c).submatrix π id := rfl
    simp only [P, this, permanent_permute_cols]
  have hc : ∑ r, P r = N.factorial * ∑ q : BoseConfigN n N, P q.out / stabCard q.out := by
    have h1 : ∑ r, P r = ∑ r, (fiberCard r : ℝ) * (P r / fiberCard r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have := fiberCard_pos r
      field_simp
    rw [h1, sum_fiberCard_mul, Fintype.sum_prod_type]
    simp_rw [hb, fiberCard_comp, fiberCard_out, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hpos : (0 : ℝ) < stabCard c := by exact_mod_cast stabCard_out_pos p
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have key : ∑ q : BoseConfigN n N, P q.out / stabCard q.out = stabCard c := by
    have := ha.symm.trans hc
    exact (mul_left_cancel₀ hN.ne' this).symm
  simp only [boseMatrixN, of_apply]
  calc ∑ q : BoseConfigN n N, ‖(U.submatrix q.out c).permanent‖ ^ 2 /
        ((stabCard q.out : ℝ) * stabCard c)
      = (∑ q : BoseConfigN n N, P q.out / stabCard q.out) / stabCard c := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [div_div]
    _ = 1 := by rw [key, div_self hpos.ne']

omit [Fintype n] in
/-- Permanents of minors of the identity count permutations. -/
theorem permanent_one_submatrix (r c : Fin N → n) :
    ((1 : Matrix n n ℂ).submatrix r c).permanent =
      #{σ : Equiv.Perm (Fin N) | c ∘ σ = r} := by
  rw [permanent_eq_sum_prod_col, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Matrix.one_apply]
  by_cases h : c ∘ σ = r
  · simp only [h, ite_true]; push_cast
    exact Finset.prod_eq_one fun i _ => by simp [← congr_fun h i]
  · simp only [h, ite_false]; push_cast
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ c (σ i) := by
      by_contra! h'; exact h (funext fun i => (h' i).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- No motion, no transitions. -/
theorem boseMatrixN_one : boseMatrixN (N := N) (1 : Matrix n n ℂ) = 1 := by
  ext q p
  simp only [boseMatrixN, of_apply, permanent_one_submatrix, Matrix.one_apply]
  by_cases h : q = p
  · subst h
    have hpos : (0 : ℝ) < stabCard q.out := by exact_mod_cast stabCard_out_pos q
    simp only [ite_true]
    simp only [Complex.norm_natCast]
    change ((stabCard q.out : ℕ) : ℝ) ^ 2 / _ = 1
    rw [sq, div_self (mul_pos hpos hpos).ne']
  · simp only [h, ite_false]
    have : #{σ : Equiv.Perm (Fin N) | p.out ∘ σ = q.out} = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ hσ => h ?_)
      exact (out_comp_eq_out hσ).symm
    simp [this]

/-- `N` identical bosons moving under a one-particle unitary family. -/
noncomputable def boseProcessN (N : ℕ) (U : ℝ → Matrix n n ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup n ℂ) (h0 : U 0 = 1) :
    GenStochasticProcess (BoseConfigN n N) where
  Γ t := boseMatrixN (U t)
  stochastic t _ := boseMatrixN_mem_colStochastic (hU t)
  init := by rw [h0, boseMatrixN_one]

end ISM
