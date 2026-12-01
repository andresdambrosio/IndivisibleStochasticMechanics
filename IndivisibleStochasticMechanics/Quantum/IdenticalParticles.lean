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

The formulas are textbook second quantization restricted to two particles; the
stochastic reading and the formalization are ours. The general `N`-particle case and the
superselection of symmetry types are still open.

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

end ISM
