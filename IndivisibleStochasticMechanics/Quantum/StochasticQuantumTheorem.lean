/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.RealDilation
public import IndivisibleStochasticMechanics.Quantum.HamiltonianDivision

/-!
# The stochastic-quantum theorem, as Barandes states it

Barandes' theorem (arXiv:2309.03085, §4.1, eq. 69) reads: *"Every indivisible stochastic
process can be regarded as a subsystem of a unistochastic process."* His proof goes through
Kraus operators and a Stinespring dilation of total dimension at most `N³` (eq. 94), and he
notes that the dilating unitary can be chosen to be the identity at `t = 0` (footnote 13).

Here we give an **explicit** dilation `rotDilation Γ` on `n × Option n` (dimension
`N(N + 1)`), built from rotations in mutually orthogonal planes. Unlike a completion of
orthonormal columns, it is a formula, so

* it is the identity at `t = 0` (`GenStochasticProcess.dilation_zero`);
* it is **continuous in `t`** whenever `Γ(t)` is (`continuous_dilation`), in particular for
  every Hamiltonian process (`continuous_dilation_ofHamiltonian`);
* it is real.

## Main results

* `ISM.GenStochasticProcess.exists_isUnistochasticProcess_isSubsystem`: Barandes' theorem.
* `ISM.GenStochasticProcess.exists_continuous_isUnitaryDilation`: the dilation can be chosen
  continuous, with `U(0) = 1`.

The construction (rotations whose coefficient `-1/(1 + √Γⱼⱼ)` avoids normalizing) is ours.
Barandes' statement is about all conditioning times in `𝒯₀`; our processes are conditioned
on `t = 0` only, as in his proof (§5.1). His environment's initial value is "irrelevant";
ours is fixed to `none`.

## References

* J. A. Barandes, *The Stochastic-Quantum Theorem*, arXiv:2309.03085.
-/

@[expose] public section

open Matrix

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The off-diagonal square roots `√Γᵢⱼ` (`i ≠ j`), with `0` on the diagonal. -/
noncomputable def offSqrt (Γ : Matrix n n ℝ) (i j : n) : ℝ := if i = j then 0 else Real.sqrt (Γ i j)

/-- The entries of `rotDilation`. -/
noncomputable def rotDilationFun (Γ : Matrix n n ℝ) : n × Option n → n × Option n → ℝ
  | (i, none), (k, none) => if i = k then Real.sqrt (Γ i i) else 0
  | (i, some j), (k, none) => if j = k then offSqrt Γ i k else 0
  | (i, none), (k, some j) => if i = j then -offSqrt Γ k j else 0
  | (i, some j), (k, some l) =>
      if j = l then
        (if i = k then 1 else 0) - offSqrt Γ i j * offSqrt Γ k j / (1 + Real.sqrt (Γ j j))
      else 0

/-- **An explicit dilation.** On system ⊗ environment `n × Option n`, for each `j` rotate the
ready state `|j, none⟩` to `vⱼ = √Γⱼⱼ |j, none⟩ + ∑_{i ≠ j} √Γᵢⱼ |i, some j⟩` inside the plane
it spans with `uⱼ = vⱼ - √Γⱼⱼ |j, none⟩`. These planes are mutually orthogonal, so the
rotations combine into one real orthogonal matrix. The formula has no normalization: the
coefficient of `|uⱼ⟩⟨uⱼ|` is `-1/(1 + √Γⱼⱼ)`, never singular. It depends continuously on `Γ`,
and it is the identity when `Γ = 1`. -/
noncomputable def rotDilation (Γ : Matrix n n ℝ) : Matrix (n × Option n) (n × Option n) ℝ :=
  Matrix.of (rotDilationFun Γ)

/-- `rotDilation Γ` is orthogonal when `Γ` is stochastic. -/
theorem rotDilation_transpose_mul_self {Γ : Matrix n n ℝ} (hΓ : Γ ∈ colStochastic ℝ n) :
    (rotDilation Γ)ᵀ * rotDilation Γ = 1 := by
  have h0 : ∀ i j, 0 ≤ Γ i j := fun i j => nonneg_of_mem_colStochastic hΓ
  have hc : ∀ j, 0 ≤ Real.sqrt (Γ j j) := fun j => Real.sqrt_nonneg _
  have hc2 : ∀ j, Real.sqrt (Γ j j) ^ 2 = Γ j j := fun j => Real.sq_sqrt (h0 j j)
  have hr : ∀ k, ∑ i, offSqrt Γ i k ^ 2 = 1 - Real.sqrt (Γ k k) ^ 2 := fun k => by
    rw [hc2, ← sum_col_of_mem_colStochastic hΓ k,
      ← Finset.add_sum_erase (f := fun i => offSqrt Γ i k ^ 2) _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (f := fun i => Γ i k) _ (Finset.mem_univ k)]
    have hkk : offSqrt Γ k k = 0 := by simp [offSqrt]
    simp only [hkk]
    rw [Finset.sum_congr rfl fun i hi => (by
      simp [offSqrt, Finset.ne_of_mem_erase hi, Real.sq_sqrt (h0 i k)] :
        offSqrt Γ i k ^ 2 = Γ i k)]
    ring
  have hpos : ∀ j, 1 + Real.sqrt (Γ j j) ≠ 0 := fun j => by linarith [hc j]
  ext ⟨k, a⟩ ⟨k', b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, transpose_apply, rotDilation, of_apply]
  have hr' : ∀ k, ∑ i, offSqrt Γ i k * offSqrt Γ i k = 1 - Real.sqrt (Γ k k) ^ 2 := fun k => by
    rw [← hr k]; simp_rw [sq]
  have z : ∀ (f : n → ℝ) (a b : n), a ≠ b →
      ∑ x, (if x = a then (if x = b then f x else 0) else 0) = 0 := fun f a b hab =>
    Finset.sum_eq_zero fun x _ => by
      by_cases h : x = a
      · subst h; simp [hab]
      · simp [h]
  have z' : ∀ (f : n → ℝ) (a b : n), a ≠ b →
      ∑ x, (if x = a then -(if x = b then f x else 0) else 0) = 0 := fun f a b hab =>
    Finset.sum_eq_zero fun x _ => by
      by_cases h : x = a
      · subst h; simp [hab]
      · simp [h]
  have sumK : ∀ l (C : ℝ), ∑ x, offSqrt Γ x l * offSqrt Γ x l * C =
      (1 - Real.sqrt (Γ l l) ^ 2) * C := fun l C => by rw [← Finset.sum_mul, hr']
  cases a with
  | none => cases b with
    | none =>
      simp only [rotDilationFun]
      rw [Finset.sum_add_distrib]
      by_cases hkk : k = k'
      · subst hkk
        simp [hr']
        ring
      · simp [hkk, z _ _ _ (Ne.symm hkk)]
    | some l =>
      simp only [rotDilationFun]
      rw [Finset.sum_add_distrib]
      by_cases hlk : l = k
      · subst hlk
        simp [mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun x _ => (by ring : offSqrt Γ x l * (offSqrt Γ x l *
          offSqrt Γ k' l / (1 + √(Γ l l))) = offSqrt Γ x l * offSqrt Γ x l *
          (offSqrt Γ k' l / (1 + √(Γ l l)))), sumK]
        field_simp [hpos l]
        ring
      · simp [hlk, z' _ _ _ hlk]
  | some l => cases b with
    | none =>
      simp only [rotDilationFun]
      rw [Finset.sum_add_distrib]
      by_cases hlk : k' = l
      · subst hlk
        simp [sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun x _ => (by ring : offSqrt Γ x k' * offSqrt Γ k k' /
          (1 + √(Γ k' k')) * offSqrt Γ x k' = offSqrt Γ x k' * offSqrt Γ x k' *
          (offSqrt Γ k k' / (1 + √(Γ k' k')))), sumK]
        field_simp [hpos k']
        ring
      · simp [hlk]
    | some l' =>
      simp only [rotDilationFun]
      rw [Finset.sum_add_distrib]
      by_cases hll : l' = l
      · subst hll
        simp [sub_mul, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun x _ => (by ring : offSqrt Γ x l' * offSqrt Γ k l' /
          (1 + √(Γ l' l')) * (offSqrt Γ x l' * offSqrt Γ k' l' / (1 + √(Γ l' l'))) =
          offSqrt Γ x l' * offSqrt Γ x l' *
          (offSqrt Γ k l' * offSqrt Γ k' l' / (1 + √(Γ l' l')) / (1 + √(Γ l' l')))), sumK,
          Matrix.one_apply]
        by_cases hkk : k = k'
        · subst hkk
          simp only [↓reduceIte]
          field_simp [hpos l']
          ring
        · simp only [Ne.symm hkk, hkk, ↓reduceIte, Prod.mk.injEq, false_and]
          field_simp [hpos l']
          ring
      · simp [hll, Ne.symm hll, z' _ _ _ hll]

/-- `rotDilation Γ` is orthogonal. -/
theorem rotDilation_mem_orthogonalGroup {Γ : Matrix n n ℝ} (hΓ : Γ ∈ colStochastic ℝ n) :
    rotDilation Γ ∈ orthogonalGroup (n × Option n) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact rotDilation_transpose_mul_self hΓ

/-- The system marginal of `rotDilation Γ`, with the environment ready, is `Γ`. -/
theorem rotDilation_marginal {Γ : Matrix n n ℝ} (hΓ : Γ ∈ colStochastic ℝ n) (i j : n) :
    ∑ e, rotDilation Γ (i, e) (j, none) ^ 2 = Γ i j := by
  have h0 : ∀ i j, 0 ≤ Γ i j := fun i j => nonneg_of_mem_colStochastic hΓ
  simp only [Fintype.sum_option, rotDilation, of_apply, rotDilationFun]
  by_cases hij : i = j
  · subst hij; simp [offSqrt, Real.sq_sqrt (h0 i i)]
  · simp [hij, offSqrt, Real.sq_sqrt (h0 i j)]

omit [Fintype n] in
/-- `rotDilation 1 = 1`. -/
theorem rotDilation_one : rotDilation (1 : Matrix n n ℝ) = 1 := by
  ext ⟨i, a⟩ ⟨k, b⟩
  cases a <;> cases b <;>
    simp [rotDilation, rotDilationFun, offSqrt, Matrix.one_apply] <;> split_ifs <;> simp_all

omit [Fintype n] in
/-- `rotDilation` depends continuously on `Γ`. -/
theorem continuous_rotDilation {X : Type*} [TopologicalSpace X] {Γ : X → Matrix n n ℝ}
    (hΓ : Continuous Γ) : Continuous fun x => rotDilation (Γ x) := by
  have he : ∀ i j, Continuous fun x => Γ x i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hΓ)
  have hs : ∀ i j, Continuous fun x => Real.sqrt (Γ x i j) := fun i j => (he i j).sqrt
  have ho : ∀ i j, Continuous fun x => offSqrt (Γ x) i j := fun i j => by
    unfold offSqrt; split_ifs
    · exact continuous_const
    · exact hs i j
  refine continuous_pi fun p => continuous_pi fun q => ?_
  rcases p with ⟨i, a⟩; rcases q with ⟨k, b⟩
  cases a <;> cases b <;> simp only [rotDilation, of_apply, rotDilationFun]
  · split_ifs
    · exact hs i i
    · exact continuous_const
  · split_ifs
    · exact (ho k _).neg
    · exact continuous_const
  · split_ifs
    · exact ho i k
    · exact continuous_const
  · split_ifs <;> first
      | exact continuous_const
      | exact continuous_const.sub (((ho _ _).mul (ho _ _)).div (continuous_const.add (hs _ _))
          fun x => (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne')

namespace GenStochasticProcess

variable (P : GenStochasticProcess n)

/-- The explicit dilation family of a process: `rotDilation (Γ (max t 0))`, as a complex
matrix. -/
noncomputable def dilation (t : ℝ) : Matrix (n × Option n) (n × Option n) ℂ :=
  (rotDilation (P.Γ (max t 0))).map ((↑) : ℝ → ℂ)

/-- The dilation is unitary at every time. -/
theorem dilation_mem_unitaryGroup (t : ℝ) : P.dilation t ∈ unitaryGroup (n × Option n) ℂ :=
  map_ofReal_mem_unitaryGroup (rotDilation_mem_orthogonalGroup (P.stochastic _ (le_max_right t 0)))

/-- `U(0) = 1`. -/
theorem dilation_zero : P.dilation 0 = 1 := by
  rw [dilation, max_self, P.init, rotDilation_one]
  exact Matrix.map_one _ (by simp) (by simp)

/-- The dilation reproduces `Γ(t)` as a marginal for `t ≥ 0`. -/
theorem isUnitaryDilation_dilation {t : ℝ} (ht : 0 ≤ t) :
    IsUnitaryDilation (P.Γ t) (P.dilation t) none := by
  refine ⟨P.dilation_mem_unitaryGroup t, fun i j => ?_⟩
  rw [← rotDilation_marginal (P.stochastic t ht) i j, dilation, max_eq_left ht]
  simp [Complex.norm_real, sq_abs]

/-- If `Γ` is continuous on `[0, ∞)`, so is the dilation. -/
theorem continuous_dilation (hP : ContinuousOn P.Γ (Set.Ici 0)) : Continuous P.dilation :=
  Continuous.matrix_map (continuous_rotDilation (hP.comp_continuous
    (continuous_id.max continuous_const) fun t => le_max_right t 0)) Complex.continuous_ofReal

/-- **The strengthened correspondence.** A process that is continuous in time is the
marginal of a unitary family `U(t)` on system ⊗ environment that is continuous, satisfies
`U(0) = 1`, and is real. -/
theorem exists_continuous_isUnitaryDilation (hP : ContinuousOn P.Γ (Set.Ici 0)) :
    ∃ U : ℝ → Matrix (n × Option n) (n × Option n) ℂ, Continuous U ∧ U 0 = 1 ∧
      (∀ t, U t ∈ unitaryGroup (n × Option n) ℂ) ∧
      ∀ t, 0 ≤ t → IsUnitaryDilation (P.Γ t) (U t) none :=
  ⟨P.dilation, P.continuous_dilation hP, P.dilation_zero, P.dilation_mem_unitaryGroup,
    fun _ ht => P.isUnitaryDilation_dilation ht⟩

/-- A *unistochastic process*: every transition matrix `Γ(t)`, `t ≥ 0`, is unistochastic
(Barandes, arXiv:2309.03085, §3.5, for the conditioning time `0`). -/
def IsUnistochasticProcess : Prop := ∀ t, 0 ≤ t → IsUnistochastic (P.Γ t)

/-- `P` is a *subsystem* of the process `Q` on `n × m`, with the other subsystem starting in
`e₀`: `Γᴾ(t)` is the marginal of `Γ^Q(t)` (arXiv:2309.03085, §3.4). -/
def IsSubsystem {m : Type*} [Fintype m] [DecidableEq m] (Q : GenStochasticProcess (n × m))
    (e₀ : m) : Prop :=
  ∀ t, 0 ≤ t → ∀ i j, P.Γ t i j = ∑ e, Q.Γ t (i, e) (j, e₀)

/-- **The stochastic-quantum theorem**, in Barandes' words: "Every indivisible stochastic
process can be regarded as a subsystem of a unistochastic process" (arXiv:2309.03085, §4.1,
eq. 69). Here the unistochastic process lives on `n × Option n`, and its Born
representation is the explicit dilation, with `U(0) = 1`. -/
theorem exists_isUnistochasticProcess_isSubsystem :
    ∃ Q : GenStochasticProcess (n × Option n), Q.IsUnistochasticProcess ∧ P.IsSubsystem Q none :=
  ⟨ofUnitary P.dilation P.dilation_mem_unitaryGroup P.dilation_zero,
    fun t _ => isUnistochastic_normSq (P.dilation_mem_unitaryGroup t),
    fun _ ht i j => (P.isUnitaryDilation_dilation ht).2 i j⟩

/-- Hamiltonian processes are continuous, so their explicit dilation is continuous. -/
theorem continuous_dilation_ofHamiltonian {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Continuous (ofHamiltonian H hH).dilation :=
  (ofHamiltonian H hH).continuous_dilation (continuous_ofHamiltonian_Γ hH).continuousOn

end GenStochasticProcess

end ISM
