/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Hamiltonian
public import IndivisibleStochasticMechanics.Stochastic.ApproxDivision
public import IndivisibleStochasticMechanics.Quantum.Collapse

/-!
# Generic Hamiltonian dynamics are indivisible

For a closed system with Hamiltonian `H`, the process is `Γ(t) = |exp(-itH)|²`. We prove:

* **Division events are permutations** (`ofHamiltonian_isDivisionEvent_iff`): a time
  `t' ≥ 0` is a division event iff `Γ(t')` is a permutation matrix. In particular any `t'` at
  which some transition probability lies strictly between `0` and `1` is not a division
  event.
* **Divisible iff trivial** (`ofHamiltonian_isDivisible_iff`,
  `ofHamiltonian_isIndivisible_iff`): the only divisible Hamiltonian processes are those with
  `Γ(t) = 1` for all `t ≥ 0`. Every other Hamiltonian process is indivisible.

The ingredients are a recurrence theorem for `exp(-itH)` (from the compactness of the
unitary group), the compactness of the stochastic matrices, and a lemma of Barandes: a
stochastic matrix with a non-negative inverse is a permutation matrix (arXiv:2507.21192,
§2.2, footnote 7). Barandes argues there that intermediate times of a unistochastic
evolution cannot be division events, and Benatti, Chruściński and Nichele show that the
classical reduction of a unitary dynamics loses P-divisibility (PRA 110, 052212 (2024),
arXiv:2405.05794). The precise statements and proofs here, for division events as defined
in `ISM.GenStochasticProcess.IsDivisionEvent`, are ours.

## References

* J. A. Barandes, *Quantum Systems as Indivisible Stochastic Processes*, arXiv:2507.21192.
* F. Benatti, D. Chruściński, G. Nichele, *Quantum versus classical P-divisibility*,
  Phys. Rev. A 110, 052212 (2024), arXiv:2405.05794.
-/

@[expose] public section

open Matrix Filter Topology

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitary group is compact. -/
theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hsub : (unitaryGroup n ℂ : Set (Matrix n n ℂ)) ⊆
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)) := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := unitary_col_normSq_sum hU j
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun i => ‖U i j‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (U i j)]
  have hK : IsCompact (Set.pi Set.univ (fun _ : n => Set.pi Set.univ
      (fun _ : n => Metric.closedBall (0 : ℂ) 1)) : Set (n → n → ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ hsub
  have : (unitaryGroup n ℂ : Set (Matrix n n ℂ)) = {U | star U * U = 1} := by
    ext U; exact mem_unitaryGroup_iff'
  rw [this]
  exact isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const

/-- **Recurrence.** `exp(-iTH)` returns arbitrarily close to `1` at arbitrarily late times
`T`. Proof: the sequence `U(k)`, `k ∈ ℕ`, has a convergent subsequence in the compact unitary
group, and `U(φ(2m)) U(φ(m))† = U(φ(2m) - φ(m)) → 1`. -/
theorem exists_tendsto_hamiltonianEvolution_one {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ T : ℕ → ℝ, (∀ m : ℕ, (m : ℝ) ≤ T m) ∧
      Tendsto (fun m => hamiltonianEvolution H (T m)) atTop (𝓝 1) := by
  have : FirstCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (FirstCountableTopology (n → n → ℂ))
  obtain ⟨V, hV, φ, hφ, hlim⟩ := isCompact_unitaryGroup.tendsto_subseq
    (x := fun k : ℕ => hamiltonianEvolution H k)
    (fun k => hamiltonianEvolution_mem_unitaryGroup hH k)
  refine ⟨fun m => (φ (m + m) : ℝ) - φ m, fun m => ?_, ?_⟩
  · have := hφ.add_le_nat m m
    have : ((m + φ m : ℕ) : ℝ) ≤ φ (m + m) := by exact_mod_cast this
    push_cast at this; linarith
  · have h2 : Tendsto (fun m => hamiltonianEvolution H (φ (m + m))) atTop (𝓝 V) :=
      hlim.comp (tendsto_atTop_mono (fun m => Nat.le_add_right m m) tendsto_id)
    have h3 := h2.mul ((continuous_star.tendsto V).comp hlim)
    rw [mem_unitaryGroup_iff.mp hV] at h3
    refine h3.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [star_eq_conjTranspose, hamiltonianEvolution_mul_conjTranspose hH]

/-- **Barandes' lemma** (arXiv:2507.21192, §2.2, footnote 7): a stochastic matrix with a
non-negative inverse has only `0` and `1` entries, so it is a permutation matrix. -/
theorem zero_or_one_of_mul_eq_one {X Y : Matrix n n ℝ} (hX : X ∈ colStochastic ℝ n)
    (hY : ∀ i j, 0 ≤ Y i j) (h : Y * X = 1) (i j : n) : X i j = 0 ∨ X i j = 1 := by
  have hX0 : ∀ i j, 0 ≤ X i j := fun i j => nonneg_of_mem_colStochastic hX
  have h' : X * Y = 1 := mul_eq_one_comm.mp h
  -- off-diagonal products vanish
  have offYX : ∀ a b k, a ≠ b → Y a k * X k b = 0 := fun a b k hab => by
    have e := congr_fun (congr_fun h a) b
    rw [Matrix.mul_apply, Matrix.one_apply_ne hab] at e
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hY a k) (hX0 k b)).mp e k
      (Finset.mem_univ _)
  -- if X k j > 0 then X k j * Y j k = 1
  have key : ∀ k j, 0 < X k j → X k j * Y j k = 1 := fun k j hk => by
    have e := congr_fun (congr_fun h' k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_eq_zero fun m hm => ?_, add_zero] at e
    · exact e
    · have hmj : m ≠ j := Finset.ne_of_mem_erase hm
      have := offYX m j k hmj
      rw [(mul_eq_zero.mp this).resolve_right hk.ne', mul_zero]
  rcases (hX0 i j).eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  right
  -- diagonal of Y X at j counts the positive entries of column j
  have e := congr_fun (congr_fun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  have hterm : ∀ k, Y j k * X k j = if 0 < X k j then 1 else 0 := fun k => by
    split_ifs with hk
    · rw [mul_comm]; exact key k j hk
    · rw [le_antisymm (not_lt.mp hk) (hX0 k j), mul_zero]
  simp only [hterm] at e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
  simp only [hpos, ↓reduceIte] at e
  have hrest : ∀ k ∈ Finset.univ.erase i, X k j = 0 := fun k hk => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by split_ifs <;> norm_num)).mp
      (by linarith : ∑ x ∈ Finset.univ.erase i, (if 0 < X x j then (1 : ℝ) else 0) = 0) k hk
    by_contra hne
    have : 0 < X k j := lt_of_le_of_ne (hX0 k j) (Ne.symm hne)
    simp only [this, ↓reduceIte] at h0; exact one_ne_zero h0
  have hs := sum_col_of_mem_colStochastic hX j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero hrest, add_zero] at hs
  exact hs


omit [Fintype n] [DecidableEq n] in
/-- `U ↦ |U|²`, entrywise, is continuous. -/
theorem continuous_normSqMatrix : Continuous (normSqMatrix : Matrix n n ℂ → Matrix n n ℝ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (((continuous_apply j).comp (continuous_apply i)).norm.pow 2)

/-- A doubly stochastic `0`/`1` matrix (a permutation matrix) satisfies `Xᵀ X = 1`. -/
theorem transpose_mul_self_of_zero_or_one {X : Matrix n n ℝ} (hX : X ∈ colStochastic ℝ n)
    (hrow : ∀ i, ∑ j, X i j = 1) (h01 : ∀ i j, X i j = 0 ∨ X i j = 1) : Xᵀ * X = 1 := by
  have hX0 : ∀ i j, 0 ≤ X i j := fun i j => nonneg_of_mem_colStochastic hX
  ext j k
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.one_apply_eq, ← sum_col_of_mem_colStochastic hX j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h01 i j with h | h <;> simp [h]
  · rw [Matrix.one_apply_ne hjk]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h01 i j with h | h
    · simp [h]
    rcases h01 i k with h' | h'
    · simp [h']
    exfalso
    have hs := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)] at hs
    have : 0 ≤ ∑ x ∈ ((Finset.univ.erase j).erase k), X i x :=
      Finset.sum_nonneg fun x _ => hX0 i x
    linarith

namespace GenStochasticProcess

/-- **Division events of a Hamiltonian process.** A time `t' ≥ 0` is a division event iff
`Γ(t')` is a permutation matrix (all entries `0` or `1`).

`←`: take `Δ(t) = Γ(t) Γ(t')ᵀ`. `→`: by recurrence there are times `T → ∞` with
`Γ(T) → 1`. The stochastic matrices `Δ(T)` with `Γ(T) = Δ(T) Γ(t')` have a limit point `Δ*`,
and `Δ* Γ(t') = 1`, so Barandes' lemma applies. -/
theorem ofHamiltonian_isDivisionEvent_iff {H : Matrix n n ℂ} (hH : H.IsHermitian) (t' : ℝ) :
    (ofHamiltonian H hH).IsDivisionEvent t' ↔
      0 ≤ t' ∧ ∀ i j, (ofHamiltonian H hH).Γ t' i j = 0 ∨ (ofHamiltonian H hH).Γ t' i j = 1 := by
  set P := ofHamiltonian H hH
  constructor
  · rintro ⟨ht', Δ, hΔ⟩
    refine ⟨ht', ?_⟩
    obtain ⟨T, hT, hlim⟩ := exists_tendsto_hamiltonianEvolution_one hH
    set N := ⌈t'⌉₊
    have hTN : ∀ m, t' ≤ T (m + N) := fun m => by
      have h1 := hT (m + N)
      have h2 : t' ≤ (N : ℝ) := Nat.le_ceil t'
      push_cast at h1
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have : FirstCountableTopology (Matrix n n ℝ) :=
      inferInstanceAs (FirstCountableTopology (n → n → ℝ))
    obtain ⟨Δs, hΔs, ψ, hψ, hDlim⟩ := isCompact_colStochastic.tendsto_subseq
      (x := fun m => Δ (T (m + N))) (fun m => (hΔ _ (hTN m)).1)
    have hseq : Tendsto (fun j => ψ j + N) atTop atTop :=
      tendsto_atTop_mono (fun j => (hψ.id_le j).trans (Nat.le_add_right _ _)) tendsto_id
    have l1 : Tendsto (fun j => P.Γ (T (ψ j + N))) atTop (𝓝 1) := by
      have := (continuous_normSqMatrix.tendsto 1).comp (hlim.comp hseq)
      rw [normSqMatrix_one] at this
      exact this
    have l2 : Tendsto (fun j => P.Γ (T (ψ j + N))) atTop (𝓝 (Δs * P.Γ t')) := by
      have := hDlim.mul_const (P.Γ t')
      refine this.congr fun j => ?_
      exact ((hΔ _ (hTN (ψ j))).2).symm
    have hinv : Δs * P.Γ t' = 1 := tendsto_nhds_unique l2 l1
    exact zero_or_one_of_mul_eq_one (P.stochastic t' ht')
      (fun i j => nonneg_of_mem_colStochastic hΔs) hinv
  · rintro ⟨ht', h01⟩
    set X := P.Γ t'
    have hX := P.stochastic t' ht'
    have hrow : ∀ i, ∑ j, X i j = 1 := fun i =>
      unitary_row_normSq_sum (hamiltonianEvolution_mem_unitaryGroup hH t') i
    have hXX := transpose_mul_self_of_zero_or_one hX hrow h01
    refine ⟨ht', fun t => P.Γ t * Xᵀ, fun t ht => ⟨?_, ?_⟩⟩
    · have hΓ := P.stochastic t (ht'.trans ht)
      refine mem_colStochastic_iff_sum.mpr ⟨fun i k => ?_, fun k => ?_⟩
      · exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (nonneg_of_mem_colStochastic hΓ) (nonneg_of_mem_colStochastic hX)
      · simp only [Matrix.mul_apply, transpose_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sum_col_of_mem_colStochastic hΓ, one_mul]
        exact hrow k
    · rw [Matrix.mul_assoc, hXX, Matrix.mul_one]

/-- `t ↦ exp(-itH)` is continuous. -/
theorem continuous_hamiltonianEvolution (H : Matrix n n ℂ) :
    Continuous (hamiltonianEvolution H) := by
  open scoped Norms.Operator in
  exact NormedSpace.exp_continuous.comp
    (((Complex.continuous_ofReal.neg).mul continuous_const).smul continuous_const)

/-- The entries of a Hamiltonian process are continuous in `t`. -/
theorem continuous_ofHamiltonian_Γ_apply {H : Matrix n n ℂ} (hH : H.IsHermitian) (i j : n) :
    Continuous fun t => (ofHamiltonian H hH).Γ t i j :=
  (((continuous_apply j).comp (continuous_apply i)).comp
    (continuous_hamiltonianEvolution H)).norm.pow 2

/-- A Hamiltonian process is continuous in `t`. -/
theorem continuous_ofHamiltonian_Γ {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Continuous (ofHamiltonian H hH).Γ :=
  continuous_pi fun i => continuous_pi fun j => continuous_ofHamiltonian_Γ_apply hH i j

/-- **A Hamiltonian process is divisible iff it is trivial** (`Γ(t) = 1` for `t ≥ 0`). By
the previous theorem every `Γ(t)` would be a `0`/`1` matrix; being continuous with
`Γ(0) = 1`, it never leaves `1` (intermediate value theorem). -/
theorem ofHamiltonian_isDivisible_iff {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (ofHamiltonian H hH).IsDivisible ↔ ∀ t, 0 ≤ t → (ofHamiltonian H hH).Γ t = 1 := by
  set P := ofHamiltonian H hH
  constructor
  · intro hD t ht
    ext i j
    have h01 : ∀ s, 0 ≤ s → P.Γ s i j = 0 ∨ P.Γ s i j = 1 := fun s hs =>
      ((ofHamiltonian_isDivisionEvent_iff hH s).mp (hD s hs)).2 i j
    have hc := (continuous_ofHamiltonian_Γ_apply hH i j).continuousOn (s := Set.Icc 0 t)
    have h0 : P.Γ 0 i j = (1 : Matrix n n ℝ) i j := by rw [P.init]
    by_contra hne
    rw [← h0] at hne
    have mid : ∃ s ∈ Set.Icc 0 t, P.Γ s i j = 1 / 2 := by
      rcases h01 0 le_rfl with a | a <;> rcases h01 t ht with b | b
      · exact absurd (a.trans b.symm) (Ne.symm hne)
      · exact intermediate_value_Icc ht hc ⟨by rw [a]; norm_num, by rw [b]; norm_num⟩
      · exact intermediate_value_Icc' ht hc ⟨by rw [b]; norm_num, by rw [a]; norm_num⟩
      · exact absurd (a.trans b.symm) (Ne.symm hne)
    obtain ⟨s, hs, hs2⟩ := mid
    rcases h01 s hs.1 with c | c <;> rw [c] at hs2 <;> norm_num at hs2
  · intro h t' ht'
    refine ⟨ht', fun _ => 1, fun t ht => ⟨?_, ?_⟩⟩
    · exact Submonoid.one_mem _
    · rw [h t (ht'.trans ht), h t' ht', Matrix.one_mul]

/-- **Every nontrivial Hamiltonian process is indivisible.** -/
theorem ofHamiltonian_isIndivisible_iff {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (ofHamiltonian H hH).IsIndivisible ↔ ∃ t, 0 ≤ t ∧ (ofHamiltonian H hH).Γ t ≠ 1 := by
  rw [IsIndivisible, ofHamiltonian_isDivisible_iff]
  push Not
  rfl

end GenStochasticProcess

end ISM
