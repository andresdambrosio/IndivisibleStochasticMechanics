/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.InitialDivision
public import IndivisibleStochasticMechanics.Examples.Qubit

/-!
# Divisible at first, or not: a qubit, three sites and five sites

* **Qubit, `H = σₓ`.** For `0 < t' < π/2`, `t'` divides the dynamics up to `T` iff
  `T ≤ max t' (π/2 - t')`, so the process is divisible on `[0, T]` iff `T ≤ π/4`. *Known in
  substance:* L. S. Pimenta (arXiv:2505.08785, §V.3, eqs. 59–60) gives the divisor and observes
  that the process is divisible while its matrix moves towards the centre. Ours are the
  finite-horizon statement and the formal proof.
* **Three sites in a row.** The ends share a single intermediate site and the process is not
  divisible on any window `[0, T]`, `T > 0`. The proof is direct, from the explicit `Γ(t)`.
* **Five sites, one missing link.** Three two-step paths in phase make it divisible at first.
-/

@[expose] public section

open Matrix

namespace ISM

namespace Qubit

open Real GenStochasticProcess

/-- `Γ t` factors through `Γ s` iff the contrast `|cos 2t|` is at most `|cos 2s|`. -/
theorem exists_factor_iff (s t : ℝ) :
    (∃ D ∈ colStochastic ℝ (Fin 2), process.Γ t = D * process.Γ s) ↔
      |cos (2 * t)| ≤ |cos (2 * s)| := by
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨D, hD, h⟩
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp only [process_Γ, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] at h00 h01
    have hc := fun j => sum_col_of_mem_colStochastic hD j
    simp only [Fin.sum_univ_two] at hc
    have hn := fun i j => nonneg_of_mem_colStochastic hD (i := i) (j := j)
    have e : cos (2 * t) = (D 0 0 - D 0 1) * cos (2 * s) := by
      rw [Real.cos_two_mul, Real.cos_two_mul]
      linear_combination h00 - h01 + ht - (D 0 0 - D 0 1) * hs
    rw [e, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [hn 0 0, hn 1 1, hc 1]
    · linarith [hn 0 1, hn 1 0, hc 0]
  · intro h
    obtain ⟨r, hr, e⟩ : ∃ r : ℝ, |r| ≤ 1 ∧ cos (2 * t) = r * cos (2 * s) := by
      by_cases h0 : cos (2 * s) = 0
      · exact ⟨0, by simp, by simpa [h0] using h⟩
      · refine ⟨cos (2 * t) / cos (2 * s), ?_, by field_simp⟩
        rw [abs_div]
        exact div_le_one_of_le₀ h (abs_nonneg _)
    obtain ⟨h1, h2⟩ := abs_le.mp hr
    rw [Real.cos_two_mul, Real.cos_two_mul] at e
    refine ⟨!![(1 + r) / 2, (1 - r) / 2; (1 - r) / 2, (1 + r) / 2],
      mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp <;> linarith
    · fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [process_Γ, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos] <;>
        nlinarith

/-- **The horizon of the qubit.** For `0 < t' < π/2`, `t'` divides the dynamics up to `T` iff
`T ≤ max t' (π/2 - t')`. Before `π/4` the factorization survives until `π/2 - t'`; from
`π/4` on it fails immediately. -/
theorem isDivisionEventUntil_iff_le {t' T : ℝ} (h0 : 0 < t') (h1 : t' < π / 2) :
    process.IsDivisionEventUntil t' T ↔ T ≤ max t' (π / 2 - t') := by
  simp only [isDivisionEventUntil_iff, exists_factor_iff]
  constructor
  · rintro ⟨-, h⟩
    by_contra! hT
    obtain ⟨hT1, hT2⟩ := max_lt_iff.mp hT
    have hm1 : t' < min T (π / 2) := lt_min hT1 h1
    have hm2 : π / 2 - t' < min T (π / 2) := lt_min hT2 (by linarith)
    have hm3 := min_le_right T (π / 2)
    have hle := h _ hm1.le (min_le_left _ _)
    have a1 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * t') (y := 2 * min T (π / 2))
      (by linarith) (by linarith) (by linarith)
    have a2 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π - 2 * t') (y := 2 * min T (π / 2))
      (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_sub] at a2
    have : |cos (2 * t')| < -cos (2 * min T (π / 2)) := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [neg_abs_le (cos (2 * min T (π / 2)))]
  · refine fun hT => ⟨h0.le, fun t h2 h3 => ?_⟩
    rcases le_max_iff.mp (h3.trans hT) with h4 | h4
    · rw [le_antisymm h4 h2]
    · have a1 := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * t') (y := 2 * t)
        (by linarith) (by linarith) (by linarith)
      have a2 := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * t) (y := π - 2 * t')
        (by linarith) (by linarith) (by linarith)
      rw [Real.cos_pi_sub] at a2
      exact (abs_le.mpr ⟨by linarith, a1⟩).trans (le_abs_self _)

/-- **Divisible at first.** The qubit is divisible on `[0, T]` iff `T ≤ π/4`. -/
theorem isDivisibleUntil_iff {T : ℝ} : process.IsDivisibleUntil T ↔ T ≤ π / 4 := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    by_contra! hT
    have := (isDivisionEventUntil_iff_le (by linarith) (by linarith)).mp
      (h (π / 4) (by linarith) hT.le)
    rw [show π / 2 - π / 4 = π / 4 by ring, max_self] at this
    linarith
  · intro hT t' h0 h1
    rcases h0.eq_or_lt with rfl | hpos
    · exact (isDivisionEvent_iff_forall_until le_rfl).mp process.isDivisionEvent_zero T
    · exact (isDivisionEventUntil_iff_le hpos (by linarith)).mpr
        (le_max_of_le_right (by linarith))

/-- The process is divisible on `[0, π/4]` and still indivisible over all times. -/
theorem divisible_until_and_indivisible :
    process.IsDivisibleUntil (π / 4) ∧ process.IsIndivisible :=
  ⟨isDivisibleUntil_iff.mpr le_rfl, process_isIndivisible⟩

end Qubit

/-! ## The hypothesis matters: a path of three sites -/

namespace ThreePath

open Real GenStochasticProcess

/-- Three sites in a row, with no direct link between `0` and `2`. The scale `1/√2` makes the
levels `-1, 0, 1`. -/
noncomputable def H : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (√2 / 2 : ℝ), 0; (√2 / 2 : ℝ), 0, (√2 / 2 : ℝ); 0, (√2 / 2 : ℝ), 0]

theorem H_isHermitian : H.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, -Complex.ofReal_div]

/-- The eigenvectors of `H`, in columns. -/
noncomputable def V : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 2, (√2 / 2 : ℝ), 1 / 2; (√2 / 2 : ℝ), 0, -(√2 / 2 : ℝ); 1 / 2, -(√2 / 2 : ℝ), 1 / 2]

theorem sq_half : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, show √2 / 2 * (√2 / 2) = 1 / 2 by
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]]
  norm_num

theorem V_mul_V : V * V = 1 := by
  have h := sq_half
  set r : ℂ := ((√2 / 2 : ℝ) : ℂ) with hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V, ← hr, Matrix.mul_apply, Fin.sum_univ_three, -Complex.ofReal_div] <;>
    first | linear_combination h | linear_combination 2 * h | linear_combination -h

theorem hamiltonianEvolution_eq (t : ℝ) : hamiltonianEvolution H t =
    !![(1 + (cos t : ℂ)) / 2, -Complex.I * sin t * (√2 / 2 : ℝ), ((cos t : ℂ) - 1) / 2;
      -Complex.I * sin t * (√2 / 2 : ℝ), (cos t : ℂ), -Complex.I * sin t * (√2 / 2 : ℝ);
      ((cos t : ℂ) - 1) / 2, -Complex.I * sin t * (√2 / 2 : ℝ), (1 + (cos t : ℂ)) / 2] := by
  let u : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨V, V, V_mul_V, V_mul_V⟩
  have h := sq_half
  have hH : (-(t : ℂ) * Complex.I) • H = (u : Matrix (Fin 3) (Fin 3) ℂ) *
      diagonal ![-(t : ℂ) * Complex.I, 0, (t : ℂ) * Complex.I] *
        (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, H, V, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal,
        -Complex.ofReal_div] <;> ring
  have e1 : Complex.exp (-((t : ℂ) * Complex.I)) = Complex.cos t - Complex.sin t * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have e2 : Complex.exp ((t : ℂ) * Complex.I) = Complex.cos t + Complex.sin t * Complex.I :=
    Complex.exp_mul_I _
  rw [hamiltonianEvolution, hH, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def,
    ← Complex.exp_eq_exp_ℂ]
  set r : ℂ := ((√2 / 2 : ℝ) : ℂ) with hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, V, ← hr, Matrix.mul_apply, Fin.sum_univ_three, vecMul_diagonal, e1, e2,
      -Complex.ofReal_div] <;>
    first
      | ring1
      | linear_combination h
      | linear_combination -h
      | linear_combination 2 * Complex.cos t * h

/-- The process of the path. -/
noncomputable def process : GenStochasticProcess (Fin 3) := ofHamiltonian H H_isHermitian

theorem process_Γ (t : ℝ) : process.Γ t =
    !![((1 + cos t) / 2) ^ 2, (1 - cos t ^ 2) / 2, ((1 - cos t) / 2) ^ 2;
      (1 - cos t ^ 2) / 2, cos t ^ 2, (1 - cos t ^ 2) / 2;
      ((1 - cos t) / 2) ^ 2, (1 - cos t ^ 2) / 2, ((1 + cos t) / 2) ^ 2] := by
  have a : ‖(1 + (cos t : ℂ)) / 2‖ ^ 2 = ((1 + cos t) / 2) ^ 2 := by
    rw [show (1 + (cos t : ℂ)) / 2 = (((1 + cos t) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have b : ‖((cos t : ℂ) - 1) / 2‖ ^ 2 = ((1 - cos t) / 2) ^ 2 := by
    rw [show ((cos t : ℂ) - 1) / 2 = (((cos t - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have c : ‖-Complex.I * (sin t : ℂ) * ((√2 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 - cos t ^ 2) / 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num), Real.sin_sq]
    ring
  have d : ‖(cos t : ℂ)‖ ^ 2 = cos t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ext i j
  change ‖hamiltonianEvolution H t i j‖ ^ 2 = _
  rw [hamiltonianEvolution_eq]
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact d

/-- **The path is never divisible at first.** For every `T > 0` some pair `0 < s < t < T` admits
no stochastic factor: `Δ₀₂` would be negative. So the hypothesis `Hᵢⱼ ≠ 0` in
`exists_isDivisibleUntil_ofHamiltonian` cannot simply be dropped. -/
theorem not_isDivisibleUntil {T : ℝ} (hT : 0 < T) : ¬ process.IsDivisibleUntil T := by
  intro hdiv
  obtain ⟨s, hs0, hsT, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s < T ∧ s < 1 / 2 :=
    ⟨min T (1 / 2) / 2, by positivity, by linarith [min_le_left T (1 / 2), lt_min hT one_half_pos],
      by linarith [min_le_right T (1 / 2), lt_min hT one_half_pos]⟩
  have hpi := Real.pi_gt_three
  have hc : 7 / 8 < cos s := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have hc1 : cos s < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hs0
  obtain ⟨t, ht, hst, htT⟩ : ∃ t, 2 * cos s ^ 2 - 1 < cos s * cos t ∧ s < t ∧ t < min T 1 := by
    have h1 : ∀ᶠ t in nhdsWithin s (Set.Ioi s), 2 * cos s ^ 2 - 1 < cos s * cos t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((continuous_const.mul Real.continuous_cos).continuousAt.eventually
          (lt_mem_nhds (show 2 * cos s ^ 2 - 1 < cos s * cos s by nlinarith)))
    exact (h1.and (Ioo_mem_nhdsGT (lt_min hsT (by linarith)))).exists
  have hd : cos t < cos s := Real.cos_lt_cos_of_nonneg_of_le_pi hs0.le
    (by linarith [min_le_right T 1]) hst
  obtain ⟨D, hD, h⟩ := (isDivisionEventUntil_iff.mp (hdiv s hs0.le hsT.le)).2 t hst.le
    (htT.le.trans (min_le_left _ _))
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  have e2 := congrFun (congrFun h 0) 2
  simp [process_Γ, Matrix.mul_apply, Fin.sum_univ_three] at e0 e1 e2
  have hr : 0 ≤ D 0 2 := nonneg_of_mem_colStochastic hD
  generalize cos s = c at *
  generalize cos t = d at *
  have k1 : D 0 0 + D 0 1 + D 0 2 = 1 := by linear_combination -e0 - e1 - e2
  have k2 : (D 0 0 - D 0 2) * c = d := by linear_combination e2 - e0
  have k3 : 2 * D 0 2 * (c * (3 * c ^ 2 - 1)) = (c - d) * (2 * c ^ 2 - c * d - 1) := by
    linear_combination 2 * c * e1 - (3 * c ^ 2 - 1) * k2 + 2 * c ^ 3 * k1
  have k4 : 0 ≤ 2 * D 0 2 * (c * (3 * c ^ 2 - 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by nlinarith))
  nlinarith [mul_pos (sub_pos.mpr hd) (show 0 < 1 + c * d - 2 * c ^ 2 by linarith)]

end ThreePath

/-! ## Five sites with one missing link -/

open GenStochasticProcess

/-- The complete graph on `Fin N` without the link between `0` and `1`. -/
def almostComplete (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
  if a = b ∨ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) then 0 else 1

theorem almostComplete_isHermitian (N : ℕ) : (almostComplete N).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, almostComplete, of_apply]
  have : (b = a ∨ (b.val = 0 ∧ a.val = 1) ∨ (b.val = 1 ∧ a.val = 0)) ↔
      (a = b ∨ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) := by
    rw [eq_comm]; tauto
  simp only [this]
  split_ifs <;> simp

/-- Five sites with one missing link: three paths in phase (`9 > 6`) make it divisible at
first, unlike the path of three sites (`1 < 2`). -/
theorem almostComplete_five : ∃ T, 0 < T ∧
    (ofHamiltonian (almostComplete 5) (almostComplete_isHermitian 5)).IsDivisibleUntil T := by
  refine exists_isDivisibleUntil_of_balance _ fun i j hij h0 => ?_
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (exfalso; simp [almostComplete] at h0; done)
      | (simp [twoStepBalance, almostComplete, Fin.sum_univ_five]; norm_num)

end ISM
