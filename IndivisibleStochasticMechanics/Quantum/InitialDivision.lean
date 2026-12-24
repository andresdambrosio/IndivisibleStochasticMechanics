/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.HamiltonianDivision
public import IndivisibleStochasticMechanics.Stochastic.FiniteHorizon

/-!
# Is a Hamiltonian process divisible at first?

Every nontrivial Hamiltonian process is indivisible (`Quantum/HamiltonianDivision`), but that
proof uses arbitrarily late times. Here we ask about a short initial window `[0, T]`.

## Main results

* `ISM.exists_isDivisibleUntil_ofHamiltonian`: if every off-diagonal `Hᵢⱼ` is nonzero, the
  process is divisible on some `[0, T]`, `T > 0`.
* For a missing transition `Hᵢⱼ = 0`, `i ≠ j`, let `twoStepBalance H i j` be
  `|∑ₖ Hᵢₖ Hₖⱼ|² - 2 ∑ₖ |Hᵢₖ|² |Hₖⱼ|²`. If it is negative for one such pair, no window is
  divisible (`ISM.not_isDivisibleUntil_of_balance`). If it is positive for all of them, some
  window is (`ISM.exists_isDivisibleUntil_of_balance`). Balance zero is left open.

The criterion depends on the configuration basis and concerns the transitions from `t = 0`
only. We did not find it in Pimenta or in Benatti, Chruściński and Nichele. The literature
search was short, so this is no priority claim.

## References

* F. Benatti, D. Chruściński, G. Nichele, *Quantum versus classical P-divisibility*,
  Phys. Rev. A 110, 052212 (2024), arXiv:2405.05794: P-divisibility of the classical reduction
  of a unitary dynamics is lost at some time; the criterion of nonnegative rates.
* L. S. Pimenta, arXiv:2505.08785, §V.3, for the qubit.
-/

@[expose] public section

open Matrix Filter Topology

namespace ISM

open GenStochasticProcess

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hamiltonianEvolution_eq_exp_smul (H : Matrix n n ℂ) (t : ℝ) :
    hamiltonianEvolution H t = NormedSpace.exp (t • ((-Complex.I) • H)) := by
  rw [hamiltonianEvolution, ← Complex.coe_smul, smul_smul]
  congr 2
  ring

/-- `d/dt exp(-itH) = -iH exp(-itH)`, entry by entry. -/
theorem hasDerivAt_hamiltonianEvolution_apply (H : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun t : ℝ => hamiltonianEvolution H t i j)
      (((-Complex.I) • H * hamiltonianEvolution H t) i j) t := by
  open scoped Norms.Operator in
  have h : HasDerivAt (hamiltonianEvolution H)
      ((-Complex.I) • H * hamiltonianEvolution H t) t := by
    refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H) t).congr_of_eventuallyEq
      (.of_forall fun u => hamiltonianEvolution_eq_exp_smul H u)).congr_deriv ?_
    rw [hamiltonianEvolution_eq_exp_smul H t]
    rfl
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

/-- The time derivative of the transition probability `Γᵢⱼ(t)`. -/
noncomputable def probRate (H : Matrix n n ℂ) (i j : n) (t : ℝ) : ℝ :=
  2 * inner ℝ (hamiltonianEvolution H t i j) (((-Complex.I) • H * hamiltonianEvolution H t) i j)

theorem hasDerivAt_ofHamiltonian_Γ {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) (i j : n) :
    HasDerivAt (fun t => (ofHamiltonian H hH).Γ t i j) (probRate H i j t) t :=
  (hasDerivAt_hamiltonianEvolution_apply H t i j).norm_sq

/-- Every transition probability is stationary at `t = 0`. -/
theorem probRate_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) (i j : n) :
    probRate H i j 0 = 0 := by
  rw [probRate, hamiltonianEvolution_zero, Matrix.mul_one]
  by_cases h : i = j
  · subst h
    have := congrArg Complex.im (hH.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at this
    simp [Complex.inner]
    linarith
  · simp [Matrix.one_apply_ne h]

/-- Second derivative at `t = 0`: `Γᵢⱼ(t) = |Hᵢⱼ|² t² + ⋯` for `i ≠ j`. -/
theorem exists_hasDerivAt_probRate (H : Matrix n n ℂ) (i j : n) :
    ∃ L, HasDerivAt (probRate H i j) L 0 ∧ (i ≠ j → L = 2 * ‖H i j‖ ^ 2) := by
  have h1 := hasDerivAt_hamiltonianEvolution_apply H 0 i j
  have h2 : HasDerivAt (fun t : ℝ => ((-Complex.I) • H * hamiltonianEvolution H t) i j)
      (((-Complex.I) • H * ((-Complex.I) • H * hamiltonianEvolution H 0)) i j) 0 := by
    simp only [Matrix.mul_apply (M := (-Complex.I) • H)]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := hasDerivAt_hamiltonianEvolution_apply H 0 k j
    rw [Matrix.mul_apply] at this
    exact this.const_mul _
  refine ⟨_, (h1.inner ℝ h2).const_mul 2, fun hij => ?_⟩
  have e : ((-Complex.I) • H * hamiltonianEvolution H 0) i j = -Complex.I * H i j := by
    rw [hamiltonianEvolution_zero, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [e, hamiltonianEvolution_zero, Matrix.one_apply_ne hij, inner_zero_left, zero_add,
    real_inner_self_eq_norm_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- `Γ(s)` is invertible for small `s`. -/
theorem eventually_det_ne_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ((ofHamiltonian H hH).Γ s).det ≠ 0 :=
  (continuous_ofHamiltonian_Γ hH).matrix_det.continuousAt.eventually_ne
    (by simp [(ofHamiltonian H hH).init])

/-- `Γ(s)⁻¹ → 1` as `s → 0`. -/
theorem tendsto_inv_ofHamiltonian {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Tendsto (fun s => ((ofHamiltonian H hH).Γ s)⁻¹) (𝓝 0) (𝓝 1) := by
  set P := ofHamiltonian H hH
  have h := (continuousAt_matrix_inv (P.Γ 0) (by
    rw [P.init, det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero)).comp (f := P.Γ) (x := (0 : ℝ))
      (continuous_ofHamiltonian_Γ hH).continuousAt
  simpa [ContinuousAt, Function.comp_def, P.init] using h

theorem tendsto_inv_ofHamiltonian_Γ {H : Matrix n n ℂ} (hH : H.IsHermitian) (k j : n) :
    Tendsto (fun s => ((ofHamiltonian H hH).Γ s)⁻¹ k j) (𝓝 0) (𝓝 ((1 : Matrix n n ℝ) k j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_inv_ofHamiltonian hH) k) j

/-- An open transition has nonnegative rates near `0⁺`. -/
theorem eventually_rate_nonneg_of_ne_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) {i j : n}
    (hij : i ≠ j) (h0 : H i j ≠ 0) : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      0 ≤ ∑ k, probRate H i k p.1 * ((ofHamiltonian H hH).Γ p.2)⁻¹ k j := by
  set P := ofHamiltonian H hH
  choose L hL hL' using fun k => exists_hasDerivAt_probRate H i k
  have hs : ∀ k, Tendsto (fun t => t⁻¹ * probRate H i k t) (𝓝[>] 0) (𝓝 (L k)) := fun k => by
    have := (hL k).tendsto_slope_zero_right
    simpa [probRate_zero hH] using this
  have hlim : Tendsto (fun p : ℝ × ℝ =>
      ∑ k, p.1⁻¹ * probRate H i k p.1 * (P.Γ p.2)⁻¹ k j) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (∑ k, L k * (1 : Matrix n n ℝ) k j)) :=
    tendsto_finsetSum _ fun k _ =>
      ((hs k).comp tendsto_fst).mul (((tendsto_inv_ofHamiltonian_Γ hH k j).mono_left
          nhdsWithin_le_nhds).comp tendsto_snd)
  have hpos : 0 < ∑ k, L k * (1 : Matrix n n ℝ) k j := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hL' j hij]
    have := norm_pos_iff.mpr h0
    positivity
  filter_upwards [hlim.eventually (lt_mem_nhds hpos),
    tendsto_fst.eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))] with p h1 h2
  have h2' : (0 : ℝ) < p.1 := h2
  have e : ∑ k, probRate H i k p.1 * (P.Γ p.2)⁻¹ k j =
      p.1 * ∑ k, p.1⁻¹ * probRate H i k p.1 * (P.Γ p.2)⁻¹ k j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  rw [e]
  exact mul_nonneg h2'.le (le_of_lt h1)

/-- **From rates to divisibility.** If for small `0 < s ≤ t` the off-diagonal entries of
`Γ'(t) Γ(s)⁻¹` are nonnegative, the process is divisible on some `[0, T]`: these entries of
`Γ(t) Γ(s)⁻¹` increase in `t` from `0`, and the diagonal ones stay close to `1`. -/
theorem exists_isDivisibleUntil_of_rate_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hoff : ∀ i j, i ≠ j → ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, p.2 ≤ p.1 →
      0 ≤ ∑ k, probRate H i k p.1 * ((ofHamiltonian H hH).Γ p.2)⁻¹ k j) :
    ∃ T, 0 < T ∧ (ofHamiltonian H hH).IsDivisibleUntil T := by
  set P := ofHamiltonian H hH
  have hΓc : Continuous P.Γ := continuous_ofHamiltonian_Γ hH
  have hinv := tendsto_inv_ofHamiltonian hH
  have hunit := eventually_det_ne_zero hH
  -- diagonal entries are close to one
  have hdiag : ∀ i, ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝 0, 0 ≤ (P.Γ p.1 * (P.Γ p.2)⁻¹) i i := fun i => by
    have h1 : Tendsto P.Γ (𝓝 0) (𝓝 1) := by simpa [P.init] using hΓc.tendsto 0
    have h2 := (h1.comp tendsto_fst).mul (hinv.comp (tendsto_snd (f := 𝓝 (0 : ℝ))))
    have h3 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h2 i) i
    exact (h3.eventually (lt_mem_nhds (a := 0) (by simp))).mono fun p hp => le_of_lt hp
  -- collect finitely many conditions in one window
  have hall : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, (∀ i j, i ≠ j → p.2 ≤ p.1 →
      0 ≤ ∑ k, probRate H i k p.1 * (P.Γ p.2)⁻¹ k j) ∧
      (∀ i, 0 ≤ (P.Γ p.1 * (P.Γ p.2)⁻¹) i i) ∧ (P.Γ p.2).det ≠ 0 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (tendsto_snd.eventually
        (nhdsWithin_le_nhds hunit)))
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · exact (hoff i j hij).mono fun _ h _ => h
    · exact eventually_all.mpr fun i =>
        (hdiag i).filter_mono (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.mp hall
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hq
  have ha0 : (0 : ℝ) < a := ha
  have hb0 : (0 : ℝ) < b := hb
  refine ⟨min a b, lt_min ha0 hb0, fun s hs hsT => ?_⟩
  rcases hs.eq_or_lt with rfl | hspos
  · exact (isDivisionEvent_iff_forall_until le_rfl).mp P.isDivisionEvent_zero _
  refine isDivisionEventUntil_iff.mpr ⟨hs, fun t hst htT => ?_⟩
  have hqs : q s := hb' ⟨hspos, hsT.trans (min_le_right _ _)⟩
  have hps : ∀ u, 0 < u → u ≤ t → p u := fun u h1 h2 =>
    ha' ⟨h1, h2.trans (htT.trans (min_le_left _ _))⟩
  have hdet' : IsUnit (P.Γ s).det := (hpq (ha' ⟨ha0, le_rfl⟩) hqs).2.2.isUnit
  have hfac : P.Γ t * (P.Γ s)⁻¹ * P.Γ s = P.Γ t := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet', Matrix.mul_one]
  refine ⟨P.Γ t * (P.Γ s)⁻¹, mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩,
    hfac.symm⟩
  · by_cases hij : i = j
    · subst hij
      rcases (hs.trans hst).eq_or_lt with ht | ht
      · obtain rfl : s = t := le_antisymm hst (ht ▸ hs)
        rw [mul_nonsing_inv _ hdet']
        simp
      · exact (hpq (hps t ht le_rfl) hqs).2.1 i
    · have hder : ∀ u, HasDerivAt (fun u => (P.Γ u * (P.Γ s)⁻¹) i j)
          (∑ k, probRate H i k u * (P.Γ s)⁻¹ k j) u := fun u => by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_ofHamiltonian_Γ hH u i k).mul_const _
      have hmono : MonotoneOn (fun u => (P.Γ u * (P.Γ s)⁻¹) i j) (Set.Icc s t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (fun u _ => (hder u).continuousAt.continuousWithinAt)
          (fun u _ => (hder u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [interior_Icc] at hu
        rw [(hder u).deriv]
        exact (hpq (hps u (hs.trans_lt hu.1) hu.2.le) hqs).1 i j hij hu.1.le
      have := hmono (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
      simpa [mul_nonsing_inv _ hdet', Matrix.one_apply_ne hij] using this
  · have h1 : ∀ u, 0 ≤ u → (fun _ => (1 : ℝ)) ᵥ* P.Γ u = fun _ => 1 := fun u hu => by
      ext j
      simpa [vecMul, dotProduct] using sum_col_of_mem_colStochastic (P.stochastic u hu) j
    have h2 : (fun _ => (1 : ℝ)) ᵥ* (P.Γ t * (P.Γ s)⁻¹) = fun _ => 1 := by
      rw [← vecMul_vecMul, h1 t (hs.trans hst)]
      conv_lhs => rw [← h1 s hs]
      rw [vecMul_vecMul, mul_nonsing_inv _ hdet', vecMul_one]
    simpa [vecMul, dotProduct] using congrFun h2 j

/-- **A Hamiltonian process with all transitions open is divisible at first.** If every
off-diagonal entry of `H` is nonzero, there is `T > 0` such that the process is divisible on
`[0, T]`. For small times `Γ'(t) ≈ t K` with `Kᵢⱼ = 2|Hᵢⱼ|² > 0` off the diagonal, and
`Γ(s)⁻¹ ≈ 1`. -/
theorem exists_isDivisibleUntil_ofHamiltonian {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (h0 : ∀ i j, i ≠ j → H i j ≠ 0) :
    ∃ T, 0 < T ∧ (ofHamiltonian H hH).IsDivisibleUntil T :=
  exists_isDivisibleUntil_of_rate_nonneg hH fun i j hij =>
    (eventually_rate_nonneg_of_ne_zero hH hij (h0 i j hij)).mono fun _ h _ => h

/-- **Divisible at first, indivisible in the long run.** With at least two configurations and
all transitions open, both hold for the same process. -/
theorem divisible_at_first_and_indivisible [Nontrivial n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (h0 : ∀ i j, i ≠ j → H i j ≠ 0) :
    (∃ T, 0 < T ∧ (ofHamiltonian H hH).IsDivisibleUntil T) ∧
      (ofHamiltonian H hH).IsIndivisible := by
  refine ⟨exists_isDivisibleUntil_ofHamiltonian hH h0,
    (ofHamiltonian_isIndivisible_iff hH).mpr ?_⟩
  by_contra! hone
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  obtain ⟨L, hL, hL'⟩ := exists_hasDerivAt_probRate H i j
  have hzero : ∀ t, 0 < t → probRate H i j t = 0 := fun t ht => by
    refine (hasDerivAt_ofHamiltonian_Γ hH t i j).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [hone u hu.le, Matrix.one_apply_ne hij]
  have h1 := hL.tendsto_slope_zero_right
  have h2 : L = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hzero t ht, probRate_zero hH]
  have := norm_pos_iff.mpr (h0 i j hij)
  have h3 := hL' hij
  rw [h2] at h3
  nlinarith

/-! ## When a direct transition is missing: two-step interference decides -/

/-- If `f 0 = 0` and `f'(t)/t → L` as `t → 0⁺`, then `f(t)/t² → L/2`. -/
theorem tendsto_div_sq_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {L : E} (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hL : Tendsto (fun t : ℝ => t⁻¹ • f' t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • f t) (𝓝[>] 0) (𝓝 ((2 : ℝ)⁻¹ • L)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp hL (ε / 2) (by positivity))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < a from ha)] with t ht
  have hg : ∀ u, HasDerivAt (fun u : ℝ => f u - (u ^ 2 * 2⁻¹) • L) (f' u - u • L) u := fun u => by
    refine (hf u).sub ?_
    have := (((hasDerivAt_pow 2 u).mul_const (2⁻¹ : ℝ)).smul_const L)
    convert this using 2
    norm_num
    ring
  have hb : ∀ u ∈ Set.Ico 0 t, ‖f' u - u • L‖ ≤ ε / 2 * t := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | hpos
    · simp only [h0', zero_smul, sub_zero, norm_zero]
      have := ht.1
      positivity
    · have h1 : dist (u⁻¹ • f' u) L < ε / 2 := ha' ⟨hpos, hu.2.le.trans ht.2⟩
      have e : f' u - u • L = u • (u⁻¹ • f' u - L) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [e, norm_smul, Real.norm_of_nonneg hpos.le, ← dist_eq_norm, mul_comm]
      exact mul_le_mul h1.le hu.2.le hpos.le (by positivity)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun u _ => (hg u).hasDerivWithinAt) hb t (Set.right_mem_Icc.mpr ht.1.le)
  simp only [h0, sub_zero] at h
  have ht0 : 0 < t := ht.1
  have e : (t ^ 2)⁻¹ • f t - (2 : ℝ)⁻¹ • L = (t ^ 2)⁻¹ • (f t - (t ^ 2 * 2⁻¹) • L) := by
    rw [smul_sub, smul_smul]
    congr 2
    field_simp
  rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h' : ‖f t - (t ^ 2 * 2⁻¹) • L‖ ≤ ε / 2 * t * t := by simpa using h
  calc (t ^ 2)⁻¹ * ‖f t - (t ^ 2 * 2⁻¹) • L‖ ≤ (t ^ 2)⁻¹ * (ε / 2 * t * t) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- `Γ'ᵢⱼ(t)/t → 2|Hᵢⱼ|²` for `i ≠ j`; on the diagonal some limit exists. -/
theorem exists_tendsto_probRate_div {H : Matrix n n ℂ} (hH : H.IsHermitian) (i j : n) :
    ∃ L, Tendsto (fun t => t⁻¹ * probRate H i j t) (𝓝[>] 0) (𝓝 L) ∧
      (i ≠ j → L = 2 * ‖H i j‖ ^ 2) := by
  obtain ⟨L, hL, hL'⟩ := exists_hasDerivAt_probRate H i j
  exact ⟨L, by simpa [probRate_zero hH] using hL.tendsto_slope_zero_right, hL'⟩

/-- `(Γ(s)⁻¹)ₖⱼ/s² → -|Hₖⱼ|²` for `k ≠ j`. -/
theorem tendsto_inv_div_sq {H : Matrix n n ℂ} (hH : H.IsHermitian) {k j : n} (hkj : k ≠ j) :
    Tendsto (fun s => (s ^ 2)⁻¹ * ((ofHamiltonian H hH).Γ s)⁻¹ k j) (𝓝[>] 0)
      (𝓝 (-‖H k j‖ ^ 2)) := by
  set P := ofHamiltonian H hH
  choose L hL hL' using fun l => exists_tendsto_probRate_div hH k l
  have h1 : ∀ l, Tendsto (fun s => (s ^ 2)⁻¹ * (P.Γ s k l - (1 : Matrix n n ℝ) k l)) (𝓝[>] 0)
      (𝓝 (2⁻¹ * L l)) := fun l => by
    refine tendsto_div_sq_of_deriv (f := fun s => P.Γ s k l - (1 : Matrix n n ℝ) k l)
      (fun t => (hasDerivAt_ofHamiltonian_Γ hH t k l).sub_const _) ?_ (probRate_zero hH k l) (hL l)
    simp [P.init]
  have h2 := tendsto_finsetSum Finset.univ fun l _ =>
    (h1 l).mul ((tendsto_inv_ofHamiltonian_Γ hH l j).mono_left nhdsWithin_le_nhds)
  have e : ∑ l, 2⁻¹ * L l * (1 : Matrix n n ℝ) l j = ‖H k j‖ ^ 2 := by
    simp [Matrix.one_apply, hL' j hkj]
  rw [e] at h2
  refine h2.neg.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_det_ne_zero hH)] with s hs
  have h3 : (P.Γ s - 1) * (P.Γ s)⁻¹ = 1 - (P.Γ s)⁻¹ := by
    rw [sub_mul, mul_nonsing_inv _ hs.isUnit, one_mul]
  have h4 := congrFun (congrFun h3 k) j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_ne hkj, zero_sub] at h4
  simp only [Matrix.sub_apply] at h4
  rw [← neg_eq_iff_eq_neg] at h4
  rw [← h4, mul_neg, Finset.mul_sum]
  simp only [mul_assoc]
  rfl

/-- If `Hᵢⱼ = 0`, `i ≠ j`, then `Γ'ᵢⱼ(t)/t³ → |∑ₖ Hᵢₖ Hₖⱼ|²`. -/
theorem tendsto_probRate_div_cube {H : Matrix n n ℂ} {i j : n} (hij : i ≠ j) (h0 : H i j = 0) :
    Tendsto (fun t => (t ^ 3)⁻¹ * probRate H i j t) (𝓝[>] 0) (𝓝 (‖∑ k, H i k * H k j‖ ^ 2)) := by
  set m := ∑ k, H i k * H k j
  set U := fun t : ℝ => hamiltonianEvolution H t i j
  set W := fun t : ℝ => ((-Complex.I) • H * hamiltonianEvolution H t) i j with hW
  have hU0 : U 0 = 0 := by simp [U, hamiltonianEvolution_zero, Matrix.one_apply_ne hij]
  have hW0 : W 0 = 0 := by simp [W, hamiltonianEvolution_zero, h0]
  have hWd : HasDerivAt W (-m) 0 := by
    have h2 : HasDerivAt W
        (((-Complex.I) • H * ((-Complex.I) • H * hamiltonianEvolution H 0)) i j) 0 := by
      simp only [hW, Matrix.mul_apply (M := (-Complex.I) • H)]
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := hasDerivAt_hamiltonianEvolution_apply H 0 k j
      rw [Matrix.mul_apply] at this
      exact this.const_mul _
    convert h2 using 1
    rw [hamiltonianEvolution_zero, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_apply, Matrix.mul_apply]
    simp [m]
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • W t) (𝓝[>] 0) (𝓝 (-m)) := by
    simpa [hW0] using hWd.tendsto_slope_zero_right
  have h2 := tendsto_div_sq_of_deriv (f := U) (f' := W)
    (fun t => hasDerivAt_hamiltonianEvolution_apply H t i j) hU0 hW0 h1
  have h3 := (h2.inner (𝕜 := ℝ) h1).const_mul 2
  have e : 2 * inner ℝ ((2 : ℝ)⁻¹ • -m) (-m) = ‖m‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_neg]
    ring
  rw [e] at h3
  refine h3.congr fun t => ?_
  rw [real_inner_smul_left, real_inner_smul_right, probRate]
  change _ = (t ^ 3)⁻¹ * (2 * inner ℝ (U t) (W t))
  rw [show (t ^ 3)⁻¹ = (t ^ 2)⁻¹ * t⁻¹ by rw [← mul_inv]; ring_nf]
  ring

/-- **Two-step balance** from `j` to `i`: the squared modulus of the interfering sum over
intermediate sites, minus twice its incoherent counterpart. -/
noncomputable def twoStepBalance (H : Matrix n n ℂ) (i j : n) : ℝ :=
  ‖∑ k, H i k * H k j‖ ^ 2 - 2 * ∑ k, ‖H i k‖ ^ 2 * ‖H k j‖ ^ 2

/-- The rate `∑ₖ Γ'ᵢₖ(t) (Γ(s)⁻¹)ₖⱼ` is `t³ (A + (s/t)² B)` with `A → |∑ₖ Hᵢₖ Hₖⱼ|²` and
`B → -2 ∑ₖ |Hᵢₖ|² |Hₖⱼ|²`. -/
theorem exists_rate_expansion {H : Matrix n n ℂ} (hH : H.IsHermitian) {i j : n} (hij : i ≠ j)
    (h0 : H i j = 0) : ∃ A B : ℝ × ℝ → ℝ,
      Tendsto A (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (‖∑ k, H i k * H k j‖ ^ 2)) ∧
      Tendsto B (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (-(2 * ∑ k, ‖H i k‖ ^ 2 * ‖H k j‖ ^ 2))) ∧
      ∀ t s, 0 < t → 0 < s →
        ∑ k, probRate H i k t * ((ofHamiltonian H hH).Γ s)⁻¹ k j =
          t ^ 3 * (A (t, s) + (s / t) ^ 2 * B (t, s)) := by
  set P := ofHamiltonian H hH
  choose L hL hL' using fun k => exists_tendsto_probRate_div hH i k
  refine ⟨fun p => (p.1 ^ 3)⁻¹ * probRate H i j p.1 * (P.Γ p.2)⁻¹ j j,
    fun p => ∑ k ∈ Finset.univ.erase j,
      p.1⁻¹ * probRate H i k p.1 * ((p.2 ^ 2)⁻¹ * (P.Γ p.2)⁻¹ k j), ?_, ?_, ?_⟩
  · have := ((tendsto_probRate_div_cube hij h0).comp tendsto_fst).mul
      (((tendsto_inv_ofHamiltonian_Γ hH j j).mono_left nhdsWithin_le_nhds).comp
        (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))))
    simpa using this
  · have := tendsto_finsetSum (Finset.univ.erase j) fun k hk =>
      ((hL k).comp tendsto_fst).mul ((tendsto_inv_div_sq hH (Finset.ne_of_mem_erase hk)).comp
        (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))))
    have e : ∑ k ∈ Finset.univ.erase j, L k * -‖H k j‖ ^ 2 =
        -(2 * ∑ k, ‖H i k‖ ^ 2 * ‖H k j‖ ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h0, mul_add, Finset.mul_sum, neg_add,
        ← Finset.sum_neg_distrib]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero, neg_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [h0]
      · rw [hL' k hik]; ring
    rw [e] at this
    exact this
  · intro t s ht hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun k _ => by field_simp

/-- A missing transition with positive balance has nonnegative rates near `0⁺`. -/
theorem eventually_rate_nonneg_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian) {i j : n}
    (hij : i ≠ j) (h0 : H i j = 0) (hq : 0 < twoStepBalance H i j) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, p.2 ≤ p.1 →
      0 ≤ ∑ k, probRate H i k p.1 * ((ofHamiltonian H hH).Γ p.2)⁻¹ k j := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_rate_expansion hH hij h0
  have hS : 0 ≤ 2 * ∑ k, ‖H i k‖ ^ 2 * ‖H k j‖ ^ 2 := by positivity
  rw [twoStepBalance] at hq
  filter_upwards [hA.eventually (lt_mem_nhds (show 0 < _ by linarith)),
    (hA.add hB).eventually (lt_mem_nhds (show 0 < _ by linarith)),
    tendsto_fst.eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)),
    tendsto_snd.eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))]
    with p h1 h2 ht hs hst
  have ht' : 0 < p.1 := ht
  have hs' : 0 < p.2 := hs
  rw [h p.1 p.2 ht' hs']
  have hr1 : (p.2 / p.1) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one ht').mpr hst)
  have hr0 : 0 ≤ (p.2 / p.1) ^ 2 := by positivity
  refine mul_nonneg (by positivity) ?_
  change 0 < A p at h1
  change 0 < A p + B p at h2
  change 0 ≤ A p + (p.2 / p.1) ^ 2 * B p
  nlinarith [mul_nonneg (sub_nonneg.mpr hr1) h1.le, mul_nonneg hr0 h2.le]

/-- **Sufficient criterion.** If every missing transition has positive two-step balance, the
process is divisible on some `[0, T]` with `T > 0`. -/
theorem exists_isDivisibleUntil_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hq : ∀ i j, i ≠ j → H i j = 0 → 0 < twoStepBalance H i j) :
    ∃ T, 0 < T ∧ (ofHamiltonian H hH).IsDivisibleUntil T :=
  exists_isDivisibleUntil_of_rate_nonneg hH fun i j hij => by
    by_cases h0 : H i j = 0
    · exact eventually_rate_nonneg_of_balance hH hij h0 (hq i j hij h0)
    · exact (eventually_rate_nonneg_of_ne_zero hH hij h0).mono fun _ h _ => h

/-- **Obstruction.** One missing transition with negative two-step balance makes the process
indivisible on every window `[0, T]`, `T > 0`. -/
theorem not_isDivisibleUntil_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian) {i j : n}
    (hij : i ≠ j) (h0 : H i j = 0) (hq : twoStepBalance H i j < 0) {T : ℝ} (hT : 0 < T) :
    ¬ (ofHamiltonian H hH).IsDivisibleUntil T := by
  intro hdiv
  set P := ofHamiltonian H hH
  obtain ⟨A, B, hA, hB, h⟩ := exists_rate_expansion hH hij h0
  have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk tendsto_id
  rw [twoStepBalance, sub_eq_add_neg] at hq
  obtain ⟨s, ⟨hneg, hdet⟩, hs0, hsT⟩ := (((((hA.add hB).comp hdiag).eventually
    (gt_mem_nhds hq)).and (nhdsWithin_le_nhds (eventually_det_ne_zero hH))).and
      (Ioo_mem_nhdsGT hT)).exists
  have hder : HasDerivAt (fun u => (P.Γ u * (P.Γ s)⁻¹) i j)
      (∑ k, probRate H i k s * (P.Γ s)⁻¹ k j) s := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_ofHamiltonian_Γ hH s i k).mul_const _
  have hrate : ∑ k, probRate H i k s * (P.Γ s)⁻¹ k j < 0 := by
    rw [h s s hs0 hs0, div_self hs0.ne', one_pow, one_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  obtain ⟨u, hu, hu0, huT⟩ := ((hder.tendsto_slope_zero_right.eventually
    (gt_mem_nhds hrate)).and (Ioo_mem_nhdsGT (sub_pos.mpr hsT))).exists
  obtain ⟨D, hD, hfac⟩ := (isDivisionEventUntil_iff.mp (hdiv s hs0.le hsT.le)).2 (s + u)
    (by linarith) (by linarith)
  have hDe : P.Γ (s + u) * (P.Γ s)⁻¹ = D := by
    rw [hfac, Matrix.mul_assoc, mul_nonsing_inv _ hdet.isUnit, Matrix.mul_one]
  have h1 : (P.Γ (s + u) * (P.Γ s)⁻¹) i j = D i j := by rw [hDe]
  have h2 : (P.Γ s * (P.Γ s)⁻¹) i j = 0 := by
    rw [mul_nonsing_inv _ hdet.isUnit, Matrix.one_apply_ne hij]
  change u⁻¹ * ((P.Γ (s + u) * (P.Γ s)⁻¹) i j - (P.Γ s * (P.Γ s)⁻¹) i j) < 0 at hu
  rw [h1, h2, sub_zero] at hu
  exact absurd hu (not_lt.mpr
    (mul_nonneg (inv_nonneg.mpr hu0.le) (nonneg_of_mem_colStochastic hD)))

omit [DecidableEq n] in
/-- With a single intermediate site the balance is negative: no other path can interfere. -/
theorem twoStepBalance_neg_of_unique {H : Matrix n n ℂ} {i j k : n} (hi : H i k ≠ 0)
    (hj : H k j ≠ 0) (hu : ∀ l, l ≠ k → H i l * H l j = 0) : twoStepBalance H i j < 0 := by
  have e1 : ∑ l, H i l * H l j = H i k * H k j :=
    Finset.sum_eq_single k (fun l _ hl => hu l hl) (by simp)
  have e2 : ∑ l, ‖H i l‖ ^ 2 * ‖H l j‖ ^ 2 = ‖H i k‖ ^ 2 * ‖H k j‖ ^ 2 :=
    Finset.sum_eq_single k (fun l _ hl => by
      rw [← mul_pow, ← norm_mul, hu l hl]; simp) (by simp)
  rw [twoStepBalance, e1, e2, norm_mul, mul_pow]
  have := norm_pos_iff.mpr hi
  have := norm_pos_iff.mpr hj
  nlinarith [show 0 < ‖H i k‖ ^ 2 * ‖H k j‖ ^ 2 by positivity]

end ISM
