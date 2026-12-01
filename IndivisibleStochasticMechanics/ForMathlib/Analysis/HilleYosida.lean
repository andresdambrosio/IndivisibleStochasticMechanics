/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.ForMathlib.Analysis.StronglyContSemigroup

/-!
# The Hille–Yosida theorem: generation of C₀ semigroups

Candidate for upstreaming to Mathlib, together with `StronglyContSemigroup`.

If `A` is densely defined and, for every `l > 0`, `l - A` is a bijection from the domain onto
`E` with `‖(l - A)⁻ⁿ‖ ≤ M / lⁿ` for all `n`, then `A` generates a C₀ semigroup with
`‖T t‖ ≤ M` (contractions for `M = 1`)
(Hille 1948, Yosida 1948; see Engel–Nagel, *One-Parameter Semigroups for Linear Evolution
Equations*, 2000, ch. II). We follow Yosida's proof:

* the **Yosida approximations** `A_l = l² R(l) - l` are bounded, commute, and `A_l x → A x` on
  the domain (`HilleYosidaData.tendsto_yosida`);
* `T_l(t) = exp (t A_l)` satisfy `‖T_l(t)‖ ≤ M` (`HilleYosidaData.norm_approx_le`), by summing
  the exponential series of `t l² R(l)` with the power bounds; the mean value inequality
  gives `‖T_l(t) x - T_m(t) x‖ ≤ M² t ‖A_l x - A_m x‖`
  (`HilleYosidaData.norm_approx_sub_le`);
* hence `T_l(t) y` converges for every `y` (by density), and the limit is a C₀ semigroup
  bounded by `M` (`HilleYosidaData.semigroup`);
* its generator extends `A`; since `1 - A` is onto and `1 - B` is injective for the generator
  `B` of a bounded semigroup, the two coincide (`HilleYosidaData.generator_semigroup`).

The main statement is `StronglyContSemigroup.exists_generator_eq`. The necessary half is
`StronglyContSemigroup.bijective_sub_generator`, with `norm_resolvent_le`.

Rescaling by `e^{ω t}` (`StronglyContSemigroup.expShift`) shifts the generator by `ω`
(`generator_expShift`), which gives the general growth bound `‖T t‖ ≤ M e^{ω t}`
(`exists_generator_eq_add`). Working with the power bounds directly avoids the usual
renorming argument. Conversely, every C₀ semigroup with `‖T t‖ ≤ M e^{ω t}` satisfies the
power bounds `‖R(l)ⁿ‖ ≤ M / (l - ω)ⁿ` (`norm_resolvent_iterate_le`).
-/

@[expose] public section

open Filter Topology NNReal

/-- `‖exp B‖ ≤ e^{‖B‖}` in a Banach algebra with `‖1‖ ≤ 1`. -/
theorem NormedSpace.norm_exp_le_exp_norm_of_norm_one_le {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸]
    [Algebra ℚ 𝔸] [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (B : 𝔸) :
    ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  have hA := NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) B
  have hR := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖B‖
  rw [← Real.exp_eq_exp_ℝ] at hR
  refine hA.norm_le_of_bounded hR fun n => ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
  gcongr
  rcases n with _ | n
  · simpa using h1
  · exact norm_pow_le' B n.succ_pos

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace StronglyContSemigroup

/-- If `‖R‖ ≤ 1 / l` then `‖Rⁿ‖ ≤ 1 / lⁿ`: the contraction case of the power bounds. -/
theorem norm_pow_le_of_norm_le_inv {R : E →L[𝕜] E} {l : ℝ} (h : ‖R‖ ≤ 1 / l)
    (n : ℕ) : ‖R ^ n‖ ≤ 1 / l ^ n := by
  rcases n with _ | n
  · rw [pow_zero, pow_zero, div_one]; exact ContinuousLinearMap.norm_id_le
  · calc ‖R ^ (n + 1)‖ ≤ ‖R‖ ^ (n + 1) := norm_pow_le' R n.succ_pos
      _ ≤ (1 / l) ^ (n + 1) := by gcongr
      _ = 1 / l ^ (n + 1) := by rw [one_div_pow]

/-- The hypotheses of the **Hille–Yosida theorem**: `A` is densely defined, and for every
`l > 0` the operator `l - A` is a bijection from the domain onto `E` whose inverse `R l`
satisfies the power bounds `‖R(l)ⁿ‖ ≤ M / lⁿ`. Contractions are the case `M = 1`, where the
bound for `n = 1` implies the others (`norm_pow_le_of_norm_le_inv`). -/
structure HilleYosidaData (A : E →ₗ.[𝕜] E) where
  R : ℝ → E →L[𝕜] E
  mem_domain : ∀ l, 0 < l → ∀ y, R l y ∈ A.domain
  apply_R : ∀ l (hl : 0 < l) y, A ⟨R l y, mem_domain l hl y⟩ = (l : 𝕜) • R l y - y
  R_apply : ∀ l, 0 < l → ∀ x : A.domain, R l ((l : 𝕜) • (x : E) - A x) = x
  M : ℝ
  norm_R_pow_le : ∀ l, 0 < l → ∀ n : ℕ, ‖R l ^ n‖ ≤ M / l ^ n
  dense : Dense (A.domain : Set E)

namespace HilleYosidaData

variable {A : E →ₗ.[𝕜] E} (D : HilleYosidaData A)

theorem M_nonneg : 0 ≤ D.M := by
  have := D.norm_R_pow_le 1 one_pos 0
  rw [pow_zero, pow_zero, div_one] at this
  exact (norm_nonneg _).trans this

/-- `‖R(l)‖ ≤ M / l`. -/
theorem norm_R_le (l : ℝ) (hl : 0 < l) : ‖D.R l‖ ≤ D.M / l := by
  simpa using D.norm_R_pow_le l hl 1

/-- `l R(l) x - x = R(l) (A x)` on the domain. -/
theorem smul_R_sub (l : ℝ) (hl : 0 < l) (x : A.domain) :
    (l : 𝕜) • D.R l x - x = D.R l (A x) := by
  have := D.R_apply l hl x
  rw [map_sub, map_smul] at this
  set a := (l : 𝕜) • D.R l x
  set b := D.R l (A x)
  rw [← this]; abel

/-- `‖R(l) y‖ ≤ M ‖y‖ / l`. -/
theorem norm_R_apply_le (l : ℝ) (hl : 0 < l) (y : E) : ‖D.R l y‖ ≤ D.M * ‖y‖ / l := by
  calc ‖D.R l y‖ ≤ D.M / l * ‖y‖ := (D.R l).le_of_opNorm_le (D.norm_R_le l hl) y
    _ = D.M * ‖y‖ / l := by ring

/-- `‖l R(l) y‖ ≤ M ‖y‖`. -/
theorem norm_smul_R_le (l : ℝ) (hl : 0 < l) (y : E) : ‖(l : 𝕜) • D.R l y‖ ≤ D.M * ‖y‖ := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hl]
  calc l * ‖D.R l y‖ ≤ l * (D.M * ‖y‖ / l) := by gcongr; exact D.norm_R_apply_le l hl y
    _ = D.M * ‖y‖ := by field_simp

/-- `M δ ≤ ε` and `δ ≤ ε` for `δ = ε / (M + 1)`. -/
theorem mul_div_M_le {ε : ℝ} (hε : 0 < ε) : D.M * (ε / (D.M + 1)) ≤ ε ∧ ε / (D.M + 1) ≤ ε := by
  have hM := D.M_nonneg
  refine ⟨?_, div_le_self hε.le (by linarith)⟩
  calc D.M * (ε / (D.M + 1)) ≤ (D.M + 1) * (ε / (D.M + 1)) := by
        gcongr; linarith
    _ = ε := by field_simp

/-- `l R(l) x → x` as `l → ∞`, for `x` in the domain. -/
theorem tendsto_smul_R_of_mem (x : A.domain) :
    Tendsto (fun l : ℝ => (l : 𝕜) • D.R l x) atTop (𝓝 (x : E)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun l : ℝ => D.M * ‖A x‖ / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [D.smul_R_sub l hl]
  exact D.norm_R_apply_le l hl _

/-- `l R(l) y → y` for every `y`, by density. -/
theorem tendsto_smul_R (y : E) :
    Tendsto (fun l : ℝ => (l : 𝕜) • D.R l y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM := D.M_nonneg
  obtain ⟨hδ1, hδ2⟩ := D.mul_div_M_le (ε := ε / 3) (by positivity)
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (D.dense y) (ε / 3 / (D.M + 1))
    (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (D.tendsto_smul_R_of_mem ⟨x, hx⟩) (ε / 3)
    (by positivity)
  refine ⟨max N 1, fun l hl => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hl)
  have h1 := hN l ((le_max_left _ _).trans hl)
  have h2 : dist ((l : 𝕜) • D.R l y) ((l : 𝕜) • D.R l x) ≤ D.M * dist y x := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub]
    exact D.norm_smul_R_le l hl0 _
  have h4 : D.M * dist y x ≤ ε / 3 := (mul_le_mul_of_nonneg_left hxy.le hM).trans hδ1
  calc dist ((l : 𝕜) • D.R l y) y ≤ dist ((l : 𝕜) • D.R l y) ((l : 𝕜) • D.R l x) +
        dist ((l : 𝕜) • D.R l x) x + dist x y := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h3 : dist x y < ε / 3 := by rw [dist_comm]; exact hxy.trans_le hδ2
        linarith
    _ = ε := by ring

/-- The resolvent identity `R(m) y - R(l) y = (l - m) R(l) R(m) y`. -/
theorem resolvent_identity (l m : ℝ) (hl : 0 < l) (hm : 0 < m) (y : E) :
    D.R m y - D.R l y = ((l - m : ℝ) : 𝕜) • D.R l (D.R m y) := by
  have h := D.R_apply l hl ⟨_, D.mem_domain m hm y⟩
  rw [D.apply_R m hm y] at h
  simp only at h
  have e : (l : 𝕜) • D.R m y - ((m : 𝕜) • D.R m y - y) =
      ((l - m : ℝ) : 𝕜) • D.R m y + y := by
    push_cast; rw [sub_smul]; abel
  rw [e, _root_.map_add, map_smul] at h
  exact (eq_sub_of_add_eq h).symm

/-- The resolvents commute. -/
theorem R_comm (l m : ℝ) (hl : 0 < l) (hm : 0 < m) (y : E) :
    D.R l (D.R m y) = D.R m (D.R l y) := by
  rcases eq_or_ne l m with rfl | hlm
  · rfl
  have h1 := D.resolvent_identity l m hl hm y
  have h2 := D.resolvent_identity m l hm hl y
  have hne : ((l - m : ℝ) : 𝕜) ≠ 0 := by
    rw [Ne, RCLike.ofReal_eq_zero, sub_eq_zero]; exact hlm
  apply smul_right_injective E hne
  simp only
  rw [← h1, show ((l - m : ℝ) : 𝕜) = -((m - l : ℝ) : 𝕜) by push_cast; ring, neg_smul, ← h2]
  abel

/-- The resolvents commute, as operators. -/
theorem R_comm_op (l m : ℝ) (hl : 0 < l) (hm : 0 < m) : D.R l * D.R m = D.R m * D.R l :=
  ContinuousLinearMap.ext fun y => D.R_comm l m hl hm y

/-- The Yosida approximation `A_l = l² R(l) - l`. -/
noncomputable def yosida (l : ℝ) : E →L[𝕜] E :=
  ((l ^ 2 : ℝ) : 𝕜) • D.R l - (l : 𝕜) • ContinuousLinearMap.id 𝕜 E

/-- `A_l x = l R(l) (A x)` on the domain. -/
theorem yosida_apply_mem (l : ℝ) (hl : 0 < l) (x : A.domain) :
    D.yosida l x = (l : 𝕜) • D.R l (A x) := by
  rw [← D.smul_R_sub l hl, yosida]
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_sub, smul_smul]
  push_cast; ring_nf

/-- `A_l x → A x` as `l → ∞`, for `x` in the domain. -/
theorem tendsto_yosida (x : A.domain) :
    Tendsto (fun l : ℝ => D.yosida l x) atTop (𝓝 (A x)) := by
  refine (D.tendsto_smul_R (A x)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (D.yosida_apply_mem l hl x).symm

/-- The Yosida approximations commute. -/
theorem yosida_comm (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    Commute (D.yosida l) (D.yosida m) := by
  have hc : Commute (D.R l) (D.R m) := D.R_comm_op l m hl hm
  unfold yosida
  rw [← ContinuousLinearMap.one_def]
  exact ((hc.smul_left _).smul_right _ |>.sub_right ((Commute.one_right _).smul_right _))
    |>.sub_left (((Commute.one_left _).smul_right _).smul_left _ |>.sub_right
      ((Commute.one_left _).smul_right _ |>.smul_left _))

/-- `exp (r • 1) = e^r • 1`. -/
theorem exp_smul_one [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] (r : ℝ) :
    NormedSpace.exp ((r : 𝕜) • (1 : E →L[𝕜] E)) = (Real.exp r : 𝕜) • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  congr 1
  exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜) r).symm

/-- `‖exp (t A_l)‖ ≤ M` for `t ≥ 0`, from the power bounds on the resolvent. -/
theorem norm_exp_yosida_le [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] (l : ℝ) (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp ((t : 𝕜) • D.yosida l)‖ ≤ D.M := by
  set X : E →L[𝕜] E := ((t * l ^ 2 : ℝ) : 𝕜) • D.R l
  have e : (t : 𝕜) • D.yosida l = X + ((-(t * l) : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
    simp only [yosida, X, ← ContinuousLinearMap.one_def, smul_sub, smul_smul]
    push_cast; rw [sub_eq_add_neg, ← neg_smul]
  have hc : Commute X (((-(t * l) : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) :=
    ((Commute.one_right X).smul_right _)
  rw [e, NormedSpace.exp_add_of_commute hc, exp_smul_one]
  have h1 : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hM := D.M_nonneg
  have hX : ‖NormedSpace.exp X‖ ≤ D.M * Real.exp (t * l) := by
    have hA := NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) X
    have hR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * l)).mul_left D.M
    rw [← Real.exp_eq_exp_ℝ] at hR
    refine hA.norm_le_of_bounded hR fun n => ?_
    rw [norm_smul, norm_inv, RCLike.norm_natCast]
    simp only [smul_eq_mul]
    rw [show X ^ n = ((t * l ^ 2 : ℝ) : 𝕜) ^ n • D.R l ^ n from smul_pow _ _ _, norm_smul,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have hl0 : l ^ n ≠ 0 := pow_ne_zero _ hl.ne'
    calc ((n.factorial : ℝ))⁻¹ * ((t * l ^ 2) ^ n * ‖D.R l ^ n‖)
        ≤ ((n.factorial : ℝ))⁻¹ * ((t * l ^ 2) ^ n * (D.M / l ^ n)) := by
          gcongr; exact D.norm_R_pow_le l hl n
      _ = D.M * (((n.factorial : ℝ))⁻¹ * (t * l) ^ n) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
          field_simp
  calc ‖NormedSpace.exp X * (Real.exp (-(t * l)) : 𝕜) • 1‖
      ≤ ‖NormedSpace.exp X‖ * ‖(Real.exp (-(t * l)) : 𝕜) • (1 : E →L[𝕜] E)‖ := norm_mul_le _ _
    _ ≤ D.M * Real.exp (t * l) * Real.exp (-(t * l)) := by
        refine mul_le_mul hX ?_ (norm_nonneg _) (by positivity)
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le h1
    _ = D.M := by rw [mul_assoc, ← Real.exp_add]; simp

section Approx

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)]

/-- The approximating semigroups `T_l(t) = exp (t A_l)`. -/
noncomputable def approx (l t : ℝ) : E →L[𝕜] E := NormedSpace.exp ((t : 𝕜) • D.yosida l)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- `‖T_l(t)‖ ≤ M`. -/
theorem norm_approx_le (l : ℝ) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) : ‖D.approx l t‖ ≤ D.M :=
  D.norm_exp_yosida_le l hl ht

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- `‖T_l(t) x‖ ≤ M ‖x‖`. -/
theorem norm_approx_apply_le (l : ℝ) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖D.approx l t x‖ ≤ D.M * ‖x‖ :=
  (D.approx l t).le_of_opNorm_le (D.norm_approx_le l hl ht) x

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The semigroup law for `T_l`. -/
theorem approx_add (l s t : ℝ) : D.approx l (s + t) = D.approx l s * D.approx l t := by
  rw [approx, approx, approx, RCLike.ofReal_add, add_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _)]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- `T_l(0) = 1`. -/
theorem approx_zero (l : ℝ) : D.approx l 0 = 1 := by simp [approx]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- The approximating semigroups commute. -/
theorem commute_approx (l m s t : ℝ) (hl : 0 < l) (hm : 0 < m) :
    Commute (D.approx l s) (D.approx m t) :=
  (((D.yosida_comm l m hl hm).smul_left _).smul_right _).exp

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- `A_l` commutes with `T_m(t)`. -/
theorem commute_yosida_approx (l m t : ℝ) (hl : 0 < l) (hm : 0 < m) :
    Commute (D.yosida l) (D.approx m t) :=
  ((D.yosida_comm l m hl hm).smul_right _).exp_right

/-- The derivative of `ℝ → 𝕜`, `u ↦ u`. -/
theorem hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun u : ℝ => (u : 𝕜)) 1 s := by
  simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := s)

/-- `‖T_l(t) x - T_m(t) x‖ ≤ M² t ‖A_l x - A_m x‖`. -/
theorem norm_approx_sub_le (l m : ℝ) (hl : 0 < l) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖D.approx m t x - D.approx l t x‖ ≤ D.M * (D.M * ‖D.yosida m x - D.yosida l x‖) * t := by
  set Bl := D.yosida l
  set Bm := D.yosida m
  let F : 𝕜 → E →L[𝕜] E := fun v => NormedSpace.exp (((t : 𝕜) - v) • Bl) *
    NormedSpace.exp (v • Bm)
  have hF : ∀ v : 𝕜, HasDerivAt F (NormedSpace.exp (((t : 𝕜) - v) • Bl) *
      NormedSpace.exp (v • Bm) * (Bm - Bl)) v := by
    intro v
    have h1 : HasDerivAt (fun v : 𝕜 => NormedSpace.exp (((t : 𝕜) - v) • Bl))
        ((-1 : 𝕜) • (NormedSpace.exp (((t : 𝕜) - v) • Bl) * Bl)) v :=
      (hasDerivAt_exp_smul_const (𝕂 := 𝕜) Bl ((t : 𝕜) - v)).scomp v
        ((hasDerivAt_id v).const_sub _)
    have h2 := hasDerivAt_exp_smul_const (𝕂 := 𝕜) Bm v
    convert h1.mul h2 using 1
    have hc : Commute Bl (NormedSpace.exp (v • Bm)) :=
      ((D.yosida_comm l m hl hm).smul_right _).exp_right
    rw [neg_one_smul, neg_mul, mul_assoc _ Bl, hc.eq, mul_sub]
    simp only [mul_assoc]
    abel
  let f : ℝ → E := fun s => F s x
  set w := Bm x - Bl x
  have hf : ∀ s : ℝ, HasDerivAt f (NormedSpace.exp (((t : 𝕜) - s) • Bl)
      (NormedSpace.exp ((s : 𝕜) • Bm) w)) s := by
    intro s
    have := ((hF s).clm_apply (hasDerivAt_const (s : 𝕜) x)).scomp s (hasDerivAt_ofReal s)
    refine this.congr_deriv ?_
    simp [w, map_sub]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (C := D.M * (D.M * ‖w‖))
    (a := 0) (b := t) (fun s _ => (hf s).hasDerivWithinAt) (fun s hs => ?_) t ⟨ht, le_rfl⟩
  · simp only [f, F, sub_zero, sub_self, zero_smul, NormedSpace.exp_zero, one_mul,
      RCLike.ofReal_zero, mul_one] at hb
    simpa only [approx] using hb
  · have e1 : NormedSpace.exp (((t : 𝕜) - s) • Bl) = D.approx l (t - s) := by
      simp [approx, Bl]
    rw [e1]
    refine (D.norm_approx_apply_le l hl (by linarith [hs.2]) _).trans ?_
    exact mul_le_mul_of_nonneg_left (D.norm_approx_apply_le m hm hs.1 w) D.M_nonneg

omit [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- `d/ds T_l(s) x = T_l(s) A_l x`. -/
theorem hasDerivAt_approx (l : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (fun u : ℝ => D.approx l u x) (D.approx l s (D.yosida l x)) s := by
  have := ((hasDerivAt_exp_smul_const (𝕂 := 𝕜) (D.yosida l) (s : 𝕜)).clm_apply
    (hasDerivAt_const (s : 𝕜) x)).scomp s (hasDerivAt_ofReal s)
  refine this.congr_deriv ?_
  simp [approx]

omit [NormedAlgebra ℚ (E →L[𝕜] E)] in
/-- `‖T_l(t) x - x - t z‖ ≤ t C` when `‖T_l(s) A_l x - z‖ ≤ C` on `[0, t]`. -/
theorem norm_approx_sub_sub_le (l : ℝ) {t : ℝ} (ht : 0 ≤ t) (x z : E) {C : ℝ}
    (hC : ∀ s ∈ Set.Ico 0 t, ‖D.approx l s (D.yosida l x) - z‖ ≤ C) :
    ‖D.approx l t x - x - (t : 𝕜) • z‖ ≤ C * t := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => D.approx l u x - x - (u : 𝕜) • z)
      (D.approx l s (D.yosida l x) - z) s := by
    intro s
    have h2 : HasDerivAt (fun u : ℝ => (u : 𝕜) • z) z s := by
      simpa using ((hasDerivAt_ofReal (𝕜 := 𝕜) s).smul_const z)
    exact ((D.hasDerivAt_approx l x s).sub_const x).sub h2
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun s _ => (hd s).hasDerivWithinAt) hC t ⟨ht, le_rfl⟩
  simpa [approx_zero] using this

/-- `‖T_l(t) x - x‖ ≤ M t ‖A_l x‖`. -/
theorem norm_approx_sub_self_le (l : ℝ) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖D.approx l t x - x‖ ≤ D.M * ‖D.yosida l x‖ * t := by
  simpa using D.norm_approx_sub_sub_le l ht x 0 (C := D.M * ‖D.yosida l x‖)
    (fun s hs => by simpa using D.norm_approx_apply_le l hl hs.1 _)

/-- For each `y` and `t ≥ 0`, `T_l(t) y` converges as `l → ∞`. -/
theorem exists_tendsto_approx {t : ℝ} (ht : 0 ≤ t) (y : E) :
    ∃ z, Tendsto (fun l : ℝ => D.approx l t y) atTop (𝓝 z) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  have hM := D.M_nonneg
  obtain ⟨hδ1, -⟩ := D.mul_div_M_le (ε := ε / 4) (by positivity)
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (D.dense y) (ε / 4 / (D.M + 1))
    (by positivity)
  have hxy' : ‖y - x‖ ≤ ε / 4 / (D.M + 1) := by rw [← dist_eq_norm]; exact hxy.le
  have hc := (D.tendsto_yosida ⟨x, hx⟩).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / 4 / ((D.M ^ 2 + 1) * (t + 1)))
    (by positivity)
  refine ⟨max N 1, fun m hm l hl => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hm)
  have hl0 : 0 < l := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hl)
  have h1 : dist (D.approx m t y) (D.approx m t x) ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    exact (D.norm_approx_apply_le m hm0 ht _).trans
      ((mul_le_mul_of_nonneg_left hxy' hM).trans hδ1)
  have h3 : dist (D.approx l t x) (D.approx l t y) ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
    exact (D.norm_approx_apply_le l hl0 ht _).trans
      ((mul_le_mul_of_nonneg_left hxy' hM).trans hδ1)
  have h2 : dist (D.approx m t x) (D.approx l t x) ≤ ε / 4 := by
    have hd := hN m ((le_max_left _ _).trans hm) l ((le_max_left _ _).trans hl)
    rw [dist_eq_norm] at hd ⊢
    calc ‖D.approx m t x - D.approx l t x‖
        ≤ D.M * (D.M * ‖D.yosida m x - D.yosida l x‖) * t :=
          D.norm_approx_sub_le l m hl0 hm0 ht x
      _ = (D.M ^ 2 * t) * ‖D.yosida m x - D.yosida l x‖ := by ring
      _ ≤ ((D.M ^ 2 + 1) * (t + 1)) * (ε / 4 / ((D.M ^ 2 + 1) * (t + 1))) :=
          mul_le_mul (by nlinarith [sq_nonneg D.M]) hd.le (norm_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp
  calc dist (D.approx m t y) (D.approx l t y) ≤ dist (D.approx m t y) (D.approx m t x) +
        dist (D.approx m t x) (D.approx l t x) + dist (D.approx l t x) (D.approx l t y) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- The limit `T(t) y = lim_{l → ∞} T_l(t) y`. -/
noncomputable def limFun (t : ℝ) (y : E) : E := limUnder atTop fun l : ℝ => D.approx l t y

/-- `T_l(t) y` converges to `limFun t y`. -/
theorem tendsto_limFun {t : ℝ} (ht : 0 ≤ t) (y : E) :
    Tendsto (fun l : ℝ => D.approx l t y) atTop (𝓝 (D.limFun t y)) :=
  tendsto_nhds_limUnder (D.exists_tendsto_approx ht y)

/-- The limit operator `T(t)`, with `‖T(t)‖ ≤ M`. -/
noncomputable def limOp (t : ℝ≥0) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := D.limFun t
      map_add' := fun y z => tendsto_nhds_unique (D.tendsto_limFun t.coe_nonneg (y + z))
        (by simpa using (D.tendsto_limFun t.coe_nonneg y).add (D.tendsto_limFun t.coe_nonneg z))
      map_smul' := fun c y => tendsto_nhds_unique (D.tendsto_limFun t.coe_nonneg (c • y))
        (by simpa using (D.tendsto_limFun t.coe_nonneg y).const_smul c) }
    D.M fun y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact le_of_tendsto (D.tendsto_limFun t.coe_nonneg y).norm
        ((eventually_gt_atTop 0).mono fun l hl => D.norm_approx_apply_le l hl t.coe_nonneg y)

/-- `limOp` evaluates to the limit. -/
theorem limOp_apply (t : ℝ≥0) (y : E) : D.limOp t y = D.limFun t y := rfl

/-- `T_l(t) y → T(t) y`. -/
theorem tendsto_limOp (t : ℝ≥0) (y : E) :
    Tendsto (fun l : ℝ => D.approx l t y) atTop (𝓝 (D.limOp t y)) :=
  D.tendsto_limFun t.coe_nonneg y

/-- `‖T(t)‖ ≤ M`. -/
theorem norm_limOp_le (t : ℝ≥0) : ‖D.limOp t‖ ≤ D.M :=
  LinearMap.mkContinuous_norm_le _ D.M_nonneg _

/-- `T(0) = 1`. -/
theorem limOp_zero : D.limOp 0 = 1 := by
  ext y
  refine tendsto_nhds_unique (D.tendsto_limOp 0 y) ?_
  simp [approx_zero]

/-- The semigroup law for the limit. -/
theorem limOp_add (s t : ℝ≥0) : D.limOp (s + t) = D.limOp s * D.limOp t := by
  ext y
  refine tendsto_nhds_unique (D.tendsto_limOp (s + t) y) ?_
  have e : ∀ l : ℝ, D.approx l ((s + t : ℝ≥0) : ℝ) y = D.approx l s (D.limOp t y) +
      D.approx l s (D.approx l t y - D.limOp t y) := by
    intro l
    rw [← _root_.map_add, add_sub_cancel, NNReal.coe_add, approx_add]; rfl
  simp_rw [e]
  rw [← add_zero ((D.limOp s * D.limOp t) y)]
  refine (D.tendsto_limOp s _).add ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun l : ℝ => D.M * ‖D.approx l t y - D.limOp t y‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (D.tendsto_limOp t y)).const_mul D.M
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact D.norm_approx_apply_le l hl s.coe_nonneg _

/-- `‖T(t) x - x‖ ≤ M t ‖A x‖` on the domain. -/
theorem norm_limOp_sub_self_le (t : ℝ≥0) (x : A.domain) :
    ‖D.limOp t x - x‖ ≤ D.M * ‖A x‖ * t := by
  refine le_of_tendsto_of_tendsto ((D.tendsto_limOp t x).sub_const _).norm
    ((((D.tendsto_yosida x).norm).const_mul D.M).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact D.norm_approx_sub_self_le l hl t.coe_nonneg x

/-- Strong continuity of the limit at `0`. -/
theorem tendsto_limOp_zero (y : E) : Tendsto (fun t => D.limOp t y) (𝓝 0) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM := D.M_nonneg
  obtain ⟨hδ1, hδ2⟩ := D.mul_div_M_le (ε := ε / 3) (by positivity)
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (D.dense y) (ε / 3 / (D.M + 1))
    (by positivity)
  have hc : Tendsto (fun t : ℝ≥0 => D.M * ‖A ⟨x, hx⟩‖ * t) (𝓝 0) (𝓝 0) := by
    simpa using (NNReal.continuous_coe.tendsto 0).const_mul (D.M * ‖A ⟨x, hx⟩‖)
  filter_upwards [(Metric.tendsto_nhds.mp hc) (ε / 3) (by positivity)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
  have h1 : ‖D.limOp t y - D.limOp t x‖ ≤ ε / 3 := by
    rw [← map_sub]
    refine ((D.limOp t).le_of_opNorm_le (D.norm_limOp_le t) _).trans
      ((mul_le_mul_of_nonneg_left ?_ hM).trans hδ1)
    rw [← dist_eq_norm]; exact hxy.le
  have h2 := D.norm_limOp_sub_self_le t ⟨x, hx⟩
  have h3 : ‖x - y‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]; exact hxy.trans_le hδ2
  rw [dist_eq_norm]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (D.limOp t y) (D.limOp t x) y
  have h5 := norm_sub_le_norm_sub_add_norm_sub (D.limOp t x) x y
  simp only at h2
  linarith

/-- The C₀ semigroup generated by `A`. -/
noncomputable def semigroup : StronglyContSemigroup 𝕜 E where
  toFun := D.limOp
  map_zero' := D.limOp_zero
  map_add' := D.limOp_add
  tendsto_zero' := D.tendsto_limOp_zero

/-- `‖T(h) x - x - h A x‖ ≤ ((M + 1) ‖A x - z‖ + M h ‖A z‖) h` for `x, z` in the domain. -/
theorem norm_limOp_sub_sub_le (h : ℝ≥0) (x z : A.domain) :
    ‖D.limOp h x - x - ((h : ℝ) : 𝕜) • A x‖ ≤
      ((D.M + 1) * ‖A x - z‖ + D.M * h * ‖A z‖) * h := by
  have hM := D.M_nonneg
  have key : ∀ l : ℝ, 0 < l → ‖D.approx l h x - x - ((h : ℝ) : 𝕜) • A x‖ ≤
      (D.M * ‖D.yosida l x - A x‖ + (D.M + 1) * ‖A x - z‖ + D.M * h * ‖D.yosida l z‖) *
        h := by
    intro l hl
    refine D.norm_approx_sub_sub_le l h.coe_nonneg x (A x) fun s hs => ?_
    have e : D.approx l s (D.yosida l x) - A x = D.approx l s (D.yosida l x - A x) +
        D.approx l s (A x - z) + (D.approx l s z - z) + (z - A x) := by
      simp only [map_sub]; abel
    rw [e]
    have h1 := D.norm_approx_apply_le l hl hs.1 (D.yosida l x - A x)
    have h2 := D.norm_approx_apply_le l hl hs.1 (A x - z)
    have h3 := D.norm_approx_sub_self_le l hl hs.1 z
    have h4 : D.M * ‖D.yosida l z‖ * s ≤ D.M * h * ‖D.yosida l z‖ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le hM) (norm_nonneg _)
    have h5 : ‖(z : E) - A x‖ = ‖A x - z‖ := norm_sub_rev _ _
    have g1 := norm_add_le (D.approx l s (D.yosida l x - A x) + D.approx l s (A x - z) +
      (D.approx l s z - z)) ((z : E) - A x)
    have g2 := norm_add_le (D.approx l s (D.yosida l x - A x) + D.approx l s (A x - z))
      (D.approx l s z - z)
    have g3 := norm_add_le (D.approx l s (D.yosida l x - A x)) (D.approx l s (A x - z))
    linarith
  have hf := (((D.tendsto_limOp h x).sub_const (x : E)).sub_const (((h : ℝ) : 𝕜) • A x)).norm
  have hg := ((((((D.tendsto_yosida x).sub_const (A x)).norm.const_mul D.M).add_const
      ((D.M + 1) * ‖A x - z‖)).add
      ((D.tendsto_yosida z).norm.const_mul (D.M * h))).mul_const (h : ℝ))
  rw [sub_self, norm_zero, mul_zero, zero_add] at hg
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact key l hl

/-- The difference quotients of the limit semigroup converge to `A x` on the domain. -/
theorem tendsto_quot (x : A.domain) :
    Tendsto (fun h => D.semigroup.quot h x) (𝓝[>] 0) (𝓝 (A x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM := D.M_nonneg
  have hM1 : 0 < D.M + 1 := by linarith
  obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp (D.dense (A x)) (ε / 2 / (D.M + 1))
    (by positivity)
  have hc : Tendsto (fun h : ℝ≥0 => D.M * (h : ℝ) * ‖A ⟨z, hz⟩‖) (𝓝 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).const_mul D.M).mul_const ‖A ⟨z, hz⟩‖
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((Metric.tendsto_nhds.mp hc) (ε / 2) (by positivity))] with h hh hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hs
  have hh' : (0 : ℝ) < h := hh
  have hb := D.norm_limOp_sub_sub_le h x ⟨z, hz⟩
  have hq : D.semigroup.quot h x - A x =
      ((h : ℝ) : 𝕜)⁻¹ • (D.limOp h x - x - ((h : ℝ) : 𝕜) • A x) := by
    have hne : ((h : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hh'.ne'
    rw [StronglyContSemigroup.quot, smul_sub _ (D.limOp h x - x), smul_smul, inv_mul_cancel₀ hne,
      one_smul]; rfl
  rw [dist_eq_norm, hq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hh']
  have hzx' : ‖A x - z‖ * (D.M + 1) < ε / 2 := by
    rw [← lt_div_iff₀ hM1, ← dist_eq_norm]; exact hzx
  calc (h : ℝ)⁻¹ * ‖D.limOp h x - x - ((h : ℝ) : 𝕜) • A x‖
      ≤ (h : ℝ)⁻¹ * (((D.M + 1) * ‖A x - z‖ + D.M * h * ‖A ⟨z, hz⟩‖) * h) := by gcongr
    _ = (D.M + 1) * ‖A x - z‖ + D.M * h * ‖A ⟨z, hz⟩‖ := by field_simp
    _ < ε := by linarith

/-- The domain of `A` lies in that of the generator, which agrees with `A` there. -/
theorem mem_generator_domain (x : A.domain) :
    ∃ hx : (x : E) ∈ D.semigroup.generator.domain, D.semigroup.generator ⟨x, hx⟩ = A x :=
  D.semigroup.mem_domain_of_tendsto (D.tendsto_quot x)

/-- The growth bound `‖T(t)‖ ≤ M · e^{0 t}`. -/
theorem norm_semigroup_le (t : ℝ≥0) : ‖D.semigroup t‖ ≤ D.M * Real.exp (0 * t) := by
  show ‖D.limOp t‖ ≤ _
  simpa using D.norm_limOp_le t

/-- **The generator of the limit semigroup is `A`.** -/
theorem generator_semigroup : D.semigroup.generator = A := by
  have hle : A.domain ≤ D.semigroup.generator.domain := fun x hx =>
    (D.mem_generator_domain ⟨x, hx⟩).1
  have hge : D.semigroup.generator.domain ≤ A.domain := by
    intro z hz
    set y : E := ((1 : ℝ) : 𝕜) • z - D.semigroup.generator ⟨z, hz⟩
    set x : A.domain := ⟨D.R 1 y, D.mem_domain 1 one_pos y⟩
    obtain ⟨hxB, hBx⟩ := D.mem_generator_domain x
    have hAx := D.apply_R 1 one_pos y
    have h0 := D.semigroup.eq_zero_of_generator_eq_smul D.norm_semigroup_le (l := 1) one_pos
      (⟨x, hxB⟩ - ⟨z, hz⟩) (by
        rw [LinearPMap.map_sub, Submodule.coe_sub, hBx, smul_sub]
        simp only [x] at hAx ⊢
        rw [hAx]
        simp only [y]
        abel)
    have : (x : E) = z := sub_eq_zero.mp (by simpa using h0)
    rw [← this]; exact x.2
  refine LinearPMap.ext (le_antisymm hge hle) fun x hf hg => ?_
  exact (D.mem_generator_domain ⟨x, hg⟩).2

end Approx

end HilleYosidaData

/-- **The Hille–Yosida theorem, generation half.** A densely defined operator `A` such that
`l - A` is invertible with `‖(l - A)⁻ⁿ‖ ≤ M / lⁿ` for every `l > 0` and `n` is the generator
of a C₀ semigroup with `‖T t‖ ≤ M` (contractions for `M = 1`). -/
theorem exists_generator_eq [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (D : HilleYosidaData A) :
    ∃ T : StronglyContSemigroup 𝕜 E, (∀ t, ‖T t‖ ≤ D.M) ∧ T.generator = A := by
  let _ : NormedAlgebra ℚ (E →L[𝕜] E) := NormedAlgebra.restrictScalars ℚ 𝕜 _
  exact ⟨D.semigroup, D.norm_limOp_le, D.generator_semigroup⟩

end StronglyContSemigroup

namespace StronglyContSemigroup

/-- The rescaled semigroup `e^{ω t} S t`. -/
noncomputable def expShift (S : StronglyContSemigroup 𝕜 E) (ω : ℝ) :
    StronglyContSemigroup 𝕜 E where
  toFun t := ((Real.exp (ω * t) : ℝ) : 𝕜) • S t
  map_zero' := by simp [S.map_zero']
  map_add' s t := by
    rw [S.map_add', smul_mul_smul_comm, NNReal.coe_add, mul_add, Real.exp_add,
      RCLike.ofReal_mul]
  tendsto_zero' x := by
    have hc : Continuous fun t : ℝ≥0 => ((Real.exp (ω * t) : ℝ) : 𝕜) :=
      RCLike.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
    have := (hc.tendsto 0).smul (S.tendsto_zero' x)
    simpa using this

theorem expShift_apply (S : StronglyContSemigroup 𝕜 E) (ω : ℝ) (t : ℝ≥0) :
    S.expShift ω t = ((Real.exp (ω * t) : ℝ) : 𝕜) • S t := rfl

/-- `(e^{ω h} - 1) / h → ω` as `h → 0⁺`. -/
theorem tendsto_exp_quot (ω : ℝ) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ * (Real.exp (ω * h) - 1)) (𝓝[>] 0) (𝓝 ω) := by
  have hd : HasDerivAt (fun x => Real.exp (ω * x)) ω 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).exp
  have := hd.tendsto_slope_zero_right.comp tendsto_nnrealCoe_nhdsGT
  refine this.congr fun h => ?_
  simp [smul_eq_mul]

/-- Difference quotients of the rescaled semigroup. -/
theorem quot_expShift (S : StronglyContSemigroup 𝕜 E) (ω : ℝ) (h : ℝ≥0) (x : E) :
    (S.expShift ω).quot h x = ((Real.exp (ω * h) : ℝ) : 𝕜) • S.quot h x +
      (((h : ℝ)⁻¹ * (Real.exp (ω * h) - 1) : ℝ) : 𝕜) • x := by
  simp only [quot, expShift_apply, smul_apply]
  push_cast
  module

/-- The generator of `e^{ω t} S t` is `B + ω`, on the same domain as the generator `B` of `S`. -/
theorem generator_expShift (S : StronglyContSemigroup 𝕜 E) (ω : ℝ) :
    (S.expShift ω).generator.domain = S.generator.domain ∧
      ∀ x (hx : x ∈ (S.expShift ω).generator.domain) (hx' : x ∈ S.generator.domain),
        (S.expShift ω).generator ⟨x, hx⟩ = S.generator ⟨x, hx'⟩ + (ω : 𝕜) • x := by
  have he : Tendsto (fun h : ℝ≥0 => ((Real.exp (ω * h) : ℝ) : 𝕜)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun t : ℝ≥0 => ((Real.exp (ω * t) : ℝ) : 𝕜) :=
      RCLike.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun h : ℝ≥0 => (((h : ℝ)⁻¹ * (Real.exp (ω * h) - 1) : ℝ) : 𝕜))
      (𝓝[>] 0) (𝓝 (ω : 𝕜)) :=
    (RCLike.continuous_ofReal.tendsto _).comp (tendsto_exp_quot ω)
  have fwd : ∀ x : S.generator.domain, Tendsto (fun h => (S.expShift ω).quot h x) (𝓝[>] 0)
      (𝓝 (S.generator x + (ω : 𝕜) • (x : E))) := fun x => by
    have := (he.smul (S.tendsto_generator x)).add (hq.smul_const (x : E))
    simp only [one_smul] at this
    exact this.congr fun h => (quot_expShift S ω h x).symm
  have hle : S.generator.domain ≤ (S.expShift ω).generator.domain := fun x hx =>
    ((S.expShift ω).mem_domain_of_tendsto (fwd ⟨x, hx⟩)).1
  have hge : (S.expShift ω).generator.domain ≤ S.generator.domain := by
    intro x hx
    have hinv : Tendsto (fun h : ℝ≥0 => ((Real.exp (ω * h) : ℝ) : 𝕜)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using he.inv₀ one_ne_zero
    have := (hinv.smul (((S.expShift ω).tendsto_generator ⟨x, hx⟩).sub
      (hq.smul_const x)))
    simp only [one_smul] at this
    refine (S.mem_domain_of_tendsto (this.congr fun h => ?_)).1
    rw [quot_expShift, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne'), one_smul]
  refine ⟨le_antisymm hge hle, fun x hx hx' => ?_⟩
  exact tendsto_nhds_unique ((S.expShift ω).tendsto_generator ⟨x, hx⟩) (fwd ⟨x, hx'⟩)

/-- **Hille–Yosida, general growth bound.** If `B` satisfies the Hille–Yosida resolvent
conditions with constant `M`, then `B + ω` generates a C₀ semigroup with
`‖T t‖ ≤ M e^{ω t}`. Every C₀ semigroup has such a bound, so this covers the general case;
quasi-contractions are `M = 1`. -/
theorem exists_generator_eq_add [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {B : E →ₗ.[𝕜] E} (D : HilleYosidaData B) (ω : ℝ) :
    ∃ T : StronglyContSemigroup 𝕜 E, (∀ t : ℝ≥0, ‖T t‖ ≤ D.M * Real.exp (ω * t)) ∧
      T.generator.domain = B.domain ∧
      ∀ x (hx : x ∈ T.generator.domain) (hx' : x ∈ B.domain),
        T.generator ⟨x, hx⟩ = B ⟨x, hx'⟩ + (ω : 𝕜) • x := by
  obtain ⟨S, hS, hgen⟩ := exists_generator_eq D
  subst hgen
  refine ⟨S.expShift ω, fun t => ?_, (generator_expShift S ω).1, (generator_expShift S ω).2⟩
  rw [expShift_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  rw [mul_comm D.M]
  exact mul_le_mul_of_nonneg_left (hS t) (Real.exp_pos (ω * t)).le

end StronglyContSemigroup
