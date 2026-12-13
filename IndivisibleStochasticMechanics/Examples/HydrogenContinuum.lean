/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenSpectrum

/-!
# The continuous spectrum of hydrogen

Every `E ≥ 0` is an approximate eigenvalue of the hydrogen Hamiltonian `H = -½ Δ - κ/r` on
`L²(ℝ³)`: for every `ε > 0` there is a unit vector `ψ` in the domain with `‖Hψ - Eψ‖ < ε`
(`ISM.Hydrogen.exists_hydrogen_continuum`). So `[0, ∞)` lies in the spectrum of `H`: if
`H - E` had a bounded inverse `R`, then `1 = ‖ψ‖ ≤ ‖R‖ ‖(H - E)ψ‖ < ‖R‖ ε` for every `ε`.

This is Weyl's criterion (H. Weyl, 1910; Reed–Simon I, Thm. VII.12), and the states are the
usual ones: a plane wave `e^{i k x₀}` with `k = √(2E)` under an envelope spread over a region of
size `L`. Here the envelope is a fixed bump `β` supported in the unit ball around `(2, 0, 0)`,
dilated to `β(x / L)`. Two estimates make the error `O(1/L)`:

* **the free part**: `-½ Δ(e^{ikx₀} u) - k²/2 · e^{ikx₀} u = e^{ikx₀}(-½ Δu - ik ∂₀u)`
  (`ISM.Hydrogen.laplacian_pmul`), and dilating by `L` divides `‖Δu‖` by `L²` and `‖∂₀u‖` by `L`
  relative to `‖u‖` (`ISM.Hydrogen.laplacian_dil`, `ISM.Hydrogen.lineDeriv_dil`,
  `ISM.Hydrogen.norm_sq_dil_toLp`);
* **the Coulomb part**: the dilated bump vanishes on the ball of radius `L`, where `κ/r` is
  large, so `‖(κ/r) ψ‖ ≤ |κ|/L ‖ψ‖` (`ISM.Hydrogen.norm_hydrogen_sub_le`).

Pushing the bump away from the nucleus as it spreads avoids estimating `∫ |ψ|²/r²` near the
origin. The construction is standard; the formalization is ours.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace SchwartzMap LineDeriv Laplacian

/-- Three-dimensional Euclidean space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis of `ℝ³`. -/
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace ISM.Hydrogen

/-- The plane wave `e^{i k x₀}`. -/
noncomputable def pw (k : ℝ) (x : ℝ³) : ℂ := Complex.exp ((k * x 0 : ℝ) * Complex.I)

theorem norm_pw (k : ℝ) (x : ℝ³) : ‖pw k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem hasTemperateGrowth_pw (k : ℝ) : (pw k).HasTemperateGrowth := by
  have h : (fun x : ℝ³ => k * x 0).HasTemperateGrowth :=
    (k • (EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ)).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- The linear phase `i k x₀`. -/
noncomputable def phL (k : ℝ) : ℝ³ →L[ℝ] ℂ :=
  ((k : ℂ) * Complex.I) • Complex.ofRealCLM.comp (EuclideanSpace.proj 0)

theorem hasFDerivAt_pw (k : ℝ) (x : ℝ³) : HasFDerivAt (pw k) (pw k x • phL k) x := by
  have e : pw k = fun y => Complex.exp (phL k y) := by
    funext y; simp [pw, phL]; ring_nf
  rw [e]
  exact (phL k).hasFDerivAt.cexp

/-- `e^{i k x₀} u` as a Schwartz function. -/
noncomputable def pmul (k : ℝ) (u : 𝓢(ℝ³, ℂ)) : 𝓢(ℝ³, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (pw k) u

theorem pmul_apply (k : ℝ) (u : 𝓢(ℝ³, ℂ)) (x : ℝ³) : pmul k u x = pw k x * u x := by
  rw [pmul, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pw k), smul_eq_mul]

theorem lineDeriv_pmul (k : ℝ) (u : 𝓢(ℝ³, ℂ)) (v : ℝ³) :
    ∂_{v} (pmul k u) = (phL k v) • pmul k u + pmul k (∂_{v} u) := by
  ext x
  have h1 : HasFDerivAt (fun y => pw k y * u y) (pw k x • fderiv ℝ u x + u x • pw k x • phL k) x :=
    (hasFDerivAt_pw k x).mul u.differentiableAt.hasFDerivAt
  have e : (fun y => pw k y * u y) = pmul k u := funext fun y => (pmul_apply k u y).symm
  rw [e] at h1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h1.fderiv]
  simp only [add_apply, smul_apply, pmul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    smul_eq_mul]
  ring

theorem phL_basis (k : ℝ) : phL k (eb 0) = k * Complex.I ∧ phL k (eb 1) = 0 ∧ phL k (eb 2) = 0 := by
  simp [phL]

/-- `-½ Δ (e^{ikx₀} u) - k²/2 · e^{ikx₀} u = e^{ikx₀} (-½ Δu - i k ∂₀ u)`. -/
theorem laplacian_pmul (k : ℝ) (u : 𝓢(ℝ³, ℂ)) :
    -(1 / 2 : ℂ) • Δ (pmul k u) - ((k ^ 2 / 2 : ℝ) : ℂ) • pmul k u =
      pmul k (-(1 / 2 : ℂ) • Δ u - (k * Complex.I) • ∂_{eb 0} u) := by
  obtain ⟨h0, h1, h2⟩ := phL_basis k
  ext x
  simp only [SchwartzMap.laplacian_eq_sum eb, lineDeriv_pmul, LineDeriv.lineDerivOp_add,
    LineDeriv.lineDerivOp_smul, add_apply, smul_apply, sub_apply, pmul_apply, smul_eq_mul,
    Fin.sum_univ_three, h0, h1, h2]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `‖f‖² = ∫ |f|²` in `L²(ℝ³)`. -/
theorem norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ³)) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def]
  have e : ∀ x, (inner ℂ (f x) (f x) : ℂ) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [RCLike.inner_apply', Complex.conj_mul']; push_cast; rfl
  simp_rw [e]
  rw [integral_complex_ofReal]
  rfl

theorem norm_sq_toLp (u : 𝓢(ℝ³, ℂ)) :
    ‖u.toLp 2 (volume : Measure ℝ³)‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [u.coeFn_toLp 2 (volume : Measure ℝ³)] with x hx
  rw [hx]

theorem norm_pmul_toLp (k : ℝ) (u : 𝓢(ℝ³, ℂ)) :
    ‖(pmul k u).toLp 2 (volume : Measure ℝ³)‖ = ‖u.toLp 2 (volume : Measure ℝ³)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toLp, norm_sq_toLp]
  simp only [pmul_apply, norm_mul, norm_pw, one_mul]

/-- The dilation `x ↦ x / L` of `ℝ³`. -/
noncomputable def sc {L : ℝ} (hL : 0 < L) : ℝ³ ≃L[ℝ] ℝ³ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ³ L⁻¹ (inv_ne_zero hL.ne')).toContinuousLinearEquiv

theorem sc_apply {L : ℝ} (hL : 0 < L) (x : ℝ³) : sc hL x = L⁻¹ • x := rfl

/-- `u(x / L)` as a Schwartz function. -/
noncomputable def dil {L : ℝ} (hL : 0 < L) (u : 𝓢(ℝ³, ℂ)) : 𝓢(ℝ³, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (sc hL) u

theorem dil_apply {L : ℝ} (hL : 0 < L) (u : 𝓢(ℝ³, ℂ)) (x : ℝ³) : dil hL u x = u (L⁻¹ • x) :=
  rfl

theorem lineDeriv_dil {L : ℝ} (hL : 0 < L) (u : 𝓢(ℝ³, ℂ)) (v : ℝ³) :
    ∂_{v} (dil hL u) = L⁻¹ • dil hL (∂_{v} u) := by
  rw [dil, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, sc_apply,
    LineDeriv.lineDerivOp_left_smul]
  ext x
  rfl

theorem laplacian_dil {L : ℝ} (hL : 0 < L) (u : 𝓢(ℝ³, ℂ)) :
    Δ (dil hL u) = (L⁻¹ ^ 2) • dil hL (Δ u) := by
  ext x
  simp only [SchwartzMap.laplacian_eq_sum eb, lineDeriv_dil, LineDeriv.lineDerivOp_smul,
    smul_smul, _root_.sum_apply, smul_apply, dil_apply, Finset.smul_sum, sq]

theorem norm_sq_dil_toLp {L : ℝ} (hL : 0 < L) (u : 𝓢(ℝ³, ℂ)) :
    ‖(dil hL u).toLp 2 (volume : Measure ℝ³)‖ ^ 2 =
      L ^ 3 * ‖u.toLp 2 (volume : Measure ℝ³)‖ ^ 2 := by
  rw [norm_sq_toLp, norm_sq_toLp]
  simp only [dil_apply]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖u y‖ ^ 2) hL.le]
  simp [finrank_euclideanSpace]

/-- The bump centred at `(2, 0, 0)`, equal to `1` near its centre and supported in the unit
ball around it. -/
noncomputable def bumpC : ContDiffBump (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The bump as a Schwartz function. -/
noncomputable def bump : 𝓢(ℝ³, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((bumpC x : ℝ) : ℂ))
    (bumpC.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp bumpC.contDiff)

theorem bump_apply (x : ℝ³) : bump x = ((bumpC x : ℝ) : ℂ) := rfl

/-- The bump vanishes on the unit ball. -/
theorem one_le_norm_of_bump_ne_zero {x : ℝ³} (hx : bump x ≠ 0) : 1 ≤ ‖x‖ := by
  have h : x ∈ Function.support bumpC := by
    rw [bump_apply] at hx; exact fun h0 => hx (by simp [h0])
  rw [bumpC.support_eq, Metric.mem_ball, dist_eq_norm] at h
  have hc : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp
  have h1 : (bumpC.rOut : ℝ) = 1 := rfl
  have := norm_sub_norm_le (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) x
  rw [norm_sub_rev] at h
  linarith

theorem bump_toLp_ne_zero : bump.toLp 2 (volume : Measure ℝ³) ≠ 0 := by
  intro h0
  have h := bump.coeFn_toLp 2 (volume : Measure ℝ³)
  rw [h0] at h
  have hae : (bump : ℝ³ → ℂ) =ᵐ[volume] fun _ => (0 : ℂ) :=
    h.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³))
  have heq := (Continuous.ae_eq_iff_eq volume bump.continuous continuous_const).mp hae
  have := congrFun heq (EuclideanSpace.single 0 2)
  rw [bump_apply, bumpC.one_of_mem_closedBall (by simp [bumpC])] at this
  simp at this

open scoped InnerProductSpace in
/-- **The Coulomb tail.** If a Schwartz `φ` vanishes on the ball of radius `L`, then
`‖Hφ - Eφ‖ ≤ ‖(-½Δφ - Eφ)‖ + |κ|/L ‖φ‖`. -/
theorem norm_hydrogen_sub_le (κ : ℝ)
    (H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³))
    (hs0 : ∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³))
    (hact : ∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x)
    (E : ℂ) {L : ℝ} (hL : 0 < L) (φ : 𝓢(ℝ³, ℂ)) (hφ : ∀ x, φ x ≠ 0 → L ≤ ‖x‖)
    (h : φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain) :
    ‖H ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ - E • φ.toLp 2 (volume : Measure ℝ³)‖ ≤
      ‖(-(1 / 2 : ℂ) • Δ φ - E • φ).toLp 2 (volume : Measure ℝ³)‖ +
        |κ| / L * ‖φ.toLp 2 (volume : Measure ℝ³)‖ := by
  obtain ⟨h0, hH0⟩ := hs0 φ
  set W := H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h0⟩ - H ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩
  have hW : (W : ℝ³ → ℂ) =ᵐ[volume] fun x => ((κ / ‖x‖ : ℝ) : ℂ) * φ x := by
    filter_upwards [Lp.coeFn_sub (H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h0⟩)
      (H ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩), hact _ h h0,
      φ.coeFn_toLp 2 (volume : Measure ℝ³)] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]; ring
  have hWn : ‖W‖ ≤ |κ| / L * ‖φ.toLp 2 (volume : Measure ℝ³)‖ := by
    have hpos : 0 ≤ |κ| / L * ‖φ.toLp 2 (volume : Measure ℝ³)‖ := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hpos, mul_pow, norm_sq_eq_integral, norm_sq_toLp,
      ← integral_const_mul]
    refine integral_mono_ae ?_ ?_ ?_
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable W)).mp (Lp.memLp W)
    · exact ((memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp
        (φ.memLp 2 volume)).const_mul _
    filter_upwards [hW] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hz : φ x = 0
    · simp [hz]
    have hLx := hφ x hz
    have hr : 0 < ‖x‖ := hL.trans_le hLx
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_norm, div_pow, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hL.le hLx 2)
  have e : H ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ - E • φ.toLp 2 (volume : Measure ℝ³) =
      (-(1 / 2 : ℂ) • Δ φ - E • φ).toLp 2 (volume : Measure ℝ³) - W := by
    simp only [W]
    have : (-(1 / 2 : ℂ) • Δ φ - E • φ).toLp 2 (volume : Measure ℝ³) =
        (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³) -
          E • φ.toLp 2 (volume : Measure ℝ³) := rfl
    rw [this, hH0]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add_right hWn _)

/-- `‖(dil u)‖ · ‖v‖ = ‖(dil v)‖ · ‖u‖`: dilation scales all `L²` norms alike. -/
theorem norm_dil_mul {L : ℝ} (hL : 0 < L) (u v : 𝓢(ℝ³, ℂ)) :
    ‖(dil hL u).toLp 2 (volume : Measure ℝ³)‖ * ‖v.toLp 2 (volume : Measure ℝ³)‖ =
      ‖(dil hL v).toLp 2 (volume : Measure ℝ³)‖ * ‖u.toLp 2 (volume : Measure ℝ³)‖ := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, norm_sq_dil_toLp,
    norm_sq_dil_toLp]
  ring

theorem pmul_dil_ne_zero {L : ℝ} (hL : 0 < L) (k : ℝ) {x : ℝ³}
    (hx : pmul k (dil hL bump) x ≠ 0) : L ≤ ‖x‖ := by
  rw [pmul_apply, dil_apply] at hx
  have h := one_le_norm_of_bump_ne_zero (right_ne_zero_of_mul hx)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_eq_div,
    one_le_div hL] at h
  exact h

/-- Weyl vectors for any realization with the stated action on Schwartz tests. -/
theorem approximate_energy (κ : ℝ)
    (H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³))
    (hs0 : ∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
      H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
        (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³))
    (hdH : ∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain)
    (hact : ∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
      H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x)
    (E : ℝ) (hE : 0 ≤ E) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ, ∃ h : ψ ∈ H.domain, ‖ψ‖ = 1 ∧ ‖H ⟨ψ, h⟩ - (E : ℂ) • ψ‖ < ε := by
  set k := Real.sqrt (2 * E)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hEk : E = k ^ 2 / 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  set N := ‖bump.toLp 2 (volume : Measure ℝ³)‖
  have hN : 0 < N := norm_pos_iff.mpr bump_toLp_ne_zero
  set A := ‖(Δ bump).toLp 2 (volume : Measure ℝ³)‖
  set B := ‖(∂_{eb 0} bump).toLp 2 (volume : Measure ℝ³)‖
  set C := (A / 2 + k * B) / N + |κ|
  have hC : 0 ≤ C := by positivity
  set L := max 1 (C / ε + 1)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := by linarith
  have hCL : C / L < ε := by
    rw [div_lt_iff₀ hL]
    have : C / ε + 1 ≤ L := le_max_right _ _
    have h2 : C < ε * (C / ε + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]; linarith
    nlinarith
  set u := dil hL bump
  set φ := pmul k u
  set D := ‖u.toLp 2 (volume : Measure ℝ³)‖
  have hD2 : D ^ 2 = L ^ 3 * N ^ 2 := norm_sq_dil_toLp hL bump
  have hD : 0 < D := by
    have hne : D ≠ 0 := by
      intro h
      rw [h] at hD2
      have : 0 < L ^ 3 * N ^ 2 := by positivity
      nlinarith
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have hφn : ‖φ.toLp 2 (volume : Measure ℝ³)‖ = D := norm_pmul_toLp k u
  obtain ⟨hφ0, -⟩ := hs0 φ
  have hφ : φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain := (hdH _).mpr hφ0
  -- the free part
  have hfree : ‖(-(1 / 2 : ℂ) • Δ φ - (E : ℂ) • φ).toLp 2 (volume : Measure ℝ³)‖ ≤
      D * ((A / 2 + k * B) / N) / L := by
    have e1 : -(1 / 2 : ℂ) • Δ φ - (E : ℂ) • φ =
        pmul k (-(1 / 2 : ℂ) • Δ u - (k * Complex.I) • ∂_{eb 0} u) := by
      rw [← laplacian_pmul, hEk]
    rw [e1, norm_pmul_toLp]
    have e2 : (-(1 / 2 : ℂ) • Δ u - (k * Complex.I) • ∂_{eb 0} u).toLp 2 (volume : Measure ℝ³) =
        -(1 / 2 : ℂ) • (Δ u).toLp 2 (volume : Measure ℝ³) -
          (k * Complex.I) • (∂_{eb 0} u).toLp 2 (volume : Measure ℝ³) := by
      have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ³)).map_sub
        (-(1 / 2 : ℂ) • Δ u) ((k * Complex.I) • ∂_{eb 0} u)
      simp only [map_smul, SchwartzMap.toLpCLM_apply] at this
      exact this
    rw [e2]
    have hΔ : (Δ u).toLp 2 (volume : Measure ℝ³) =
        (L⁻¹ ^ 2 : ℝ) • (dil hL (Δ bump)).toLp 2 (volume : Measure ℝ³) := by
      rw [laplacian_dil, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_smul,
        SchwartzMap.toLpCLM_apply]
    have h0 : (∂_{eb 0} u).toLp 2 (volume : Measure ℝ³) =
        L⁻¹ • (dil hL (∂_{eb 0} bump)).toLp 2 (volume : Measure ℝ³) := by
      rw [lineDeriv_dil, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_smul,
        SchwartzMap.toLpCLM_apply]
    have nA : ‖(dil hL (Δ bump)).toLp 2 (volume : Measure ℝ³)‖ = D * A / N := by
      rw [eq_div_iff hN.ne']
      exact norm_dil_mul hL (Δ bump) bump
    have nB : ‖(dil hL (∂_{eb 0} bump)).toLp 2 (volume : Measure ℝ³)‖ = D * B / N := by
      rw [eq_div_iff hN.ne']
      exact norm_dil_mul hL (∂_{eb 0} bump) bump
    calc _ ≤ ‖-(1 / 2 : ℂ) • (Δ u).toLp 2 (volume : Measure ℝ³)‖ +
          ‖(k * Complex.I) • (∂_{eb 0} u).toLp 2 (volume : Measure ℝ³)‖ := norm_sub_le _ _
      _ = 1 / 2 * (L⁻¹ ^ 2 * (D * A / N)) + k * (L⁻¹ * (D * B / N)) := by
        rw [norm_smul, norm_smul, hΔ, h0, norm_smul, norm_smul, nA, nB]
        simp only [norm_neg, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hk, abs_of_nonneg (inv_nonneg.mpr hL.le),
          abs_pow, norm_div, norm_one]
        norm_num
      _ ≤ 1 / 2 * (L⁻¹ * (D * A / N)) + k * (L⁻¹ * (D * B / N)) := by
        gcongr
        rw [sq]
        exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hL1)
      _ = D * ((A / 2 + k * B) / N) / L := by field_simp
  have hest := norm_hydrogen_sub_le κ H₀ H hs0 hact (E : ℂ) hL φ
    (fun x hx => pmul_dil_ne_zero hL k hx) hφ
  rw [hφn] at hest
  -- normalize
  set c : ℂ := ((D⁻¹ : ℝ) : ℂ)
  have hmem : c • φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain := H.domain.smul_mem c hφ
  refine ⟨c • φ.toLp 2 (volume : Measure ℝ³), hmem, ?_, ?_⟩
  · rw [norm_smul, hφn, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hD.le),
      inv_mul_cancel₀ hD.ne']
  have hlin : H ⟨c • φ.toLp 2 (volume : Measure ℝ³), hmem⟩ =
      c • H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩ :=
    LinearPMap.map_smul H c ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩
  rw [hlin, smul_comm, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
  calc D⁻¹ * ‖H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩ - (E : ℂ) • φ.toLp 2 volume‖
      ≤ D⁻¹ * (D * ((A / 2 + k * B) / N) / L + |κ| / L * D) := by
        gcongr; exact hest.trans (add_le_add_left hfree _)
    _ = C / L := by simp only [C]; field_simp
    _ < ε := hCL

open scoped InnerProductSpace LinearPMap in
/-- **The continuous spectrum of hydrogen.** Every `E ≥ 0` is an approximate eigenvalue of
`H = -½ Δ - κ/r`: there are unit vectors `ψ` in the domain with `‖Hψ - Eψ‖` as small as we
like. So `[0, ∞)` lies in the spectrum. The states are plane waves `e^{i k x₀}`, `k = √(2E)`,
under a bump spread to radius `L` and pushed out to distance `L` from the nucleus:
`‖Hψ - Eψ‖ = O(1/L)`. -/
theorem exists_hydrogen_continuum (κ : ℝ) :
    ∃ H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³),
      IsSelfAdjoint H₀ ∧
      (∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³)) ∧
      IsSelfAdjoint H ∧ (∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain) ∧
      (∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x) ∧
      ∀ E : ℝ, 0 ≤ E → ∀ ε > 0, ∃ ψ, ∃ h : ψ ∈ H.domain,
        ‖ψ‖ = 1 ∧ ‖H ⟨ψ, h⟩ - (E : ℂ) • ψ‖ < ε := by
  obtain ⟨H₀, H, h0, -, hs0, hH, hdH, hact, -⟩ := exists_hydrogen κ
  exact ⟨H₀, H, h0, hs0, hH, hdH, hact, approximate_energy κ H₀ H hs0 hdH hact⟩

end ISM.Hydrogen
