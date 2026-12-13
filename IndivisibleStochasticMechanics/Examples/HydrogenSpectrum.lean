/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenGroundState

/-!
# The Bohr levels of hydrogen, and the bottom of the spectrum

For `κ > 0` (`κ = Z` in atomic units) and the hydrogen Hamiltonian `H = -½ Δ - κ/r` on
`L²(ℝ³)`:

* every Bohr energy `-κ²/2n²`, `n ≥ 1`, is an eigenvalue, with eigenfunction
  `e^{-κr/n} (x₀ + i x₁)ⁿ⁻¹` (`ISM.Hydrogen.exists_hydrogen_excited_states`). This is the state
  with `l = m = n - 1`: the textbook solution (Griffiths–Schroeter, *Introduction to Quantum
  Mechanics*, 3rd ed., §4.2);
* `H ≥ -κ²/2`: `Re ⟪ψ, Hψ⟫ ≥ -κ²/2 ‖ψ‖²` on the domain
  (`ISM.Hydrogen.exists_hydrogen_lower_bound`). With the ground state, `-κ²/2` is the bottom of
  the spectrum.

## The excited states

`z = x₀ + c x₁` with `c² = -1` is harmonic, and so are its powers, so for a Schwartz `χ`
`Δ(zˡ χ) = zˡ Δχ + 2l zˡ⁻¹ (∂₀ + c ∂₁) χ` (`ISM.Hydrogen.laplacian_zmul`). Applying the
ground-state Green identity `∫ e^{-κr} Δχ = ∫ e^{-κr} (κ² - 2κ/r) χ` to `zˡ χ`, and a first-order
integration by parts against `e^{-κr}` (`ISM.Hydrogen.integral_gs_mul_lineDeriv`, by the same
smoothing as the ground state) to the cross term, gives
`∫ e^{-κr} zˡ Δχ = ∫ e^{-κr} (κ² - 2κ(l + 1)/r) zˡ χ`
(`ISM.Hydrogen.integral_gs_zmul_laplacian`). With `κ/n` for `κ` and `l = n - 1`, the
`2κ/r` cancels the Coulomb term and leaves `-κ²/2n²`. The weak equation extends to the domain
because Schwartz functions are a core and `H` is self-adjoint
(`ISM.Hydrogen.eigen_of_inner_schwartz`).

## The lower bound

Completing the square: for Schwartz `φ`,
`⟪φ, Hφ⟫ + κ²/2 ‖φ‖² = ½ ∫ Σᵢ |∂ᵢφ + κ (xᵢ/r) φ|² ≥ 0`
(`ISM.Hydrogen.energy_completed_square`). The cross term needs `Δr = 2/r` weakly,
`Σᵢ ∫ (xᵢ/r) ∂ᵢχ = -2 ∫ χ/r` (`ISM.Hydrogen.sum_integral_rad_mul_lineDeriv`), which we get from
the ground-state identities for `e^{-κr}` by dividing by `κ` and letting `κ → 0`. The vector
field `-κ x/r` is `∇ log e^{-κr}`: this is the ground-state substitution, standard in the
physics literature; the formalization is ours.

## Not here

That these are *all* the eigenvalues (completeness, and the `n²` degeneracy). The continuous
spectrum `[0, ∞)` is in `Examples/HydrogenContinuum.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace SchwartzMap LineDeriv Laplacian

/-- Three-dimensional Euclidean space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis of `ℝ³`. -/
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace ISM.Hydrogen

/-- `x₀ + c x₁`, as a real-linear map `ℝ³ → ℂ` (for `c = ±i`, `x ± i y`). -/
noncomputable def zL (c : ℂ) : ℝ³ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    c • Complex.ofRealCLM.comp (EuclideanSpace.proj 1)

theorem zL_apply (c : ℂ) (x : ℝ³) : zL c x = (x 0 : ℂ) + c * x 1 := by
  simp [zL]

theorem hasFDerivAt_zL_pow (c : ℂ) (k : ℕ) (x : ℝ³) :
    HasFDerivAt (fun y => zL c y ^ k) ((k * zL c x ^ (k - 1)) • zL c) x := by
  have := (zL c).hasFDerivAt (x := x) |>.pow k
  convert this using 1
  ext v; simp [mul_comm]

theorem hasTemperateGrowth_zL_pow (c : ℂ) (k : ℕ) :
    (fun y => zL c y ^ k).HasTemperateGrowth :=
  (zL c).hasTemperateGrowth.pow k

/-- `(x₀ + c x₁)ᵏ χ` as a Schwartz function. -/
noncomputable def zmul (c : ℂ) (k : ℕ) (χ : 𝓢(ℝ³, ℂ)) : 𝓢(ℝ³, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y => zL c y ^ k) χ

theorem zmul_apply (c : ℂ) (k : ℕ) (χ : 𝓢(ℝ³, ℂ)) (x : ℝ³) :
    zmul c k χ x = zL c x ^ k * χ x := by
  rw [zmul, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_zL_pow c k), smul_eq_mul]

theorem lineDeriv_zmul (c : ℂ) (k : ℕ) (χ : 𝓢(ℝ³, ℂ)) (v : ℝ³) :
    ∂_{v} (zmul c k χ) = (k * zL c v) • zmul c (k - 1) χ + zmul c k (∂_{v} χ) := by
  ext x
  have h1 : HasFDerivAt (fun y => zL c y ^ k * χ y)
      (zL c x ^ k • fderiv ℝ χ x + χ x • (k * zL c x ^ (k - 1)) • zL c) x :=
    (hasFDerivAt_zL_pow c k x).mul χ.differentiableAt.hasFDerivAt
  have e : (fun y => zL c y ^ k * χ y) = zmul c k χ := funext fun y => (zmul_apply c k χ y).symm
  rw [e] at h1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h1.fderiv]
  simp only [add_apply, smul_apply, zmul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    smul_eq_mul]
  ring

/-- `∂₀ + c ∂₁`, the Cauchy–Riemann operator in the `(x₀, x₁)` plane. -/
noncomputable def dbar (c : ℂ) (χ : 𝓢(ℝ³, ℂ)) : 𝓢(ℝ³, ℂ) :=
  ∑ i, zL c (eb i) • ∂_{eb i} χ

theorem zL_basis (c : ℂ) : zL c (eb 0) = 1 ∧ zL c (eb 1) = c ∧ zL c (eb 2) = 0 := by
  simp [zL_apply]

/-- `Δ((x₀ + c x₁)ˡ χ) = (x₀ + c x₁)ˡ Δχ + 2l (x₀ + c x₁)ˡ⁻¹ (∂₀ + c ∂₁) χ` when `c² = -1`:
`x₀ + c x₁` is harmonic, and so are its powers. -/
theorem laplacian_zmul {c : ℂ} (hc : c ^ 2 = -1) (l : ℕ) (χ : 𝓢(ℝ³, ℂ)) :
    Δ (zmul c l χ) = zmul c l (Δ χ) + ((2 * l : ℕ) : ℂ) • zmul c (l - 1) (dbar c χ) := by
  obtain ⟨h0, h1, h2⟩ := zL_basis c
  ext x
  simp only [SchwartzMap.laplacian_eq_sum eb, dbar, lineDeriv_zmul, LineDeriv.lineDerivOp_add,
    LineDeriv.lineDerivOp_smul, add_apply, smul_apply, zmul_apply, smul_eq_mul,
    Fin.sum_univ_three, h0, h1, h2]
  push_cast
  linear_combination (l * (l - 1 : ℕ) * zL c x ^ (l - 1 - 1) * χ x) * hc

/-- `(∂₀ + c ∂₁)` commutes with multiplication by `(x₀ + c x₁)ᵏ` when `c² = -1`. -/
theorem dbar_zmul {c : ℂ} (hc : c ^ 2 = -1) (k : ℕ) (χ : 𝓢(ℝ³, ℂ)) :
    dbar c (zmul c k χ) = zmul c k (dbar c χ) := by
  obtain ⟨h0, h1, h2⟩ := zL_basis c
  ext x
  simp only [dbar, lineDeriv_zmul, add_apply, smul_apply, zmul_apply, smul_eq_mul,
    Fin.sum_univ_three, h0, h1, h2]
  linear_combination (k * zL c x ^ (k - 1) * χ x) * hc

section IBP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integrable_real_mul_schwartz' {c : V → ℝ} (hc : Measurable c) {C : ℝ}
    (hC : ∀ x, |c x| ≤ C) (u : 𝓢(V, ℂ)) :
    Integrable (fun x => (c x : ℂ) * u x) volume :=
  (u.integrable.norm.const_mul C).mono'
    ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul u.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

/-- The radial field `κ e^{-κr} ⟪x, v⟫ / r`, minus the line derivative of `e^{-κr}`. -/
noncomputable def gsD (κ : ℝ) (v x : V) : ℝ := κ * gs κ x * ⟪x, v⟫ / ‖x‖

theorem measurable_gsD (κ : ℝ) (v : V) : Measurable (gsD κ v) := by
  unfold gsD gs; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem abs_gsD_le {κ : ℝ} (hκ : 0 ≤ κ) (v x : V) : |gsD κ v x| ≤ κ * ‖v‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gsD]; positivity
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg := abs_gs_le hκ x
  have hg0 : 0 ≤ gs κ x := (Real.exp_pos _).le
  rw [gsD, abs_div, abs_mul, abs_mul, abs_of_nonneg hκ, abs_norm, div_le_iff₀ hr]
  calc κ * |gs κ x| * |⟪x, v⟫| ≤ κ * 1 * (‖x‖ * ‖v‖) := by
        gcongr
        exact abs_real_inner_le_norm x v
    _ = κ * ‖v‖ * ‖x‖ := by ring

/-- **First-order integration by parts against `e^{-κr}`**:
`∫ e^{-κr} ∂ᵥχ = ∫ κ e^{-κr} ⟪x, v⟫ / r · χ`. -/
theorem integral_gs_mul_lineDeriv {κ : ℝ} (hκ : 0 ≤ κ) (χ : 𝓢(V, ℂ)) (v : V) :
    ∫ x, (gs κ x : ℂ) * ∂_{v} χ x = ∫ x, (gsD κ v x : ℂ) * χ x := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hg1 : ∀ n, ∀ x : V, |gsε κ (ε n) x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (gsε_nonneg κ _ x)]; exact gsε_le_one hκ (hε n) x
  have hs : ∀ n, ∫ x, (gsε κ (ε n) x : ℂ) * ∂_{v} χ x =
      ∫ x, ((-dgs κ (ε n) v x : ℝ) : ℂ) * χ x := by
    intro n
    have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure V)) (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
      (f := fun x => (gsε κ (ε n) x : ℂ)) (f' := fun x => (dgs κ (ε n) v x : ℂ))
      (g := fun x => χ x) (g' := fun x => ∂_{v} χ x)
      (integrable_real_mul_schwartz (continuous_dgs κ (hε n) v) (abs_dgs_le hκ (hε n) v) χ)
      (integrable_real_mul_schwartz (continuous_gsε κ (hε n)) (hg1 n) _)
      (integrable_real_mul_schwartz (continuous_gsε κ (hε n)) (hg1 n) χ)
      (fun x _ => hasLineDerivAt_ofReal (hasLineDerivAt_gsε κ (hε n) v x))
      (fun x _ => hasLineDerivAt_schwartz χ v x)
    simp only [ContinuousLinearMap.mul_apply'] at this
    rw [this, ← integral_neg]
    congr 1; ext x; push_cast; ring
  have hL : Tendsto (fun n => ∫ x, (gsε κ (ε n) x : ℂ) * ∂_{v} χ x) atTop
      (𝓝 (∫ x, (gs κ x : ℂ) * ∂_{v} χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖∂_{v} χ x‖)
      (fun n => ((Complex.continuous_ofReal.comp (continuous_gsε κ (hε n))).mul
        (∂_{v} χ).continuous).aestronglyMeasurable) (∂_{v} χ).integrable.norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gsε_nonneg κ _ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (gsε_le_one hκ (hε n) x)
    · exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_gsε κ x)).mul_const _
  have hR : Tendsto (fun n => ∫ x, ((-dgs κ (ε n) v x : ℝ) : ℂ) * χ x) atTop
      (𝓝 (∫ x, (gsD κ v x : ℂ) * χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => κ * ‖v‖ * ‖χ x‖)
      (fun n => ((Complex.continuous_ofReal.comp (continuous_dgs κ (hε n) v).neg).mul
        χ.continuous).aestronglyMeasurable) (χ.integrable.norm.const_mul _)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_right (abs_dgs_le hκ (hε n) v x) (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp [dgs, gsD]
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have ht : Tendsto (fun n => -dgs κ (ε n) v x) atTop (𝓝 (gsD κ v x)) := by
        have := (((tendsto_gsε κ x).const_mul (-κ)).mul
          ((tendsto_sr x).inv₀ hr.ne')).mul_const ⟪x, v⟫ |>.neg
        convert this using 1
        · ext n; simp only [dgs, gsG, ε, one_div]
        · simp only [gsD]; field_simp
      exact ((Complex.continuous_ofReal.tendsto _).comp ht).mul_const _
  simp_rw [hs] at hL
  exact tendsto_nhds_unique hL hR

end IBP

theorem integrable_gs_mul_schwartz {κ : ℝ} (hκ : 0 ≤ κ) (u : 𝓢(ℝ³, ℂ)) :
    Integrable (fun x => (gs κ x : ℂ) * u x) volume :=
  integrable_real_mul_schwartz (continuous_gs κ) (abs_gs_le hκ) u

theorem integrable_gs_div_mul_schwartz {κ : ℝ} (hκ : 0 ≤ κ) (u : 𝓢(ℝ³, ℂ)) :
    Integrable (fun x : ℝ³ => ((gs κ x / ‖x‖ : ℝ) : ℂ) * u x) volume := by
  refine (integrable_schwartz_div_norm (by simp) u).mono'
    ((Complex.measurable_ofReal.comp ((continuous_gs κ).measurable.div
      measurable_norm)).aestronglyMeasurable.mul u.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (abs_gs_le hκ x))
    (norm_nonneg _)

/-- `∫ e^{-κr} (∂₀ + c ∂₁) ψ = κ ∫ e^{-κr} (x₀ + c x₁) / r · ψ`. -/
theorem integral_gs_mul_dbar {κ : ℝ} (hκ : 0 ≤ κ) (c : ℂ) (ψ : 𝓢(ℝ³, ℂ)) :
    ∫ x, (gs κ x : ℂ) * dbar c ψ x =
      κ * ∫ x, ((gs κ x / ‖x‖ : ℝ) : ℂ) * (zL c x * ψ x) := by
  have hi : ∀ i, Integrable (fun x => (gs κ x : ℂ) * (zL c (eb i) • ∂_{eb i} ψ) x) volume :=
    fun i => integrable_gs_mul_schwartz hκ _
  simp only [dbar, sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hi i]
  have e : ∀ i, ∫ x, (gs κ x : ℂ) * (zL c (eb i) • ∂_{eb i} ψ) x =
      zL c (eb i) * ∫ x, (gsD κ (eb i) x : ℂ) * ψ x := by
    intro i
    simp only [smul_apply, smul_eq_mul, mul_left_comm _ (zL c (eb i))]
    rw [integral_const_mul, integral_gs_mul_lineDeriv hκ]
  simp only [e]
  have hD : ∀ i, Integrable (fun x => (gsD κ (eb i) x : ℂ) * ψ x) volume := fun i =>
    integrable_real_mul_schwartz' (measurable_gsD κ _) (abs_gsD_le hκ _) ψ
  have hfun : (fun x => (κ : ℂ) * (((gs κ x / ‖x‖ : ℝ) : ℂ) * (zL c x * ψ x))) =
      fun x => ∑ i, zL c (eb i) * ((gsD κ (eb i) x : ℂ) * ψ x) := by
    ext x
    obtain ⟨h0, h1, h2⟩ := zL_basis c
    simp only [Fin.sum_univ_three, gsD, h0, h1, h2]
    simp only [zL_apply, EuclideanSpace.inner_basisFun_real]
    push_cast; ring
  rw [← integral_const_mul, hfun, integral_finsetSum _ fun i _ => (hD i).const_mul _]
  simp only [integral_const_mul]

/-- **Green's identity for `e^{-κr} (x₀ + c x₁)ˡ`** in `ℝ³`, `c² = -1`:
`∫ e^{-κr} zˡ Δχ = ∫ e^{-κr} (κ² - 2κ(l + 1)/r) zˡ χ`. -/
theorem integral_gs_zmul_laplacian {κ : ℝ} (hκ : 0 ≤ κ) {c : ℂ} (hc : c ^ 2 = -1) (l : ℕ)
    (χ : 𝓢(ℝ³, ℂ)) :
    ∫ x, (gs κ x : ℂ) * zmul c l (Δ χ) x =
      (κ ^ 2 : ℂ) * (∫ x, (gs κ x : ℂ) * zmul c l χ x) -
        (2 * κ * (l + 1) : ℂ) * ∫ x, ((gs κ x / ‖x‖ : ℝ) : ℂ) * zmul c l χ x := by
  have hG := integral_gs_mul_laplacian (V := ℝ³) hκ (by simp) (zmul c l χ)
  have hD := integral_gs_mul_dbar hκ c (zmul c (l - 1) χ)
  rw [dbar_zmul hc] at hD
  have i1 := integrable_gs_mul_schwartz hκ (zmul c l χ)
  have i2 := integrable_gs_div_mul_schwartz hκ (zmul c l χ)
  have hlap : ∫ x, (lapG κ x : ℂ) * zmul c l χ x = (κ ^ 2 : ℂ) * (∫ x, (gs κ x : ℂ) * zmul c l χ x)
      - (2 * κ : ℂ) * ∫ x, ((gs κ x / ‖x‖ : ℝ) : ℂ) * zmul c l χ x := by
    rw [← integral_const_mul (κ ^ 2 : ℂ), ← integral_const_mul (2 * κ : ℂ),
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    congr 1; ext x
    simp only [lapG, finrank_euclideanSpace, Fintype.card_fin]
    push_cast; ring
  have hz : (∫ x, ((gs κ x / ‖x‖ : ℝ) : ℂ) * (zL c x * zmul c (l - 1) χ x)) * l =
      l * ∫ x, ((gs κ x / ‖x‖ : ℝ) : ℂ) * zmul c l χ x := by
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    simp only [zmul_apply]
    rw [← mul_assoc (zL c x), ← pow_succ', Nat.sub_add_cancel hl]
    ring
  have hsplit : ∫ x, (gs κ x : ℂ) * Δ (zmul c l χ) x = (∫ x, (gs κ x : ℂ) * zmul c l (Δ χ) x) +
      ((2 * l : ℕ) : ℂ) * ∫ x, (gs κ x : ℂ) * zmul c (l - 1) (dbar c χ) x := by
    rw [← integral_const_mul, ← integral_add (integrable_gs_mul_schwartz hκ _)
      ((integrable_gs_mul_schwartz hκ _).const_mul _)]
    congr 1; ext x
    rw [laplacian_zmul hc, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hsplit, hlap, hD] at hG
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hG
  linear_combination hG - 2 * κ * hz

open scoped InnerProductSpace LinearPMap in
/-- A vector satisfying the eigenvalue equation weakly, against Schwartz functions, is an
eigenvector of the hydrogen Hamiltonian: Schwartz functions are a core and `H` is
self-adjoint. -/
theorem eigen_of_inner_schwartz
    (H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³)) (hH : IsSelfAdjoint H)
    (hcore : ∀ ψ (h : ψ ∈ H.domain), ∃ φ : ℕ → 𝓢(ℝ³, ℂ),
        ∃ hφ : ∀ n, (φ n).toLp 2 (volume : Measure ℝ³) ∈ H.domain,
        Tendsto (fun n => (φ n).toLp 2 (volume : Measure ℝ³)) atTop (𝓝 ψ) ∧
        Tendsto (fun n => H ⟨(φ n).toLp 2 (volume : Measure ℝ³), hφ n⟩) atTop
          (𝓝 (H ⟨ψ, h⟩)))
    (ψ₀ : Lp ℂ 2 (volume : Measure ℝ³)) (E : ℂ)
    (hw : ∀ (φ : 𝓢(ℝ³, ℂ)) (hφ : φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain),
      ⟪ψ₀, H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ =
        E * ⟪ψ₀, φ.toLp 2 (volume : Measure ℝ³)⟫_ℂ) (hE : (starRingEnd ℂ) E = E) :
    ∃ h : ψ₀ ∈ H.domain, H ⟨ψ₀, h⟩ = E • ψ₀ := by
  have hweak : ∀ x : H.domain, ⟪ψ₀, H x⟫_ℂ = E * ⟪ψ₀, (x : Lp ℂ 2 (volume : Measure ℝ³))⟫_ℂ := by
    intro x
    obtain ⟨φ, hφ, t1, t2⟩ := hcore x x.2
    have l1 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ψ₀)) t2
    have l2 := (Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ψ₀)) t1).const_mul E
    simp_rw [hw _ (hφ _)] at l1
    exact tendsto_nhds_unique l1 l2
  have hall : ∀ x : H.domain, ⟪E • ψ₀, (x : Lp ℂ 2 (volume : Measure ℝ³))⟫_ℂ = ⟪ψ₀, H x⟫_ℂ :=
    fun x => by rw [inner_smul_left, hweak, hE]
  have hadj : ψ₀ ∈ H†.domain := LinearPMap.mem_adjoint_domain_of_exists ψ₀ ⟨E • ψ₀, hall⟩
  have hHa : H† = H := LinearPMap.isSelfAdjoint_def.mp hH
  have hmem : ψ₀ ∈ H.domain := by rw [← hHa]; exact hadj
  refine ⟨hmem, ?_⟩
  have hv := LinearPMap.adjoint_apply_eq hH.dense_domain ⟨ψ₀, hadj⟩ hall
  rw [← hv]
  exact ((LinearPMap.ext_iff.mp hHa).2 (x := ψ₀) (hf := hadj) (hg := hmem)).symm

/-- The excited state `e^{-κr/n} (x₀ + i x₁)ⁿ⁻¹` of hydrogen (`l = m = n - 1`). -/
noncomputable def excited (κ : ℝ) (n : ℕ) (x : ℝ³) : ℂ :=
  (gs (κ / n) x : ℂ) * zL Complex.I x ^ (n - 1)

theorem norm_zL_I_le (x : ℝ³) : ‖zL Complex.I x‖ ≤ ‖x‖ := by
  rw [zL_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 2)]

theorem continuous_excited (κ : ℝ) (n : ℕ) : Continuous (excited κ n) := by
  unfold excited
  exact (Complex.continuous_ofReal.comp (continuous_gs _)).mul ((zL _).continuous.pow _)

theorem memLp_excited {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) :
    MemLp (excited κ n) 2 volume := by
  set a : ℝ := κ / n with ha
  have ha0 : 0 < a := by positivity
  set l := n - 1
  have hm := (continuous_excited κ n).aestronglyMeasurable (μ := volume)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hint := (integrable_exp_neg_mul_norm (V := ℝ³) (by simp) ha0).const_mul
    ((Nat.factorial (2 * l) : ℝ) / a ^ (2 * l))
  refine hint.mono' (hm.norm.pow 2) (Eventually.of_forall fun x => ?_)
  have hr := norm_nonneg x
  have hfac := Real.pow_div_factorial_le_exp (a * ‖x‖) (by positivity) (2 * l)
  have hf : (0 : ℝ) < Nat.factorial (2 * l) := by exact_mod_cast Nat.factorial_pos _
  have hz : ‖zL Complex.I x‖ ^ (2 * l) ≤ ‖x‖ ^ (2 * l) :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_zL_I_le x) _
  rw [Real.norm_of_nonneg (by positivity), excited, norm_mul, Complex.norm_real, gs, ← ha,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, mul_pow, ← pow_mul, mul_comm (n - 1) 2]
  rw [div_le_iff₀ hf, mul_pow] at hfac
  have he : Real.exp (-a * ‖x‖) ^ 2 * Real.exp (a * ‖x‖) = Real.exp (-a * ‖x‖) := by
    rw [sq, mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hpos : 0 < a ^ (2 * l) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  calc Real.exp (-a * ‖x‖) ^ 2 * ‖zL Complex.I x‖ ^ (2 * l) * a ^ (2 * l)
      ≤ Real.exp (-a * ‖x‖) ^ 2 * (a ^ (2 * l) * ‖x‖ ^ (2 * l)) := by
        have h3 : ‖zL Complex.I x‖ ^ (2 * l) * a ^ (2 * l) ≤ a ^ (2 * l) * ‖x‖ ^ (2 * l) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hz hpos.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ Real.exp (-a * ‖x‖) ^ 2 * (Real.exp (a * ‖x‖) * Nat.factorial (2 * l)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = Nat.factorial (2 * l) * Real.exp (-a * ‖x‖) := by
        linear_combination (Nat.factorial (2 * l) : ℝ) * he

theorem excited_ne_zero {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) :
    (memLp_excited hκ hn).toLp (excited κ n) ≠ 0 := by
  intro h0
  have h := (memLp_excited hκ hn).coeFn_toLp
  rw [h0] at h
  have hz := (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³))
  have hae : excited κ n =ᵐ[volume] fun _ => (0 : ℂ) := h.symm.trans hz
  have heq := (Continuous.ae_eq_iff_eq volume (continuous_excited κ n) continuous_const).mp hae
  have := congrFun heq (EuclideanSpace.single 0 1)
  simp [excited, zL_apply, gs] at this

theorem conj_excited (κ : ℝ) (n : ℕ) (x : ℝ³) :
    (starRingEnd ℂ) (excited κ n x) = (gs (κ / n) x : ℂ) * zL (-Complex.I) x ^ (n - 1) := by
  simp [excited, zL_apply, map_pow]

open scoped InnerProductSpace in
/-- The weak eigenvalue equation for the excited state against Schwartz functions. -/
theorem inner_excited_hydrogen_schwartz {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n)
    (H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³))
    (hs0 : ∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³))
    (hact : ∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x)
    (φ : 𝓢(ℝ³, ℂ)) (hφ : φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain) :
    ⟪(memLp_excited hκ hn).toLp _, H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ =
      ((-(κ ^ 2 / (2 * n ^ 2))) : ℝ) *
        ⟪(memLp_excited hκ hn).toLp _, φ.toLp 2 (volume : Measure ℝ³)⟫_ℂ := by
  obtain ⟨h0, hH0⟩ := hs0 φ
  set a : ℝ := κ / n
  set c : ℂ := -Complex.I
  have hc : c ^ 2 = -1 := by simp [c]
  have ha : 0 ≤ a := by positivity
  set l := n - 1
  set I1 := ∫ x, (gs a x : ℂ) * zmul c l (Δ φ) x
  set I2 := ∫ x, ((gs a x / ‖x‖ : ℝ) : ℂ) * zmul c l φ x
  set I3 := ∫ x, (gs a x : ℂ) * zmul c l φ x
  have hG : I1 = (a ^ 2 : ℂ) * I3 - (2 * a * (l + 1) : ℂ) * I2 :=
    integral_gs_zmul_laplacian ha hc l φ
  have hl : (a * (l + 1) : ℂ) = κ := by
    have : ((l : ℕ) : ℂ) + 1 = n := by
      simp only [l]; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [this]; simp only [a]; push_cast; field_simp
  have i1 := integrable_gs_mul_schwartz ha (zmul c l (Δ φ))
  have i2 := integrable_gs_div_mul_schwartz ha (zmul c l φ)
  have hL : ⟪(memLp_excited hκ hn).toLp _, H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ =
      -(1 / 2 : ℂ) * I1 - κ * I2 := by
    simp only [I1, I2]
    rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul, ← integral_sub
      (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_excited hκ hn).coeFn_toLp, hact _ hφ h0,
      (-(1 / 2 : ℂ) • Δ φ).coeFn_toLp 2 (volume : Measure ℝ³),
      φ.coeFn_toLp 2 (volume : Measure ℝ³)] with x e1 e2 e3 e4
    rw [RCLike.inner_apply', e1, e2, hH0, e3, e4, conj_excited]
    simp only [smul_apply, smul_eq_mul, zmul_apply]
    have hr : (κ / ‖x‖ : ℝ) = κ * (1 / ‖x‖) := by ring
    simp only [a, l, c]
    push_cast; ring
  have hR : ⟪(memLp_excited hκ hn).toLp _, φ.toLp 2 (volume : Measure ℝ³)⟫_ℂ = I3 := by
    simp only [I3]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_excited hκ hn).coeFn_toLp, φ.coeFn_toLp 2 (volume : Measure ℝ³)]
      with x e1 e4
    rw [RCLike.inner_apply', e1, e4, conj_excited, zmul_apply]
    ring
  rw [hL, hR, hG]
  have hκa : (κ ^ 2 / (2 * n ^ 2) : ℝ) = a ^ 2 / 2 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [a]; field_simp
  rw [show ((-(κ ^ 2 / (2 * n ^ 2)) : ℝ) : ℂ) = -((a : ℂ) ^ 2 / 2) by
    rw [Complex.ofReal_neg, hκa]; push_cast; ring]
  linear_combination I2 * hl

open scoped InnerProductSpace LinearPMap in
/-- **The Bohr levels of hydrogen.** For `κ > 0` and every `n ≥ 1`,
`e^{-κr/n} (x₀ + i x₁)ⁿ⁻¹` is a nonzero vector in the domain of the hydrogen Hamiltonian
`H = -½ Δ - κ/r` on `L²(ℝ³)`, with `H ψ = -κ²/(2n²) ψ`: the Bohr energies `-Z²/2n²` hartree. -/
theorem exists_hydrogen_excited_states {κ : ℝ} (hκ : 0 < κ) :
    ∃ H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³),
      IsSelfAdjoint H₀ ∧
      (∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³)) ∧
      IsSelfAdjoint H ∧ (∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain) ∧
      (∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x) ∧
      ∀ n (hn : 0 < n), (memLp_excited hκ hn).toLp _ ≠ 0 ∧
        ∃ h : (memLp_excited hκ hn).toLp _ ∈ H.domain,
          H ⟨(memLp_excited hκ hn).toLp _, h⟩ =
            ((-(κ ^ 2 / (2 * n ^ 2)) : ℝ) : ℂ) • (memLp_excited hκ hn).toLp _ := by
  obtain ⟨H₀, H, h0, -, hs0, hH, hdH, hact, hcore⟩ := exists_hydrogen κ
  refine ⟨H₀, H, h0, hs0, hH, hdH, hact, fun n hn => ⟨excited_ne_zero hκ hn, ?_⟩⟩
  exact eigen_of_inner_schwartz H hH hcore _ _
    (inner_excited_hydrogen_schwartz hκ hn H₀ H hs0 hact) (Complex.conj_ofReal _)

/-- `x_i / r`, the radial unit vector's components (`0` at the origin). -/
noncomputable def rad (i : Fin 3) (x : ℝ³) : ℝ := x i / ‖x‖

theorem measurable_rad (i : Fin 3) : Measurable (rad i) := by
  unfold rad; fun_prop

theorem abs_rad_le (i : Fin 3) (x : ℝ³) : |rad i x| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rad]
  rw [rad, abs_div, abs_norm, div_le_one (norm_pos_iff.mpr hx)]
  have := EuclideanSpace.norm_eq x
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i)

theorem sum_rad_sq {x : ℝ³} (hx : x ≠ 0) : ∑ i, rad i x ^ 2 = 1 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [rad, div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (by positivity), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem gs_zero (x : ℝ³) : gs 0 x = 1 := by simp [gs]

/-- **The Laplacian of `r` is `2/r`**, weakly: `Σᵢ ∫ (xᵢ/r) ∂ᵢχ = -2 ∫ χ/r` for Schwartz `χ`.
Obtained from the ground-state identities for `e^{-κr}` by letting `κ → 0`. -/
theorem sum_integral_rad_mul_lineDeriv (χ : 𝓢(ℝ³, ℂ)) :
    ∑ i, ∫ x, (rad i x : ℂ) * ∂_{eb i} χ x = -2 * ∫ x, ((1 / ‖x‖ : ℝ) : ℂ) * χ x := by
  set κ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hκ : ∀ m, 0 < κ m := fun m => by positivity
  have hiD : ∀ (a : ℝ), 0 ≤ a → ∀ i,
      Integrable (fun x => ((gs a x * rad i x : ℝ) : ℂ) * ∂_{eb i} χ x)
      volume := fun a ha i => by
    refine (∂_{eb i} χ).integrable.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Complex.measurable_ofReal.comp ((continuous_gs a).measurable.mul
        (measurable_rad i))).aestronglyMeasurable.mul (∂_{eb i} χ).continuous.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (abs_gs_le ha x)
        (abs_rad_le i x) (abs_nonneg _) zero_le_one).trans (by norm_num))
  -- for each κ > 0
  have hk : ∀ m, ∑ i, ∫ x, ((gs (κ m) x * rad i x : ℝ) : ℂ) * ∂_{eb i} χ x =
      (κ m : ℂ) * (∫ x, (gs (κ m) x : ℂ) * χ x) - 2 * ∫ x, ((gs (κ m) x / ‖x‖ : ℝ) : ℂ) * χ x := by
    intro m
    have hG := integral_gs_mul_laplacian (V := ℝ³) (hκ m).le (by simp) χ
    have hΔ : ∀ x, Δ χ x = ∑ i, ∂_{eb i} (∂_{eb i} χ) x := fun x => by
      rw [SchwartzMap.laplacian_eq_sum eb χ, _root_.sum_apply]
    simp_rw [hΔ, Finset.mul_sum] at hG
    rw [integral_finsetSum _ fun i _ => integrable_gs_mul_schwartz (hκ m).le _] at hG
    simp_rw [integral_gs_mul_lineDeriv (hκ m).le] at hG
    have e : ∀ i, ∫ x, (gsD (κ m) (eb i) x : ℂ) * ∂_{eb i} χ x =
        (κ m : ℂ) * ∫ x, ((gs (κ m) x * rad i x : ℝ) : ℂ) * ∂_{eb i} χ x := by
      intro i
      rw [← integral_const_mul]
      congr 1; ext x
      simp only [gsD, rad, EuclideanSpace.inner_basisFun_real]
      push_cast; ring
    simp_rw [e, ← Finset.mul_sum] at hG
    have i1 := integrable_gs_mul_schwartz (hκ m).le χ
    have i2 := integrable_gs_div_mul_schwartz (hκ m).le χ
    have hlap : ∫ x, (lapG (κ m) x : ℂ) * χ x = (κ m : ℂ) * ((κ m : ℂ) *
        (∫ x, (gs (κ m) x : ℂ) * χ x) - 2 * ∫ x, ((gs (κ m) x / ‖x‖ : ℝ) : ℂ) * χ x) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← integral_const_mul (_ * _ : ℂ),
        ← integral_const_mul (_ * _ : ℂ), ← integral_sub (i1.const_mul _) (i2.const_mul _)]
      congr 1; ext x
      simp only [lapG, finrank_euclideanSpace, Fintype.card_fin]
      push_cast; ring
    rw [hlap] at hG
    exact mul_left_cancel₀ (by exact_mod_cast (hκ m).ne') hG
  have hκ0 : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hgs : ∀ x : ℝ³, Tendsto (fun m => gs (κ m) x) atTop (𝓝 1) := fun x => by
    have hc : Continuous fun a : ℝ => gs a x := by unfold gs; fun_prop
    have := (hc.tendsto 0).comp hκ0
    rw [gs_zero] at this
    exact this
  have hL : Tendsto (fun m => ∑ i, ∫ x, ((gs (κ m) x * rad i x : ℝ) : ℂ) * ∂_{eb i} χ x)
      atTop (𝓝 (∑ i, ∫ x, (rad i x : ℂ) * ∂_{eb i} χ x)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_integral_of_dominated_convergence (fun x => ‖∂_{eb i} χ x‖)
      (fun m => (hiD (κ m) (hκ m).le i).aestronglyMeasurable) (∂_{eb i} χ).integrable.norm
      (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (abs_gs_le (hκ m).le x)
        (abs_rad_le i x) (abs_nonneg _) zero_le_one).trans (by norm_num))
    · have := ((hgs x).mul_const (rad i x))
      rw [one_mul] at this
      exact ((Complex.continuous_ofReal.tendsto _).comp this).mul_const _
  have hR1 : Tendsto (fun m => ∫ x, (gs (κ m) x : ℂ) * χ x) atTop (𝓝 (∫ x, χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖χ x‖)
      (fun m => (integrable_gs_mul_schwartz (hκ m).le χ).aestronglyMeasurable)
      χ.integrable.norm (fun m => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_gs_le (hκ m).le x)
    · simpa using ((Complex.continuous_ofReal.tendsto _).comp (hgs x)).mul_const (χ x)
  have hR2 : Tendsto (fun m => ∫ x, ((gs (κ m) x / ‖x‖ : ℝ) : ℂ) * χ x) atTop
      (𝓝 (∫ x, ((1 / ‖x‖ : ℝ) : ℂ) * χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖χ x‖ / ‖x‖)
      (fun m => (integrable_gs_div_mul_schwartz (hκ m).le χ).aestronglyMeasurable)
      (integrable_schwartz_div_norm (by simp) χ) (fun m => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
        (abs_gs_le (hκ m).le x)) (norm_nonneg _)
    · have := (hgs x).div_const ‖x‖
      exact ((Complex.continuous_ofReal.tendsto _).comp this).mul_const _
  have hR : Tendsto (fun m => (κ m : ℂ) * (∫ x, (gs (κ m) x : ℂ) * χ x) -
      2 * ∫ x, ((gs (κ m) x / ‖x‖ : ℝ) : ℂ) * χ x) atTop
      (𝓝 (0 * (∫ x, χ x) - 2 * ∫ x, ((1 / ‖x‖ : ℝ) : ℂ) * χ x)) :=
    (((Complex.continuous_ofReal.tendsto _).comp hκ0).mul hR1).sub (hR2.const_mul 2)
  simp_rw [hk] at hL
  rw [tendsto_nhds_unique hL hR]
  ring

/-- `(a, b) ↦ conj a · b`, real-bilinear. -/
noncomputable def cB : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

theorem cB_apply (a b : ℂ) : cB a b = (starRingEnd ℂ) a * b := rfl

/-- `conj φ · ψ` as a Schwartz function. -/
noncomputable def cm (φ ψ : 𝓢(ℝ³, ℂ)) : 𝓢(ℝ³, ℂ) := SchwartzMap.pairing cB φ ψ

theorem cm_apply (φ ψ : 𝓢(ℝ³, ℂ)) (x : ℝ³) : cm φ ψ x = (starRingEnd ℂ) (φ x) * ψ x := rfl

theorem lineDeriv_cm (φ ψ : 𝓢(ℝ³, ℂ)) (v : ℝ³) :
    ∂_{v} (cm φ ψ) = cm (∂_{v} φ) ψ + cm φ (∂_{v} ψ) := by
  ext x
  have h1 : HasFDerivAt (fun y => (starRingEnd ℂ) (φ y) * ψ y)
      ((starRingEnd ℂ) (φ x) • fderiv ℝ ψ x +
        ψ x • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ x))) x :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      φ.differentiableAt.hasFDerivAt).mul ψ.differentiableAt.hasFDerivAt
  have e : (fun y => (starRingEnd ℂ) (φ y) * ψ y) = cm φ ψ := rfl
  rw [e] at h1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h1.fderiv]
  simp only [add_apply, cm_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul,
    ContinuousLinearMap.comp_apply, smul_apply]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  ring

/-- **The completed square.** For Schwartz `φ` and real `κ`,
`∫ conj φ (-½Δφ - κφ/r) + κ²/2 ∫ |φ|² = ½ ∫ Σᵢ |∂ᵢφ + κ (xᵢ/r) φ|²`. -/
theorem energy_completed_square (κ : ℝ) (φ : 𝓢(ℝ³, ℂ)) :
    -(1 / 2 : ℂ) * (∫ x, (starRingEnd ℂ) (φ x) * Δ φ x) -
        κ * (∫ x, ((1 / ‖x‖ : ℝ) : ℂ) * cm φ φ x) + (κ ^ 2 / 2 : ℂ) * ∫ x, cm φ φ x =
      ((1 / 2 * ∫ x, ∑ i, ‖∂_{eb i} φ x + (κ * rad i x : ℝ) * φ x‖ ^ 2 : ℝ) : ℂ) := by
  -- the kinetic term
  have hK : ∫ x, (starRingEnd ℂ) (φ x) * Δ φ x = -∑ i, ∫ x, cm (∂_{eb i} φ) (∂_{eb i} φ) x := by
    have hΔ : ∀ x, Δ φ x = ∑ i, ∂_{eb i} (∂_{eb i} φ) x := fun x => by
      rw [SchwartzMap.laplacian_eq_sum eb φ, _root_.sum_apply]
    simp_rw [hΔ, Finset.mul_sum, ← cm_apply]
    rw [integral_finsetSum _ fun i _ => (cm φ (∂_{eb i} (∂_{eb i} φ))).integrable,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) φ
      (∂_{eb i} φ) cB (eb i)
    simpa only [cB_apply, cm_apply] using this
  -- the cross term
  have hC := sum_integral_rad_mul_lineDeriv (cm φ φ)
  simp only [lineDeriv_cm] at hC
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ³), x ≠ 0 := by
    rw [ae_iff]; simp
  have hS : ∀ i, Integrable (fun x => cm (∂_{eb i} φ) (∂_{eb i} φ) x) volume := fun i =>
    (cm _ _).integrable
  have hX : ∀ i, Integrable (fun x => (rad i x : ℂ) * (cm (∂_{eb i} φ) φ + cm φ (∂_{eb i} φ)) x)
      volume := fun i => integrable_real_mul_schwartz' (measurable_rad i) (abs_rad_le i) _
  have hpt : (fun x => ((∑ i, ‖∂_{eb i} φ x + (κ * rad i x : ℝ) * φ x‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume]
      fun x => (∑ i, cm (∂_{eb i} φ) (∂_{eb i} φ) x) +
        (κ : ℂ) * (∑ i, (rad i x : ℂ) * (cm (∂_{eb i} φ) φ + cm φ (∂_{eb i} φ)) x) +
        (κ ^ 2 : ℂ) * cm φ φ x := by
    filter_upwards [h0] with x hx
    have hs := sum_rad_sq hx
    push_cast
    simp only [← Complex.conj_mul', map_add, map_mul, Complex.conj_ofReal, cm_apply,
      Pi.add_apply]
    have hs' : ∑ i, ((rad i x : ℂ)) ^ 2 = 1 := by exact_mod_cast hs
    simp only [Fin.sum_univ_three] at hs' ⊢
    linear_combination (κ ^ 2 * (starRingEnd ℂ) (φ x) * φ x) * hs'
  have hint : Integrable (fun x => ∑ i, ‖∂_{eb i} φ x + (κ * rad i x : ℝ) * φ x‖ ^ 2) volume := by
    have hI := (integrable_finsetSum Finset.univ fun i _ => hS i).add
      (((integrable_finsetSum Finset.univ
      fun i _ => hX i)).const_mul (κ : ℂ)) |>.add ((cm φ φ).integrable.const_mul (κ ^ 2 : ℂ))
    have := (hI.congr hpt.symm).re
    exact this.congr (Eventually.of_forall fun x => Complex.ofReal_re _)
  have iA : Integrable (fun x => ∑ i, cm (∂_{eb i} φ) (∂_{eb i} φ) x) volume :=
    integrable_finsetSum Finset.univ fun i _ => hS i
  have iB : Integrable (fun x => (κ : ℂ) *
      ∑ i, (rad i x : ℂ) * (cm (∂_{eb i} φ) φ + cm φ (∂_{eb i} φ)) x) volume :=
    (integrable_finsetSum Finset.univ fun i _ => hX i).const_mul _
  have iC : Integrable (fun x => (κ ^ 2 : ℂ) * cm φ φ x) volume := (cm φ φ).integrable.const_mul _
  have iAB : Integrable (fun x => (∑ i, cm (∂_{eb i} φ) (∂_{eb i} φ) x) + (κ : ℂ) *
      ∑ i, (rad i x : ℂ) * (cm (∂_{eb i} φ) φ + cm φ (∂_{eb i} φ)) x) volume := iA.add iB
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, integral_congr_ae hpt,
    integral_add iAB iC, integral_add iA iB, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => hS i, integral_finsetSum _ fun i _ => hX i, hK]
  have hC' : ∑ i, ∫ x, (rad i x : ℂ) * (cm (∂_{eb i} φ) φ + cm φ (∂_{eb i} φ)) x =
      -2 * ∫ x, ((1 / ‖x‖ : ℝ) : ℂ) * cm φ φ x := hC
  rw [hC']
  push_cast
  ring

theorem integrable_inv_norm_mul_schwartz (u : 𝓢(ℝ³, ℂ)) :
    Integrable (fun x : ℝ³ => ((1 / ‖x‖ : ℝ) : ℂ) * u x) volume :=
  (integrable_gs_div_mul_schwartz le_rfl u).congr
    (Eventually.of_forall fun x => by simp only [gs_zero])

open scoped InnerProductSpace in
/-- `Re ⟪φ, Hφ⟫ + κ²/2 ‖φ‖² ≥ 0` for Schwartz `φ`. -/
theorem re_inner_hydrogen_schwartz_ge (κ : ℝ)
    (H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³))
    (hs0 : ∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³))
    (hact : ∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x)
    (φ : 𝓢(ℝ³, ℂ)) (hφ : φ.toLp 2 (volume : Measure ℝ³) ∈ H.domain) :
    0 ≤ (⟪φ.toLp 2 (volume : Measure ℝ³), H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ).re +
      κ ^ 2 / 2 * ‖φ.toLp 2 (volume : Measure ℝ³)‖ ^ 2 := by
  obtain ⟨h0, hH0⟩ := hs0 φ
  have hL : ⟪φ.toLp 2 (volume : Measure ℝ³), H ⟨φ.toLp 2 (volume : Measure ℝ³), hφ⟩⟫_ℂ =
      -(1 / 2 : ℂ) * (∫ x, (starRingEnd ℂ) (φ x) * Δ φ x) -
        κ * ∫ x, ((1 / ‖x‖ : ℝ) : ℂ) * cm φ φ x := by
    have i1 : Integrable (fun x => (starRingEnd ℂ) (φ x) * Δ φ x) volume := (cm φ (Δ φ)).integrable
    have i2 := integrable_inv_norm_mul_schwartz (cm φ φ)
    rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hact _ hφ h0, (-(1 / 2 : ℂ) • Δ φ).coeFn_toLp 2 (volume : Measure ℝ³),
      φ.coeFn_toLp 2 (volume : Measure ℝ³)] with x e2 e3 e4
    rw [RCLike.inner_apply', e2, hH0, e3, e4]
    simp only [smul_apply, smul_eq_mul, cm_apply]
    push_cast; ring
  have hN : ‖φ.toLp 2 (volume : Measure ℝ³)‖ ^ 2 = (∫ x, cm φ φ x).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (φ.toLp 2 (volume : Measure ℝ³)), L2.inner_def,
      RCLike.re_to_complex]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 (volume : Measure ℝ³)] with x e4
    rw [RCLike.inner_apply', e4, cm_apply]
  have hE := energy_completed_square κ φ
  rw [hL, hN]
  have := congrArg Complex.re hE
  simp only [Complex.add_re, Complex.ofReal_re] at this
  have hre : ((κ ^ 2 / 2 : ℂ) * ∫ x, cm φ φ x).re = κ ^ 2 / 2 * (∫ x, cm φ φ x).re := by
    rw [show (κ ^ 2 / 2 : ℂ) = ((κ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [← hre, this]
  have : 0 ≤ ∫ x, ∑ i, ‖∂_{eb i} φ x + (κ * rad i x : ℝ) * φ x‖ ^ 2 :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

open scoped InnerProductSpace in
/-- **Hydrogen is bounded below** by its ground-state energy: `H ≥ -κ²/2`, that is,
`Re ⟪ψ, Hψ⟫ ≥ -κ²/2 ‖ψ‖²` on the domain. With the ground state, `-κ²/2` is the bottom of the
spectrum. The proof completes the square,
`⟪φ, Hφ⟫ + κ²/2 ‖φ‖² = ½ ∫ Σᵢ |∂ᵢφ + κ (xᵢ/r) φ|²`. -/
theorem exists_hydrogen_lower_bound (κ : ℝ) :
    ∃ H₀ H : Lp ℂ 2 (volume : Measure ℝ³) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ³),
      IsSelfAdjoint H₀ ∧
      (∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 (volume : Measure ℝ³) ∈ H₀.domain,
        H₀ ⟨φ.toLp 2 (volume : Measure ℝ³), h⟩ =
          (-(1 / 2 : ℂ) • Δ φ).toLp 2 (volume : Measure ℝ³)) ∧
      IsSelfAdjoint H ∧ (∀ ψ, ψ ∈ H.domain ↔ ψ ∈ H₀.domain) ∧
      (∀ ψ (h : ψ ∈ H.domain) (h0 : ψ ∈ H₀.domain),
        H ⟨ψ, h⟩ =ᵐ[volume] fun x => H₀ ⟨ψ, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * ψ x) ∧
      ∀ ψ (h : ψ ∈ H.domain), -(κ ^ 2 / 2) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ⟨ψ, h⟩⟫_ℂ).re := by
  obtain ⟨H₀, H, h0, -, hs0, hH, hdH, hact, hcore⟩ := exists_hydrogen κ
  refine ⟨H₀, H, h0, hs0, hH, hdH, hact, fun ψ h => ?_⟩
  obtain ⟨φ, hφ, t1, t2⟩ := hcore ψ h
  have l1 := (Complex.continuous_re.tendsto _).comp
    (Filter.Tendsto.inner (𝕜 := ℂ) t1 t2)
  have l2 := ((continuous_norm.tendsto _).comp t1).pow 2
  have l := l1.add (l2.const_mul (κ ^ 2 / 2))
  have hge : 0 ≤ (⟪ψ, H ⟨ψ, h⟩⟫_ℂ).re + κ ^ 2 / 2 * ‖ψ‖ ^ 2 :=
    ge_of_tendsto l (Eventually.of_forall fun n =>
      re_inner_hydrogen_schwartz_ge κ H₀ H hs0 hact (φ n) (hφ n))
  linarith

end ISM.Hydrogen
