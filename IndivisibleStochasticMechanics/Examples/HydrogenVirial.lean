/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenContinuum

/-!
# The Coulomb virial identity by finite dilations

Use the Schwartz core to avoid differentiating an unknown eigenfunction.
See Teschl, Mathematical Methods in Quantum Mechanics, Theorem 10.3.
For nonnegative energies, injectivity, dense range and failure of surjectivity
are proved for the very same Hamiltonian as the Bohr levels.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap Laplacian
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓛" => Lp ℂ 2 (volume : Measure ℝ³)

namespace ISM.Hydrogen

theorem scaled_mem {s : ℝ} (hs : 0 < s) (f : 𝓛) :
    MemLp (fun x => f (s • x)) 2 volume := by
  have hm := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hs.ne')
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
      (Lp.memLp f)).comp_smul hs.ne')

/-- Pull back by x ↦ s x. No Jacobian prefactor. -/
noncomputable def scale (s : ℝ) (f : 𝓛) : 𝓛 :=
  if hs : 0 < s then (scaled_mem hs f).toLp _ else 0

theorem scale_ae {s : ℝ} (hs : 0 < s) (f : 𝓛) :
    scale s f =ᵐ[volume] fun x => f (s • x) := by
  simp only [scale, hs, ↓reduceDIte]
  exact (scaled_mem hs f).coeFn_toLp

theorem scale_norm_sq {s : ℝ} (hs : 0 < s) (f : 𝓛) :
    ‖scale s f‖ ^ 2 = (s ^ 3)⁻¹ * ‖f‖ ^ 2 := by
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  calc
    _ = ∫ x : ℝ³, ‖f (s • x)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [scale_ae hs f] with x hx
      rw [hx]
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun y => ‖f y‖ ^ 2) s (hR := hs.le)]
      simp [finrank_euclideanSpace]

theorem scale_contract {s : ℝ} (hs : 1 ≤ s) (f g : 𝓛) :
    dist (scale s f) (scale s g) ≤ dist f g := by
  have hp : 0 < s := by linarith
  have he : scale s f - scale s g = scale s (f - g) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (scale s f) (scale s g), scale_ae hp f, scale_ae hp g,
      scale_ae hp (f - g), (Measure.quasiMeasurePreserving_smul volume hp.ne').ae
      (Lp.coeFn_sub f g)] with x he hf hg h1 h2
    simp only [he, Pi.sub_apply, hf, hg, h1, h2]
  rw [dist_eq_norm, dist_eq_norm, he, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    scale_norm_sq hp]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))

theorem scale_schwartz (φ : 𝓢(ℝ³, ℂ)) :
    Tendsto (fun s => scale s (φ.toLp 2 volume)) (𝓝[>] (1 : ℝ)) (𝓝 (φ.toLp 2 volume)) := by
  let f := φ.toLp 2 (volume : Measure ℝ³)
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he : ∀ s : ℝ, 0 < s → ⟪scale s f, f⟫_ℂ = ∫ x, ⟪φ (s • x), φ x⟫_ℂ := by
    intro s hs
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hf : f =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
    filter_upwards [scale_ae hs f, hf, (Measure.quasiMeasurePreserving_smul volume hs.ne').ae hf]
      with x h1 h2 h3
    rw [h1, h2, h3]
  have hi : Tendsto (fun s => ⟪scale s f, f⟫_ℂ) (𝓝[>] (1 : ℝ)) (𝓝 ⟪f, f⟫_ℂ) := by
    have h1 : scale 1 f = f := Lp.ext (by simpa using scale_ae zero_lt_one f)
    have h0 := he 1 zero_lt_one
    rw [h1] at h0
    rw [h0]
    refine Tendsto.congr' (f₁ := fun s => ∫ x, ⟪φ (s • x), φ x⟫_ℂ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (he s (lt_trans zero_lt_one hs)).symm
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => SchwartzMap.seminorm ℝ 0 0 φ * ‖φ x‖)
      (.of_forall fun s => by fun_prop) (.of_forall fun s => .of_forall fun x => ?_)
      (φ.integrable.norm.const_mul _) (.of_forall fun x => ?_)
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℝ _) (norm_nonneg _))
    · exact ((φ.continuous.tendsto _).comp (ht.smul tendsto_const_nhds)).inner
        tendsto_const_nhds
  have hn : Tendsto (fun s => ‖scale s f‖ ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 (‖f‖ ^ 2)) := by
    have h := ((ht.pow 3).inv₀ (by norm_num)).mul_const (‖f‖ ^ 2)
    simp only [one_pow, inv_one, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (scale_norm_sq (lt_trans zero_lt_one hs) f).symm
  have hh := (hn.sub (((Complex.continuous_re.tendsto _).comp hi).const_mul 2)).add_const
    (‖f‖ ^ 2)
  rw [inner_self_eq_norm_sq_to_K] at hh
  have hsq : Tendsto (fun s => ‖scale s f - f‖ ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ)]
    convert hh using 2
    all_goals simp [← Complex.ofReal_pow]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _), f] using hsq.sqrt

theorem scale_tendsto (f : 𝓛) :
    Tendsto (fun s => scale s f) (𝓝[>] (1 : ℝ)) (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ³)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨φ, hφ⟩ := hd.exists_dist_lt f (show 0 < ε / 3 by positivity)
  let g := φ.toLp 2 (volume : Measure ℝ³)
  change dist f g < ε / 3 at hφ
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (scale_schwartz φ)
    (ε / 3) (by positivity)] with s hs h
  change dist (scale s g) g < ε / 3 at h
  have hc := scale_contract (le_of_lt (show 1 < s from hs)) f g
  linarith [dist_triangle (scale s f) (scale s g) f, dist_triangle (scale s g) g f, dist_comm f g]

theorem scale_pair {s : ℝ} (hs : 0 < s) (f g : 𝓛) (u : 𝓛)
    (hu : u =ᵐ[volume] fun x => g (s⁻¹ • x)) :
    ⟪f, u⟫_ℂ = (s : ℂ) ^ 3 * ⟪scale s f, g⟫_ℂ := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : ℝ³ => ⟪f (s • x), g x⟫_ℂ) hs.le
  simp only [smul_inv_smul₀ hs.ne', finrank_euclideanSpace, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_pow] at h
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [scale_ae hs f] with x hx
    rw [hx]

theorem scale_dil_pair {s : ℝ} (hs : 0 < s) (f : 𝓛) (φ : 𝓢(ℝ³, ℂ)) :
    ⟪f, (dil hs φ).toLp 2 volume⟫_ℂ =
      (s : ℂ) ^ 3 * ⟪scale s f, φ.toLp 2 volume⟫_ℂ := by
  refine scale_pair hs _ _ _ ?_
  filter_upwards [(dil hs φ).coeFn_toLp 2 (volume : Measure ℝ³),
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs.ne')).ae
      (φ.coeFn_toLp 2 (volume : Measure ℝ³))] with x hx hy
  rw [hx, dil_apply, hy]

/-- W denotes the positive multiplier κ/r. -/
theorem scale_coulomb_pair {s : ℝ} (hs : 0 < s) {κ : ℝ} (f w g v : 𝓛)
    (hw : w =ᵐ[volume] fun x => ((κ / ‖x‖ : ℝ) : ℂ) * f x)
    (hv : v =ᵐ[volume] fun x => ((κ / ‖x‖ : ℝ) : ℂ) * g x) :
    ⟪scale s f, v⟫_ℂ = (s : ℂ) * ⟪scale s w, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [scale_ae hs f, scale_ae hs w, hv,
    (Measure.quasiMeasurePreserving_smul volume hs.ne').ae hw] with x hf hw' hx hy
  rw [hf, hw', hx, hy, norm_smul, Real.norm_of_nonneg hs.le,
    RCLike.inner_apply', RCLike.inner_apply']
  simp only [map_mul, Complex.conj_ofReal]
  have he : s * (κ / (s * ‖x‖)) = κ / ‖x‖ := by
    rw [← div_div, mul_div_assoc', mul_div_cancel₀ _ hs.ne']
  rw [← he, Complex.ofReal_mul]
  ring

theorem coulomb_pos {κ : ℝ} (hκ : 0 < κ) (f w : 𝓛) (hf : f ≠ 0)
    (hw : w =ᵐ[volume] fun x => ((κ / ‖x‖ : ℝ) : ℂ) * f x) :
    0 < (⟪w, f⟫_ℂ).re := by
  let F := fun x => κ / ‖x‖ * ‖f x‖ ^ 2
  have hi := (L2.integrable_inner (𝕜 := ℂ) w f).re
  have he : (fun x => (⟪w x, f x⟫_ℂ).re) =ᵐ[volume] F := by
    filter_upwards [hw] with x hx
    rw [hx, RCLike.inner_apply', map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [L2.inner_def]
  change 0 < RCLike.re (∫ x, ⟪w x, f x⟫_ℂ)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) w f)]
  change 0 < ∫ x, (⟪w x, f x⟫_ℂ).re
  rw [integral_congr_ae he]
  have hn : 0 ≤ᵐ[volume] F := .of_forall fun x => by simp only [F, Pi.zero_apply]; positivity
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun hz => hf ?_
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn (hi.congr he)).mp hz.symm
  refine Lp.ext ?_
  filter_upwards [ha, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³),
    show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx h0 hx0
  rw [h0]
  have hp : 0 < κ / ‖x‖ := div_pos hκ (norm_pos_iff.mpr hx0)
  simp only [F, Pi.zero_apply, mul_eq_zero, hp.ne', false_or, pow_eq_zero_iff (by decide : 2 ≠ 0),
    norm_eq_zero] at hx
  exact hx

/-- The free and Coulomb operators on the same domain, with a Schwartz graph core. -/
structure Model (κ : ℝ) where
  free : 𝓛 →ₗ.[ℂ] 𝓛
  H : 𝓛 →ₗ.[ℂ] 𝓛
  free_sa : IsSelfAdjoint free
  sa : IsSelfAdjoint H
  domain : ∀ f, f ∈ H.domain ↔ f ∈ free.domain
  fourier_domain : ∀ f, f ∈ free.domain ↔
    MemLp (fun ξ => (kineticSymbol ξ : ℂ) * fourierL2 f ξ) 2 volume
  on_test : ∀ φ : 𝓢(ℝ³, ℂ), ∃ h : φ.toLp 2 volume ∈ free.domain,
    free ⟨φ.toLp 2 volume, h⟩ = (-(1 / 2 : ℂ) • Δ φ).toLp 2 volume
  action : ∀ f (h : f ∈ H.domain) (h0 : f ∈ free.domain),
    H ⟨f, h⟩ =ᵐ[volume] fun x => free ⟨f, h0⟩ x - ((κ / ‖x‖ : ℝ) : ℂ) * f x
  core : ∀ f (h : f ∈ H.domain), ∃ φ : ℕ → 𝓢(ℝ³, ℂ),
    ∃ hφ : ∀ n, (φ n).toLp 2 volume ∈ H.domain,
    Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 f) ∧
    Tendsto (fun n => H ⟨(φ n).toLp 2 volume, hφ n⟩) atTop (𝓝 (H ⟨f, h⟩))

theorem model_nonempty (κ : ℝ) : Nonempty (Model κ) := by
  obtain ⟨T, H, hT, hd0, ht, hH, hd, ha, hc⟩ := exists_hydrogen κ
  exact ⟨⟨T, H, hT, hH, hd, hd0, ht, ha, hc⟩⟩

namespace Model
variable {κ : ℝ} (M : Model κ)

noncomputable def W (f : M.H.domain) : 𝓛 :=
  M.free ⟨f, (M.domain f).mp f.2⟩ - M.H f

theorem W_ae (f : M.H.domain) :
    M.W f =ᵐ[volume] fun x => ((κ / ‖x‖ : ℝ) : ℂ) * (f : 𝓛) x := by
  unfold W
  filter_upwards [Lp.coeFn_sub (M.free ⟨f, (M.domain f).mp f.2⟩) (M.H f),
    M.action f f.2 ((M.domain f).mp f.2)] with x hx hy
  simp only [hx, Pi.sub_apply, hy, sub_sub_cancel]

theorem free_scale {s : ℝ} (hs : 0 < s) (f : M.H.domain) (φ : 𝓢(ℝ³, ℂ))
    (hφ : φ.toLp 2 volume ∈ M.H.domain) :
    ⟪scale s f, M.free ⟨φ.toLp 2 volume, (M.domain _).mp hφ⟩⟫_ℂ =
      (s : ℂ) ^ 2 * ⟪scale s (M.free ⟨f, (M.domain f).mp f.2⟩), φ.toLp 2 volume⟫_ℂ := by
  obtain ⟨hd, he⟩ := M.on_test (dil hs φ)
  have hi := M.free_sa.inner_map_eq ⟨f, (M.domain f).mp f.2⟩ ⟨_, hd⟩
  rw [he] at hi
  have hh : (-(1 / 2 : ℂ) • Δ (dil hs φ)).toLp 2 (volume : Measure ℝ³) =
      ((s : ℂ)⁻¹ ^ 2) • (dil hs (-(1 / 2 : ℂ) • Δ φ)).toLp 2 volume := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
      ← map_smul]
    congr 1
    ext x
    simp only [laplacian_dil, smul_apply, dil_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_pow, Complex.ofReal_inv]
    ring
  simp only [hh, inner_smul_right, scale_dil_pair] at hi
  rw [(M.on_test φ).choose_spec]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp at hi
  linear_combination -hi

theorem scale_eigen_free {s : ℝ} (hs : 0 < s) (f : M.H.domain) {E : ℝ}
    (he : M.H f = (E : ℂ) • (f : 𝓛)) :
    scale s (M.free ⟨f, (M.domain f).mp f.2⟩) =
      scale s (M.W f) + (E : ℂ) • scale s f := by
  have hx : M.free ⟨f, (M.domain f).mp f.2⟩ = M.W f + (E : ℂ) • (f : 𝓛) := by
    rw [← he, W, sub_add_cancel]
  let p := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ³) hs.ne'
  rw [hx]
  refine Lp.ext ?_
  filter_upwards [scale_ae hs (M.W f + (E : ℂ) • (f : 𝓛)),
    Lp.coeFn_add (scale s (M.W f)) ((E : ℂ) • scale s f),
    Lp.coeFn_smul (E : ℂ) (scale s f), scale_ae hs (M.W f), scale_ae hs f,
    p.ae (Lp.coeFn_add (M.W f) ((E : ℂ) • (f : 𝓛))),
    p.ae (Lp.coeFn_smul (E : ℂ) (f : 𝓛))] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, h7]

theorem scale_test {s : ℝ} (hs : 0 < s) (f : M.H.domain) {E : ℝ}
    (he : M.H f = (E : ℂ) • (f : 𝓛)) (φ : 𝓢(ℝ³, ℂ))
    (hφ : φ.toLp 2 volume ∈ M.H.domain) :
    ⟪scale s f, M.H ⟨_, hφ⟩⟫_ℂ =
      (s : ℂ) ^ 2 * E * ⟪scale s f, φ.toLp 2 volume⟫_ℂ +
      ((s : ℂ) ^ 2 - s) * ⟪scale s (M.W f), φ.toLp 2 volume⟫_ℂ := by
  have hc := scale_coulomb_pair hs _ _ _ _ (M.W_ae f) (M.W_ae ⟨_, hφ⟩)
  have ht := M.free_scale hs f φ hφ
  rw [M.scale_eigen_free hs f he, inner_add_left, inner_smul_left, Complex.conj_ofReal] at ht
  simp only [W, inner_sub_right] at hc
  simp only [W] at ht ⊢
  linear_combination ht - hc

theorem finite_virial {s : ℝ} (hs : 1 < s) (f : M.H.domain) {E : ℝ}
    (he : M.H f = (E : ℂ) • (f : 𝓛)) :
    ((s : ℂ) + 1) * E * ⟪scale s f, (f : 𝓛)⟫_ℂ +
      s * ⟪scale s (M.W f), (f : 𝓛)⟫_ℂ = 0 := by
  obtain ⟨φ, hφ, ht, hu⟩ := M.core f f.2
  have left := (tendsto_const_nhds (x := scale s f)).inner (𝕜 := ℂ) hu
  have right := (((tendsto_const_nhds (x := scale s f)).inner (𝕜 := ℂ) ht).const_mul
    ((s : ℂ) ^ 2 * E)).add
    (((tendsto_const_nhds (x := scale s (M.W f))).inner (𝕜 := ℂ) ht).const_mul
      ((s : ℂ) ^ 2 - s))
  simp_rw [M.scale_test (zero_lt_one.trans hs) f he _ (hφ _)] at left
  have h := tendsto_nhds_unique left right
  rw [he, inner_smul_right] at h
  have hn : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
  apply mul_left_cancel₀ hn
  linear_combination -h

/-- Coulomb virial theorem for every eigenvector in the operator domain. -/
theorem virial (f : M.H.domain) {E : ℝ} (he : M.H f = (E : ℂ) • (f : 𝓛)) :
    2 * E * ‖(f : 𝓛)‖ ^ 2 + (⟪M.W f, (f : 𝓛)⟫_ℂ).re = 0 := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hu := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have ha := ((hu.add_const 1).mul_const (E : ℂ)).mul
    ((scale_tendsto f).inner (𝕜 := ℂ) (tendsto_const_nhds (x := (f : 𝓛))))
  have hb := hu.mul ((scale_tendsto (M.W f)).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := (f : 𝓛))))
  have h := tendsto_nhds_unique_of_eventuallyEq (ha.add hb) (tendsto_const_nhds (x := 0))
    (show _ =ᶠ[𝓝[>] (1 : ℝ)] _ from by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact M.finite_virial hs f he)
  rw [inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  simp [← Complex.ofReal_pow] at hr
  linarith

theorem eigenvalue_neg (hκ : 0 < κ) (f : M.H.domain) (hf : (f : 𝓛) ≠ 0) {E : ℝ}
    (he : M.H f = (E : ℂ) • (f : 𝓛)) : E < 0 := by
  have hp := coulomb_pos hκ _ _ hf (M.W_ae f)
  have hv := M.virial f he
  by_contra! hn
  linarith [show 0 ≤ 2 * E * ‖(f : 𝓛)‖ ^ 2 by positivity]

/-- H minus a real spectral parameter, with the original operator domain. -/
noncomputable def shift (E : ℝ) : M.H.domain →ₗ[ℂ] 𝓛 :=
  M.H.toFun - (E : ℂ) • M.H.domain.subtype

theorem shift_apply (E : ℝ) (f : M.H.domain) :
    M.shift E f = M.H f - (E : ℂ) • (f : 𝓛) := rfl

theorem shift_injective (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    Function.Injective (M.shift E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  rw [shift_apply, sub_eq_zero] at hf
  exact Subtype.ext (by_contra fun h => (M.eigenvalue_neg hκ f h hf).not_ge hE)

theorem shift_dense {E : ℝ} (hi : Function.Injective (M.shift E)) :
    DenseRange (M.shift E) := by
  have hb : (LinearMap.range (M.shift E))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hw : ∀ (φ : 𝓢(ℝ³, ℂ)) (hφ : φ.toLp 2 volume ∈ M.H.domain),
        ⟪y, M.H ⟨_, hφ⟩⟫_ℂ = E * ⟪y, φ.toLp 2 volume⟫_ℂ := by
      intro φ hφ
      have h := (Submodule.mem_orthogonal' _ _).mp hy _ ⟨⟨_, hφ⟩, rfl⟩
      rw [shift_apply, inner_sub_right, inner_smul_right, sub_eq_zero] at h
      exact h
    obtain ⟨h, he⟩ := eigen_of_inner_schwartz M.H M.sa M.core y E hw (Complex.conj_ofReal _)
    have hz : M.shift E ⟨y, h⟩ = M.shift E 0 := by rw [map_zero, shift_apply, he]; simp
    exact congrArg Subtype.val (hi hz)
  have hd : (LinearMap.range (M.shift E)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hb, Submodule.bot_orthogonal_eq_top]
  intro x
  change x ∈ (LinearMap.range (M.shift E)).topologicalClosure
  rw [hd]
  trivial

theorem shift_not_surjective {E : ℝ} (hE : 0 ≤ E) (hi : Function.Injective (M.shift E)) :
    ¬ Function.Surjective (M.shift E) := by
  intro hs
  let e := LinearEquiv.ofBijective (M.shift E) ⟨hi, hs⟩
  let R := M.H.domain.subtype ∘ₗ e.symm.toLinearMap
  have hm : ∀ x, M.shift E (e.symm x) = x := e.apply_symm_apply
  have hR : R.IsSymmetric := by
    intro x y
    have h := M.sa.inner_map_eq (e.symm x) (e.symm y)
    have hx := hm x
    have hy := hm y
    rw [shift_apply, sub_eq_iff_eq_add] at hx hy
    rw [hx, hy, inner_add_left, inner_add_right, inner_smul_left, Complex.conj_ofReal,
      inner_smul_right, add_left_inj] at h
    exact h.symm
  obtain ⟨C, hC, hb⟩ := (show 𝓛 →L[ℂ] 𝓛 from ⟨R, hR.continuous⟩).bound
  obtain ⟨ψ, hψ, hn, hr⟩ := approximate_energy κ M.free M.H M.on_test M.domain M.action
    E hE (1 / C) (by positivity)
  let f : M.H.domain := ⟨ψ, hψ⟩
  have h := hb (M.shift E f)
  change ‖(e.symm (e f) : 𝓛)‖ ≤ _ at h
  rw [e.symm_apply_apply, shift_apply] at h
  rw [lt_div_iff₀ hC, mul_comm] at hr
  change ‖ψ‖ ≤ _ at h
  rw [hn] at h
  exact hr.not_ge h

/-- Continuous spectrum in the operator sense, including the threshold. -/
theorem continuous_spectrum (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    Function.Injective (M.shift E) ∧ DenseRange (M.shift E) ∧
      ¬ Function.Surjective (M.shift E) := by
  have hi := M.shift_injective hκ hE
  exact ⟨hi, M.shift_dense hi, M.shift_not_surjective hE hi⟩

theorem bohr (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) :
    ¬ Function.Injective (M.shift (-(κ ^ 2 / (2 * n ^ 2)))) := by
  obtain ⟨h, he⟩ := eigen_of_inner_schwartz M.H M.sa M.core _ _
    (inner_excited_hydrogen_schwartz hκ hn M.free M.H M.on_test M.action)
    (Complex.conj_ofReal _)
  intro hi
  have hx : M.shift (-(κ ^ 2 / (2 * n ^ 2))) ⟨_, h⟩ = M.shift (-(κ ^ 2 / (2 * n ^ 2))) 0 := by
    rw [map_zero, shift_apply, he]; simp
  exact excited_ne_zero hκ hn (congrArg Subtype.val (hi hx))

theorem lower_bound (f : M.H.domain) :
    -(κ ^ 2 / 2) * ‖(f : 𝓛)‖ ^ 2 ≤ (⟪(f : 𝓛), M.H f⟫_ℂ).re := by
  obtain ⟨φ, hφ, t1, t2⟩ := M.core f f.2
  have l1 := (Complex.continuous_re.tendsto _).comp (Tendsto.inner (𝕜 := ℂ) t1 t2)
  have l2 := ((continuous_norm.tendsto _).comp t1).pow 2
  have l := l1.add (l2.const_mul (κ ^ 2 / 2))
  have hge : 0 ≤ (⟪(f : 𝓛), M.H f⟫_ℂ).re + κ ^ 2 / 2 * ‖(f : 𝓛)‖ ^ 2 :=
    ge_of_tendsto l (Eventually.of_forall fun n =>
      re_inner_hydrogen_schwartz_ge κ M.free M.H M.on_test M.action (φ n) (hφ n))
  linarith

end Model

end ISM.Hydrogen
