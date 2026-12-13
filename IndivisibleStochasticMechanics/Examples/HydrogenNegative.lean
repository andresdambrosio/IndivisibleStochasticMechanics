/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenVirial

/-!
# Negative energies of the Coulomb Hamiltonian

For a negative energy, injectivity of H-E implies a lower norm bound.
The proof uses the Sobolev embedding on the graph domain and decay at infinity.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace SchwartzMap Laplacian
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓛" => Lp ℂ 2 (volume : Measure ℝ³)

namespace ISM.Hydrogen

namespace Model
variable {κ : ℝ} (M : Model κ)

local notation "𝓑" => BoundedContinuousFunction ℝ³ ℂ

theorem representative (u : M.H.graph) :
    ∃ b : 𝓑, (b : ℝ³ → ℂ) =ᵐ[volume] (u.val.1 : ℝ³ → ℂ) := by
  obtain ⟨x, hx, -⟩ := M.H.mem_graph_iff.mp u.property
  have hu : u.val.1 ∈ M.H.domain := hx ▸ x.property
  let φ := fourierL2 u.val.1
  have hi : Integrable (φ : ℝ³ → ℂ) :=
    (integrable_of_memLp_kinetic (by simp) (le_refl 1) φ
      ((M.fourier_domain _).mp ((M.domain _).mp hu))).1
  have hc : Continuous (𝓕⁻ (φ : ℝ³ → ℂ)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hi.comp_neg
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc (∫ x, ‖φ x‖) (fun ξ => ?_), ?_⟩
  · rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  · have he := Lp.fourierInv_ae_eq_integral φ hi
    have h : (𝓕⁻ φ : 𝓛) = u.val.1 := fourierL2.symm_apply_apply _
    rw [h] at he
    exact he.symm

/-- Point evaluation is bounded in the graph norm. -/
theorem embedding :
    ∃ J : M.H.graph →L[ℂ] 𝓑, ∀ u : M.H.graph, (J u : ℝ³ → ℂ) =ᵐ[volume] u.val.1 := by
  have : CompleteSpace M.H.graph := M.sa.isClosed.completeSpace_coe
  choose b hb using M.representative
  let T : M.H.graph →ₗ[ℂ] 𝓑 :=
    { toFun := b
      map_add' := by
        intro x y
        ext z
        have h : (b (x+y) : ℝ³ → ℂ) =ᵐ[volume] ((b x + b y : 𝓑) : ℝ³ → ℂ) := by
          filter_upwards [hb (x+y), hb x, hb y, Lp.coeFn_add x.val.1 y.val.1] with w h1 h2 h3 h4
          exact h1.trans (h4.trans (congrArg₂ (· + ·) h2 h3).symm)
        exact congrFun ((Continuous.ae_eq_iff_eq volume (b _).continuous
          (b x + b y).continuous).mp h) z
      map_smul' := by
        intro c x
        ext z
        have h : (b (c • x) : ℝ³ → ℂ) =ᵐ[volume] ((c • b x : 𝓑) : ℝ³ → ℂ) := by
          filter_upwards [hb (c • x), hb x, Lp.coeFn_smul c x.val.1] with w h1 h2 h3
          exact h1.trans (h3.trans (congrArg (c • ·) h2).symm)
        exact congrFun ((Continuous.ae_eq_iff_eq volume (b _).continuous
          (c • b x).continuous).mp h) z }
  refine ⟨⟨T, T.continuous_of_seq_closed_graph ?_⟩, hb⟩
  intro u x y hx hy
  have ht : Tendsto (fun n => (u n).val.1) atTop (𝓝 x.val.1) :=
    (continuous_fst.comp continuous_subtypeVal).tendsto _ |>.comp hx
  obtain ⟨ns, hns, ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  suffices (y : ℝ³ → ℂ) =ᵐ[volume] (T x : ℝ³ → ℂ) from
    BoundedContinuousFunction.ext (fun w => congrFun
      ((Continuous.ae_eq_iff_eq volume y.continuous (T x).continuous).mp this) w)
  filter_upwards [ha, ae_all_iff.mpr (fun n => hb (u n)), hb x] with w hw hall hwx
  have hl := ((BoundedContinuousFunction.evalCLM ℂ w).continuous.tendsto y).comp
    (hy.comp hns.tendsto_atTop)
  exact (tendsto_nhds_unique (hl.congr' (.of_forall fun n => hall (ns n))) hw).trans hwx.symm

theorem weak_zero {E : ℝ} (hi : Function.Injective (M.shift E)) (f : ℕ → M.H.domain)
    (hn : ∀ n, ‖(f n : 𝓛)‖ = 1) (ht : Tendsto (fun n => M.shift E (f n)) atTop (𝓝 0))
    (l : 𝓛 →L[ℂ] ℂ) : Tendsto (fun n => l (f n : 𝓛)) atTop (𝓝 0) := by
  obtain ⟨g, rfl⟩ := (InnerProductSpace.toDual ℂ 𝓛).surjective l
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy⟩ := (M.shift_dense hi).exists_dist_lt g (show 0 < ε / 2 by positivity)
  have ht' := (tendsto_const_nhds (x := (y : 𝓛))).inner (𝕜 := ℂ) ht
  rw [inner_zero_right] at ht'
  filter_upwards [Metric.tendsto_nhds.mp ht' (ε / 2) (by positivity)] with n h
  rw [dist_zero_right, shift_apply, inner_sub_right, inner_smul_right,
    ← M.sa.inner_map_eq y] at h
  rw [dist_eq_norm] at hy
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (g - M.shift E y) (f n : 𝓛)
  rw [inner_sub_left, hn, mul_one] at h1
  have h2 : ‖⟪M.shift E y, (f n : 𝓛)⟫_ℂ‖ < ε / 2 := by
    rwa [shift_apply, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  rw [dist_zero_right, InnerProductSpace.toDual_apply_apply]
  linarith [norm_le_norm_sub_add ⟪g, (f n : 𝓛)⟫_ℂ ⟪M.shift E y, (f n : 𝓛)⟫_ℂ]

theorem pointwise_zero {E : ℝ} (f : ℕ → M.H.domain)
    (hw : ∀ l : 𝓛 →L[ℂ] ℂ, Tendsto (fun n => l (f n : 𝓛)) atTop (𝓝 0))
    (hn : ∀ n, ‖(f n : 𝓛)‖ = 1) (ht : Tendsto (fun n => M.shift E (f n)) atTop (𝓝 0)) :
    ∃ C : ℝ, (∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖(f n : 𝓛) x‖ ≤ C) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => (f n : 𝓛) x) atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := M.embedding
  let u : ℕ → M.H.graph := fun n =>
    ⟨((f n : 𝓛), M.H (f n)), M.H.mem_graph_iff.mpr ⟨f n, rfl, rfl⟩⟩
  have hrep : ∀ n, (J (u n) : ℝ³ → ℂ) =ᵐ[volume] (f n : 𝓛) := fun n => hJ (u n)
  refine ⟨‖J‖ * (1 + |E|), ?_, ?_⟩
  · filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with n h
    rw [dist_zero_right, shift_apply] at h
    have hu : ‖u n‖ ≤ 1 + |E| := by
      change max ‖(f n : 𝓛)‖ ‖M.H (f n)‖ ≤ _
      rw [hn]
      have hm := norm_le_norm_sub_add (M.H (f n)) ((E : ℂ) • (f n : 𝓛))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hn, mul_one] at hm
      exact max_le (by simp) (by linarith)
    filter_upwards [hrep n] with x hx
    rw [← hx]
    exact ((J (u n)).norm_coe_le_norm x).trans ((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  · filter_upwards [ae_all_iff.mpr hrep] with x hx
    obtain ⟨l, hl, -⟩ := exists_extension_norm_eq M.H.graph
      ((BoundedContinuousFunction.evalCLM ℂ x).comp J)
    let A : 𝓛 →L[ℂ] 𝓛 × 𝓛 := ContinuousLinearMap.id ℂ 𝓛 |>.prod
      ((E : ℂ) • ContinuousLinearMap.id ℂ 𝓛)
    have h1 := hw (l.comp A)
    have h2 := (l.continuous.tendsto (0, 0)).comp
      ((tendsto_const_nhds (x := (0 : 𝓛))).prodMk_nhds ht)
    rw [show ((0 : 𝓛), (0 : 𝓛)) = 0 from rfl, map_zero] at h2
    have h := h1.add h2
    rw [add_zero] at h
    refine h.congr' (.of_forall fun n => ?_)
    change l (A (f n : 𝓛)) + l (0, M.shift E (f n)) = _
    rw [← map_add, show A (f n : 𝓛) + (0, M.shift E (f n)) = (u n).val by
      ext <;> simp [A, u, shift_apply], hl]
    exact hx n

theorem kinetic_nonneg (f : M.H.domain) :
    0 ≤ (⟪(f : 𝓛), M.free ⟨f, (M.domain _).mp f.2⟩⟫_ℂ).re := by
  have : CompleteSpace M.H.graph := M.sa.isClosed.completeSpace_coe
  have hd : ∀ x : M.H.graph, x.val.1 ∈ M.free.domain := by
    intro x
    obtain ⟨u, hu, -⟩ := M.H.mem_graph_iff.mp x.property
    exact (M.domain _).mp (hu ▸ u.property)
  let T : M.H.graph →ₗ[ℂ] 𝓛 :=
    M.free.toFun ∘ₗ ((LinearMap.fst ℂ 𝓛 𝓛 ∘ₗ M.H.graph.subtype).codRestrict _ hd)
  have hc : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun u x y hx hy => ?_
    have hx' : Tendsto (fun n => (u n).val.1) atTop (𝓝 x.val.1) :=
      (continuous_fst.comp continuous_subtypeVal).tendsto _ |>.comp hx
    have hg : (x.val.1, y) ∈ M.free.graph :=
      M.free_sa.isClosed.mem_of_tendsto (hx'.prodMk_nhds hy)
        (.of_forall fun n => M.free.mem_graph ⟨_, hd (u n)⟩)
    exact M.free.mem_graph_snd_inj hg (M.free.mem_graph ⟨_, hd x⟩) rfl
  obtain ⟨φ, hφ, t1, t2⟩ := M.core f f.2
  let u : ℕ → M.H.domain := fun n => ⟨_, hφ n⟩
  let v : M.H.domain → M.H.graph := fun g => ⟨(_, _), M.H.mem_graph g⟩
  have ht : Tendsto (fun n => v (u n)) atTop (𝓝 (v f)) :=
    tendsto_subtype_rng.mpr (t1.prodMk_nhds t2)
  have hl := (Complex.continuous_re.tendsto _).comp
    (Tendsto.inner (𝕜 := ℂ) t1 ((hc.tendsto _).comp ht))
  refine ge_of_tendsto hl (.of_forall fun n => ?_)
  have h := re_inner_hydrogen_schwartz_ge 0 M.free M.free M.on_test
    (by intro x h h0; simp) (φ n) (hd (v (u n)))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, add_zero] at h
  exact h

theorem local_potential {E : ℝ} (f : ℕ → M.H.domain)
    (hw : ∀ l : 𝓛 →L[ℂ] ℂ, Tendsto (fun n => l (f n : 𝓛)) atTop (𝓝 0))
    (hn : ∀ n, ‖(f n : 𝓛)‖ = 1) (ht : Tendsto (fun n => M.shift E (f n)) atTop (𝓝 0))
    (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.ball (0 : ℝ³) R,
      κ / ‖x‖ * ‖(f n : 𝓛) x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hp⟩ := M.pointwise_zero f hw hn ht
  let B := Metric.ball (0 : ℝ³) R
  have hb : IntegrableOn (fun x => |κ| * C ^ 2 / ‖x‖) B volume := by
    refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1) (C := |κ| * C ^ 2)
      (by simp) (.of_forall fun x => ?_) (measurable_const.div measurable_norm).aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _),
      Real.rpow_one, div_eq_mul_inv]
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _x in B, (0 : ℝ)) by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
  · exact .of_forall fun n => ((measurable_const.div measurable_norm).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (f n : 𝓛)).norm.pow 2)).restrict
  · filter_upwards [hC] with n h
    apply ae_restrict_of_ae
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_norm, abs_of_nonneg (sq_nonneg ‖(f n : 𝓛) x‖),
      mul_div_right_comm]
    gcongr
  · apply ae_restrict_of_ae
    filter_upwards [hp] with x hx
    simpa using ((hx.norm.pow 2).const_mul (κ / ‖x‖))

theorem tail_bound (hκ : 0 < κ) (f : M.H.domain) (hn : ‖(f : 𝓛)‖ = 1)
    {δ : ℝ} (hd : 0 < δ) :
    -(⟪(f : 𝓛), M.H f⟫_ℂ).re ≤
      (∫ x in Metric.ball (0 : ℝ³) (κ / δ), κ / ‖x‖ * ‖(f : 𝓛) x‖ ^ 2) + δ := by
  let g := (f : 𝓛)
  let F := fun x => κ / ‖x‖ * ‖g x‖ ^ 2
  let B := Metric.ball (0 : ℝ³) (κ / δ)
  have he : (fun x => (⟪g x, M.W f x⟫_ℂ).re) =ᵐ[volume] F := by
    filter_upwards [M.W_ae f] with x hx
    rw [hx, RCLike.inner_apply', mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hi := L2.integrable_inner (𝕜 := ℂ) g (M.W f)
  have hF : Integrable F := hi.re.congr he
  have hI : (⟪g, M.W f⟫_ℂ).re = ∫ x, F x := by
    rw [L2.inner_def]
    exact (integral_re hi).symm.trans (integral_congr_ae he)
  have hK := M.kinetic_nonneg f
  have hL : -(⟪g, M.H f⟫_ℂ).re ≤ ∫ x, F x := by
    rw [← hI, W, inner_sub_right, Complex.sub_re]
    change 0 ≤ (⟪g, _⟫_ℂ).re at hK
    linarith
  have hN := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hmass : ∫ x, δ * ‖g x‖ ^ 2 = δ := by
    rw [integral_const_mul, ← norm_sq_eq_integral, show ‖g‖ = 1 from hn, one_pow, mul_one]
  refine hL.trans ?_
  change (∫ x, F x) ≤ (∫ x in B, F x) + δ
  conv_rhs => rhs; rw [← hmass]
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [← integral_indicator hB, ← integral_add (hF.indicator hB) (hN.const_mul δ)]
  apply integral_mono hF ((hF.indicator hB).add (hN.const_mul δ))
  intro x
  rw [Pi.add_apply]
  change F x ≤ B.indicator F x + δ * ‖g x‖ ^ 2
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_right (by positivity)
  · have hx' : κ / δ ≤ ‖x‖ := by simpa [B] using hx
    have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx'
    have hh : κ / ‖x‖ ≤ δ := by
      rw [div_le_iff₀ hp, mul_comm]
      exact (div_le_iff₀ hd).mp hx'
    simp only [Set.indicator_of_notMem hx, zero_add]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg ‖g x‖)

theorem no_escape (hκ : 0 < κ) {E : ℝ} (hE : E < 0)
    (f : ℕ → M.H.domain)
    (hw : ∀ l : 𝓛 →L[ℂ] ℂ, Tendsto (fun n => l (f n : 𝓛)) atTop (𝓝 0))
    (hn : ∀ n, ‖(f n : 𝓛)‖ = 1) (ht : Tendsto (fun n => M.shift E (f n)) atTop (𝓝 0)) :
    False := by
  let δ := -E / 3
  have hd : 0 < δ := by unfold δ; linarith
  have h := M.local_potential f hw hn ht (κ / δ)
  obtain ⟨n, h1, h2⟩ := ((h.eventually (gt_mem_nhds hd)).and
    (Metric.tendsto_nhds.mp ht δ hd)).exists
  have hb := M.tail_bound hκ (f n) (hn n) hd
  rw [dist_zero_right] at h2
  have ha := (Complex.re_le_norm ⟪(f n : 𝓛), M.shift E (f n)⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  rw [hn, one_mul] at ha
  have hc := ha.trans_lt h2
  rw [shift_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hc
  simp at hc
  dsimp only [δ] at h1 hb
  unfold δ at hc
  linarith

theorem gap (hκ : 0 < κ) {E : ℝ} (hE : E < 0) (hi : Function.Injective (M.shift E)) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : M.H.domain, c * ‖(f : 𝓛)‖ ≤ ‖M.shift E f‖ := by
  by_contra! h
  have ha : ∀ n : ℕ, ∃ f : M.H.domain, ‖(f : 𝓛)‖ = 1 ∧
      ‖M.shift E f‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨g, hg⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    have hp : 0 < ‖(g : 𝓛)‖ := by
      by_contra! hn
      exact (norm_nonneg _).not_gt (hg.trans_le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
    let z := ((‖(g : 𝓛)‖⁻¹ : ℝ) : ℂ)
    have hz : ‖z‖ = ‖(g : 𝓛)‖⁻¹ := by simp [z]
    refine ⟨z • g, ?_, ?_⟩
    · change ‖z • (g : 𝓛)‖ = 1
      rw [norm_smul, hz, inv_mul_cancel₀ hp.ne']
    · rw [map_smul, norm_smul, hz, inv_mul_lt_iff₀ hp, mul_comm]
      exact hg
  choose f hn hf using ha
  have ht : Tendsto (fun n => M.shift E (f n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hf n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact M.no_escape hκ hE f (M.weak_zero hi f hn ht) hn ht

theorem negative_surjective (hκ : 0 < κ) {E : ℝ} (hE : E < 0)
    (hi : Function.Injective (M.shift E)) : Function.Surjective (M.shift E) := by
  obtain ⟨c, hc, hb⟩ := M.gap hκ hE hi
  intro y
  obtain ⟨z, hz, ht'⟩ := mem_closure_iff_seq_limit.mp (M.shift_dense hi y)
  choose x hx' using hz
  have hx : Tendsto (fun n => M.shift E (x n)) atTop (𝓝 y) := by
    simp_rw [hx']
    exact ht'
  have hg : CauchySeq fun n => (x n : 𝓛) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (c * ε) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i hi j hj
    rw [dist_eq_norm, ← map_sub] at h
    rw [dist_eq_norm]
    have hlt := (hb (x i - x j)).trans_lt h
    exact (mul_lt_mul_iff_right₀ hc).mp hlt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hg
  have ht : Tendsto (fun n => M.H (x n)) atTop (𝓝 (y + (E : ℂ) • u)) := by
    have h := hx.add (hu.const_smul (E : ℂ))
    simp only [shift_apply, sub_add_cancel] at h
    exact h
  have hmem : (u, y + (E : ℂ) • u) ∈ M.H.graph :=
    M.sa.isClosed.mem_of_tendsto (hu.prodMk_nhds ht) (.of_forall fun n => M.H.mem_graph (x n))
  obtain ⟨g, h1, h2⟩ := M.H.mem_graph_iff.mp hmem
  refine ⟨g, ?_⟩
  simp only at h1 h2
  rw [shift_apply, h1, h2, add_sub_cancel_right]

/-- At negative energies a failure of bijectivity is exactly an eigenvalue. -/
theorem negative_spectrum (hκ : 0 < κ) {E : ℝ} (hE : E < 0) :
    ¬ Function.Bijective (M.shift E) ↔
      ∃ f : M.H.domain, (f : 𝓛) ≠ 0 ∧ M.H f = (E : ℂ) • (f : 𝓛) := by
  constructor
  · intro h
    have hn : ¬ Function.Injective (M.shift E) :=
      fun hi => h ⟨hi, M.negative_surjective hκ hE hi⟩
    rw [injective_iff_map_eq_zero] at hn
    push Not at hn
    obtain ⟨f, hf, hne⟩ := hn
    rw [shift_apply, sub_eq_zero] at hf
    exact ⟨f, fun h0 => hne (Subtype.ext h0), hf⟩
  · rintro ⟨f, hf, he⟩ h
    have hz : M.shift E f = M.shift E 0 := by rw [map_zero, shift_apply, he, sub_self]
    exact hf (congrArg Subtype.val (h.1 hz))

theorem no_orthonormal (hκ : 0 < κ) {E : ℝ} (hE : E < 0) (f : ℕ → M.H.domain)
    (ho : Orthonormal ℂ (fun i => (f i : 𝓛)))
    (ht : Tendsto (fun n => M.shift E (f n)) atTop (𝓝 0)) : False := by
  refine M.no_escape hκ hE f (fun l => ?_) ho.norm_eq_one ht
  obtain ⟨g, rfl⟩ := (InnerProductSpace.toDual ℂ 𝓛).surjective l
  have h := (ho.inner_products_summable g).tendsto_atTop_zero.sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, InnerProductSpace.toDual_apply_apply,
    norm_inner_symm (𝕜 := ℂ) g] using h

private theorem infinite_family {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (h : ¬ FiniteDimensional ℂ X) : ∃ v : ℕ → X, Orthonormal ℂ v := by
  let b := Module.Free.chooseBasis ℂ X
  have : Infinite (Module.Free.ChooseBasisIndex ℂ X) :=
    ⟨fun hf => h (Module.Finite.of_basis b)⟩
  let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℂ X)
  exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal
    (b.linearIndependent.comp e e.injective)⟩

/-- Each negative eigenspace is finite dimensional. -/
theorem finite_multiplicity (hκ : 0 < κ) {E : ℝ} (hE : E < 0) :
    FiniteDimensional ℂ (LinearMap.ker (M.shift E)) := by
  classical
  by_contra h
  obtain ⟨v, ho⟩ := infinite_family (X := LinearMap.ker (M.shift E)) h
  refine M.no_orthonormal hκ hE (fun n => (v n).val) ho ?_
  have hz : ∀ n, M.shift E (v n).val = 0 := fun n => (v n).property
  simp only [hz]
  exact tendsto_const_nhds

theorem eigen_bounds (hκ : 0 < κ) {E : ℝ} (hE : E < 0)
    (hs : ¬ Function.Bijective (M.shift E)) :
    -(κ ^ 2 / 2) ≤ E ∧ ∃ f : M.H.domain, ‖(f : 𝓛)‖ = 1 ∧ M.H f = (E : ℂ) • (f : 𝓛) := by
  obtain ⟨f, hf, he⟩ := (M.negative_spectrum hκ hE).mp hs
  have hp := norm_pos_iff.mpr hf
  constructor
  · have h := M.lower_bound f
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    simp [← Complex.ofReal_pow] at h
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp (by linarith)
  · let c := ((‖(f : 𝓛)‖⁻¹ : ℝ) : ℂ)
    refine ⟨c • f, ?_, ?_⟩
    · change ‖c • (f : 𝓛)‖ = 1
      simp [norm_smul, c, hp.ne']
    · rw [LinearPMap.map_smul, he, smul_comm]
      rfl

/-- Only finitely many spectral points can lie below any fixed negative cutoff. -/
theorem finite_below (hκ : 0 < κ) {b : ℝ} (hb : b < 0) :
    {E : ℝ | E ≤ b ∧ ¬ Function.Bijective (M.shift E)}.Finite := by
  classical
  by_contra hinf
  let S := {E : ℝ | E ≤ b ∧ ¬ Function.Bijective (M.shift E)}
  have : Infinite S := Set.infinite_coe_iff.mpr hinf
  let e := Infinite.natEmbedding S
  let a := fun n => (e n).val
  have ha : ∀ n, a n ∈ Set.Icc (-(κ ^ 2 / 2)) b ∧
      ∃ f : M.H.domain, ‖(f : 𝓛)‖ = 1 ∧ M.H f = (a n : ℂ) • (f : 𝓛) := by
    intro n
    have h := (e n).property
    obtain ⟨hl, hx⟩ := M.eigen_bounds hκ (h.1.trans_lt hb) h.2
    exact ⟨⟨hl, h.1⟩, hx⟩
  choose f hn he using fun n => (ha n).2
  have ho : Orthonormal ℂ (fun n => (f n : 𝓛)) := by
    refine ⟨hn, fun i j hij => ?_⟩
    have h := M.sa.inner_map_eq (f i) (f j)
    rw [he, he, inner_smul_left, Complex.conj_ofReal, inner_smul_right] at h
    have hne : (a i : ℂ) ≠ a j := fun heq =>
      hij (e.injective (Subtype.ext (Complex.ofReal_injective heq)))
    exact (mul_eq_mul_right_iff.mp h).resolve_left hne
  obtain ⟨E, hE, σ, hσ, ht⟩ := isCompact_Icc.tendsto_subseq fun n => (ha n).1
  refine M.no_orthonormal hκ (hE.2.trans_lt hb) (f ∘ σ) (ho.comp σ hσ.injective) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hl := ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).sub_const
    (E : ℂ)).norm
  simp only [Function.comp_apply, sub_self, norm_zero] at hl
  simp only [Function.comp_apply, shift_apply, he, ← sub_smul, norm_smul, hn, mul_one]
  exact hl

end Model
end ISM.Hydrogen
