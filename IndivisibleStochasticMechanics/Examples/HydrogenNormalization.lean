/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenTriangular

/-!
# Weighted normalization and the domain of the Coulomb Hamiltonian

Take an orthonormal basis after multiplying the corrected forms by exp(-ar)/√r.
Complex conjugation in the definition of the physical tests turns the bilinear
integrals into Hilbert pairings. Self-adjointness and the Schwartz core put the
tests in the operator domain. See McCoy and Caprio (arXiv:1605.04994), section II.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap Laplacian
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝓛" => Lp ℂ 2 (volume : Measure ℝ³)

namespace ISM.Hydrogen.Coulomb
noncomputable section


variable {n : ℕ} {P : Fun3} {a κ : ℝ}

def root : Fun3 := fun x => Real.sqrt ‖x‖

theorem slow_root : root ∈ slow := by
  refine ⟨by unfold root; fun_prop, fun b hb => ?_⟩
  obtain ⟨c,hc⟩ := (add_mem Term.one.slow_mem slow_R : (1 : Fun3) + R ∈ slow).2 b hb
  refine ⟨c, fun x => le_trans ?_ (hc x)⟩
  simp only [root, R, Pi.add_apply, Pi.one_apply, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt (norm_nonneg x), sq_nonneg (Real.sqrt ‖x‖ - 1)]

def weight (ha : 0 < a) : slow →ₗ[ℂ] 𝓛 where
  toFun p := (memD ha (slow_mul slow_root p.2)).toLp _
  map_add' p q := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add ((memD ha (slow_mul slow_root p.2)).toLp _)
      ((memD ha (slow_mul slow_root q.2)).toLp _), (memD ha
        (slow_mul slow_root (p + q).property)).coeFn_toLp,
      (memD ha (slow_mul slow_root p.2)).coeFn_toLp,
      (memD ha (slow_mul slow_root q.2)).coeFn_toLp] with x e h g k
    rw [e, Pi.add_apply, h, g, k]
    simp [D, mul_add]
  map_smul' c p := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul c ((memD ha (slow_mul slow_root p.2)).toLp _),
      (memD ha (slow_mul slow_root (c • p).property)).coeFn_toLp,
      (memD ha (slow_mul slow_root p.2)).coeFn_toLp] with x e h g
    rw [RingHom.id_apply, e, Pi.smul_apply, h, g]
    simp [D, mul_left_comm]

theorem weight_ae (ha : 0 < a) (p : slow) :
    weight ha p =ᵐ[volume] D a (root * p.val) :=
  (memD ha (slow_mul slow_root p.2)).coeFn_toLp

theorem weight_inj (ha : 0 < a) : Function.Injective (weight ha) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => Subtype.ext ?_
  apply (Continuous.ae_eq_iff_eq volume p.property.1 continuous_const).mp
  have e := weight_ae ha p
  rw [hp] at e
  filter_upwards [e, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³),
    show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 by simp [ae_iff]] with x he h0 hx
  rw [h0] at he
  have hg : gs a x ≠ 0 := (Real.exp_pos _).ne'
  change p.val x = 0
  simpa [D, R, root, hx, hg, Real.sqrt_eq_zero (norm_nonneg x)] using he.symm

/-- Orthonormalize in the weighted image. The last clause lets us recover all
degree n moments from these tests and the lower moments. -/
theorem normalized (ha : 0 < a) (n : ℕ) :
    ∃ u : Shell (n+1) → slow,
      (∀ i φ, L ha φ (u i) = a * (n+1 : ℂ) * br ha φ (u i)) ∧
      (∀ i j, ⟪weight ha (u i), weight ha (u j)⟫_ℂ = if i = j then 1 else 0) ∧
      (∀ F : Fun3 →ₗ[ℂ] ℂ, low n ≤ LinearMap.ker F →
        (∀ i, F (u i) = 0) → layer n ≤ LinearMap.ker F) := by
  obtain ⟨T, ht, he⟩ := lift_exists ha n
  have hs (p : layer n) : T p ∈ slow := by
    simpa using sub_mem (small n p.2) (small_low _ (ht p))
  let W := (weight ha).comp (T.codRestrict slow hs)
  have hi : Function.Injective W := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => Subtype.ext ?_
    have hz : T p = 0 := congrArg Subtype.val
      (weight_inj ha (show weight ha (T.codRestrict slow hs p) = weight ha 0 by
        rw [map_zero]; exact hp))
    exact Submodule.disjoint_def.mp (disjoint_low n) _ p.2 (by simpa [hz] using ht p)
  let e := LinearEquiv.ofInjective W hi
  obtain ⟨hfin, hd⟩ := layer_dim n
  have hc : Fintype.card (Shell (n+1)) = Module.finrank ℂ (LinearMap.range W) := by
    rw [← e.finrank_eq, hd, card_shell]
  let b := (stdOrthonormalBasis ℂ (LinearMap.range W)).reindex
    (Fintype.equivFinOfCardEq hc).symm
  let v := b.toBasis.map e.symm
  refine ⟨fun i => ⟨T (v i), hs _⟩, fun i => he _, ?_, ?_⟩
  · intro i j
    have hw (k) : W (v k) = (b k).val :=
      LinearEquiv.ofInjective_symm_apply W (h := hi) (b k)
    change ⟪W (v i), W (v j)⟫_ℂ = _
    rw [hw, hw]; exact b.inner_eq_ite i j
  · intro F hl hf p hp
    let z : layer n := ⟨p,hp⟩
    have hz : F (T z) = 0 := by
      rw [← v.sum_repr z, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, map_smul, show F (T (v i)) = 0 from hf i, smul_zero]
    have h := LinearMap.mem_ker.mp (hl (ht z))
    rwa [map_sub, hz, sub_zero] at h

def test (ha : 0 < a) (p : slow) : 𝓛 := (damp ha p.2).star.toLp _
def dual (ha : 0 < a) (p : slow) : 𝓛 := (memD ha p.2).star.toLp _

theorem test_ae (ha : 0 < a) (p : slow) :
    test ha p =ᵐ[volume] fun x => starRingEnd ℂ ((gs a x : ℂ) * p.val x) :=
  (damp ha p.2).star.coeFn_toLp

theorem dual_ae (ha : 0 < a) (p : slow) :
    dual ha p =ᵐ[volume] fun x => starRingEnd ℂ (D a p x) :=
  (memD ha p.2).star.coeFn_toLp

theorem cross (ha : 0 < a) (p q : slow) :
    ⟪dual ha p, test ha q⟫_ℂ = ⟪weight ha q, weight ha p⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [dual_ae ha p, test_ae ha q, weight_ae ha p, weight_ae ha q,
    show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 by simp [ae_iff]] with x hd ht hp hq hx
  rw [hd, ht, hp, hq, RCLike.inner_apply', RCLike.inner_apply', starRingEnd_self_apply]
  simp only [D, R, root, Pi.mul_apply, map_mul, map_div₀, Complex.conj_ofReal]
  have h : (Real.sqrt ‖x‖ : ℂ)^2 = ‖x‖ := by exact_mod_cast Real.sq_sqrt (norm_nonneg x)
  have hn : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
  field_simp
  rw [h]
  ring

open scoped LinearPMap in
theorem on_core (M : Model κ) (u v : 𝓛)
    (hw : ∀ (φ : 𝓢(ℝ³, ℂ)) (h : φ.toLp 2 volume ∈ M.H.domain),
      ⟪u, M.H ⟨φ.toLp 2 volume, h⟩⟫_ℂ = ⟪v, φ.toLp 2 volume⟫_ℂ) :
    ∃ h : u ∈ M.H.domain, M.H ⟨u,h⟩ = v := by
  have hall : ∀ x : M.H.domain, ⟪v, (x : 𝓛)⟫_ℂ = ⟪u, M.H x⟫_ℂ := by
    intro x
    obtain ⟨φ, hφ, t1, t2⟩ := M.core x x.2
    have l := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u)) t2
    simp_rw [hw _ (hφ _)] at l
    exact tendsto_nhds_unique (Filter.Tendsto.inner tendsto_const_nhds t1) l
  have hadj : u ∈ M.H†.domain := LinearPMap.mem_adjoint_domain_of_exists u ⟨v, hall⟩
  have hH : M.H† = M.H := LinearPMap.isSelfAdjoint_def.mp M.sa
  have hmem : u ∈ M.H.domain := by rw [← hH]; exact hadj
  refine ⟨hmem, ?_⟩
  have hv := LinearPMap.adjoint_apply_eq M.sa.dense_domain ⟨u, hadj⟩ hall
  rw [← hv]
  exact ((LinearPMap.ext_iff.mp hH).2 (x := u) (hf := hadj) (hg := hmem)).symm

theorem domain_eq (M : Model κ) (ha : 0 < a) (p : slow)
    (he : ∀ φ, L ha φ p = a * (n+1 : ℂ) * br ha φ p) :
    ∃ h : test ha p ∈ M.H.domain,
      M.shift (-(a^2/2)) ⟨test ha p, h⟩ =
        ((a * ↑(n+1) - κ : ℝ) : ℂ) • dual ha p := by
  let v := ((a * ↑(n+1) - κ : ℝ) : ℂ) • dual ha p +
    ((-(a^2/2) : ℝ) : ℂ) • test ha p
  suffices ∃ h : test ha p ∈ M.H.domain, M.H ⟨test ha p,h⟩ = v by
    obtain ⟨h,e⟩ := this
    exact ⟨h, by rw [Model.shift_apply, e]; exact add_sub_cancel_right _ _⟩
  apply on_core
  intro φ h
  obtain ⟨h0,eh⟩ := M.on_test φ
  have ht (χ : 𝓢(ℝ³, ℂ)) : ⟪test ha p, χ.toLp 2 volume⟫_ℂ = G ha χ p := by
    rw [L2.inner_def, G_eq ha _ p.2]
    refine integral_congr_ae ?_
    filter_upwards [χ.coeFn_toLp 2 (volume : Measure ℝ³), test_ae ha p] with x hx hu
    rw [hx, hu, RCLike.inner_apply', starRingEnd_self_apply]
  have hd : ⟪dual ha p, φ.toLp 2 volume⟫_ℂ = br ha φ p := by
    rw [L2.inner_def, br_eq ha _ p.2]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 (volume : Measure ℝ³), dual_ae ha p] with x hx hu
    rw [hx, hu, RCLike.inner_apply', starRingEnd_self_apply]
  have hh : ⟪test ha p, M.H ⟨φ.toLp 2 volume,h⟩⟫_ℂ =
      -(1/2 : ℂ) * G ha (Δ φ) p - κ * br ha φ p := by
    have h1 : Integrable (fun x => (gs a x : ℂ) * p.val x * Δ φ x) :=
      (damp ha p.2).integrable_mul ((Δ φ).memLp 2 volume)
    have h2 : Integrable (fun x => D a p x * φ x) :=
      (memD ha p.2).integrable_mul (φ.memLp 2 volume)
    rw [L2.inner_def, G_eq ha _ p.2, br_eq ha _ p.2, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub (h1.const_mul _) (h2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [test_ae ha p, M.action _ h h0,
      (-(1/2 : ℂ) • Δ φ).coeFn_toLp 2 (volume : Measure ℝ³),
      φ.coeFn_toLp 2 (volume : Measure ℝ³)] with x hx hw hy hz
    rw [hx, hw, eh, hy, hz, RCLike.inner_apply', starRingEnd_self_apply]
    simp only [smul_apply, smul_eq_mul, D, R, Complex.ofReal_div]
    ring
  unfold v
  rw [hh, inner_add_left, inner_smul_left, inner_smul_left, hd, ht, Complex.conj_ofReal,
    Complex.conj_ofReal]
  push_cast
  have hφ := he φ
  rw [L_eq] at hφ
  linear_combination hφ

end
end ISM.Hydrogen.Coulomb
