/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenForms

/-!
# Coulomb weights and the radial weak identities

At fixed scale a > 0 the dual of a test has a 1/r singularity. Control its
square integral locally and at infinity, then differentiate the ground-state
Green identities in a. This treats the origin without a pointwise Laplacian there.
See McCoy and Caprio (arXiv:1605.04994), equations (7)–(9), for the weight.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped SchwartzMap Laplacian LineDeriv
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace ISM.Hydrogen.Coulomb
noncomputable section


variable {n : ℕ} {P Q : Fun3} {a : ℝ}

def slow : Submodule ℂ Fun3 where
  carrier := {p | Continuous p ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ x, ‖p x‖ ≤ C * Real.exp (b * ‖x‖)}
  zero_mem' := ⟨continuous_const, fun _ _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro p q ⟨hp, h⟩ ⟨hq, g⟩
    refine ⟨hp.add hq, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := h b hb
    obtain ⟨d, hd⟩ := g b hb
    refine ⟨c+d, fun x => ?_⟩
    rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hc x) (hd x))
  smul_mem' := by
    rintro c p ⟨hp, h⟩
    refine ⟨hp.const_smul c, fun b hb => ?_⟩
    obtain ⟨d, hd⟩ := h b hb
    refine ⟨‖c‖ * d, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd x) (norm_nonneg _)

theorem slow_mul (hp : P ∈ slow) (hq : Q ∈ slow) : P*Q ∈ slow := by
  refine ⟨hp.1.mul hq.1, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := hp.2 (b/2) (by positivity)
  obtain ⟨d, hd⟩ := hq.2 (b/2) (by positivity)
  refine ⟨c*d, fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  convert mul_le_mul (hc x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (hc x)) using 1
  rw [mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

theorem slow_bound (hp : Continuous P) (h : ∀ x, ‖P x‖ ≤ ‖x‖) : P ∈ slow := by
  refine ⟨hp, fun b hb => ⟨b⁻¹, fun x => (h x).trans ?_⟩⟩
  rw [le_inv_mul_iff₀ hb]
  linarith [Real.add_one_le_exp (b * ‖x‖)]

theorem slow_R : R ∈ slow := slow_bound Term.rad.cont (by simp [R])

theorem slow_X (i : Fin 3) : X i ∈ slow := by
  apply slow_bound (by unfold X; fun_prop)
  intro x
  simpa [X] using PiLp.norm_apply_le x i

theorem Term.slow_mem (h : Term n P) : P ∈ slow := by
  induction h with
  | one =>
    refine ⟨continuous_const, fun b hb => ⟨1, fun x => ?_⟩⟩
    simpa using Real.one_le_exp (show 0 ≤ b * ‖x‖ by positivity)
  | rad => exact slow_R
  | next i _ ih => exact slow_mul (slow_X i) ih

theorem small (n : ℕ) : layer n ≤ slow :=
  Submodule.span_le.mpr fun _ h => Term.slow_mem h

theorem small_low (n : ℕ) : low n ≤ slow := iSup₂_le fun k _ => small k

def D (a : ℝ) (p : Fun3) : Fun3 := fun x => (gs a x : ℂ) / R x * p x

theorem normD (a : ℝ) (p : Fun3) (x : ℝ³) :
    ‖D a p x‖ = gs a x / ‖x‖ * ‖p x‖ := by
  simp only [D, R, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, abs_of_pos (show 0 < gs a x from Real.exp_pos _)]

theorem damp (ha : 0 < a) (hp : P ∈ slow) :
    MemLp (fun x => (gs a x : ℂ) * P x) 2 volume := by
  obtain ⟨C, hc⟩ := hp.2 (a/2) (by positivity)
  have hm := ((Complex.continuous_ofReal.comp (continuous_gs (V := ℝ³) a)).mul
    hp.1).aestronglyMeasurable (μ := volume)
  refine ((memLp_gs (half_pos ha)).const_mul (C : ℂ)).mono hm (.of_forall fun x => ?_)
  simp only [norm_mul, Complex.norm_real, gs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (hc x) (Real.exp_pos _).le).trans
  rw [mul_left_comm, ← Real.exp_add, show -a * ‖x‖ + a / 2 * ‖x‖ = -(a/2)*‖x‖ by ring]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem memD (ha : 0 < a) (hp : P ∈ slow) : MemLp (D a P) 2 volume := by
  obtain ⟨C, hc⟩ := hp.2 a ha
  have hm : AEStronglyMeasurable (D a P) volume := by
    exact (((Complex.continuous_ofReal.comp (continuous_gs a)).measurable.div
      Term.rad.cont.measurable).mul hp.1.measurable).aestronglyMeasurable
  let B := Metric.ball (0 : ℝ³) 1
  let g := B.indicator fun x => -C / ‖x‖
  have hg : MemLp g 2 volume := memLp_coulomb_ball C
  refine (hg.norm.add (damp ha hp).norm).mono hm (.of_forall fun x => ?_)
  simp only [Pi.add_apply, normD, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  by_cases h : x ∈ B
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [show g x = -C / ‖x‖ from Set.indicator_of_mem h _,
      abs_div, abs_neg, abs_norm, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    unfold gs
    apply (mul_le_mul_of_nonneg_left (hc x) (Real.exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    exact le_abs_self _
  · apply le_add_of_nonneg_of_le (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [B, Metric.mem_ball, dist_zero_right, not_lt] at h
    exact (div_le_self (Real.exp_pos _).le h).trans (le_abs_self _)

theorem D_R (a : ℝ) (p : Fun3) :
    D a (R*p) =ᵐ[volume] fun x => (gs a x : ℂ) * p x := by
  filter_upwards [show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  simp only [D, Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ (by simp [R, hx] : R x ≠ 0)]

/-- Pair the dual with any L² function. The projection only extends this linear map
outside the submodule of slow growth. All uses evaluate it on that submodule. -/
def pairing (ha : 0 < a) {φ : Fun3} (hφ : MemLp φ 2 volume) : Fun3 →ₗ[ℂ] ℂ :=
  let L : slow →ₗ[ℂ] ℂ := {
    toFun p := ∫ x, D a p x * φ x
    map_add' := by
      intro p q
      change (∫ x, D a (p.val + q.val) x * φ x) = _
      rw [← integral_add (f := fun x => D a p x * φ x) (g := fun x => D a q x * φ x)
        ((memD ha p.2).integrable_mul hφ)
        ((memD ha q.2).integrable_mul hφ)]
      simp only [D, Pi.add_apply, mul_add, add_mul]
    map_smul' := by
      intro c p
      change (∫ x, D a (c • p.val) x * φ x) = c * _
      rw [← integral_const_mul]
      simp only [D, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc] }
  L.comp (slow.projectionOnto _ slow.exists_isCompl.choose_spec)

theorem pairing_eq (ha : 0 < a) {φ : Fun3} (hφ : MemLp φ 2 volume) (hp : P ∈ slow) :
    pairing ha hφ P = ∫ x, D a P x * φ x := by
  unfold pairing
  rw [LinearMap.comp_apply, show slow.projectionOnto _ slow.exists_isCompl.choose_spec P =
    ⟨P, hp⟩ from Submodule.projectionOnto_apply_left _ ⟨P,hp⟩]
  rfl

def br (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) := pairing ha (φ.memLp 2 volume)

theorem br_eq (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (hp : P ∈ slow) :
    br ha φ P = ∫ x, D a P x * φ x := pairing_eq ha _ hp

def G (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) : Fun3 →ₗ[ℂ] ℂ :=
  (br ha φ).comp (LinearMap.mulLeft ℂ R)

theorem G_eq (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (hp : P ∈ slow) :
    G ha φ P = ∫ x, (gs a x : ℂ) * P x * φ x := by
  change br ha φ (R*P) = _
  rw [br_eq ha φ (slow_mul slow_R hp)]
  refine integral_congr_ae ?_
  filter_upwards [D_R a P] with x hx
  rw [hx]

theorem G_one (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) :
    G ha φ 1 = ∫ x, (gs a x : ℂ) * φ x := by
  simp only [G_eq ha φ Term.one.slow_mem, Pi.one_apply, mul_one]

theorem br_one (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) :
    br ha φ 1 = ∫ x, ((gs a x / ‖x‖ : ℝ) : ℂ) * φ x := by
  simp only [br_eq ha φ Term.one.slow_mem, D, R, Pi.one_apply, mul_one, Complex.ofReal_div]

/-- The derivative of the singular pairing in the scale is the regular pairing
with a minus sign. Restrict the scale to b > a/2 for a common integrable bound. -/
theorem dbr (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (hp : P ∈ slow) :
    HasDerivAt (fun b => ∫ x, D b P x * φ x) (-G ha φ P) a := by
  let F := fun b x => D b P x * φ x
  let J := fun b x => -((gs b x : ℂ) * P x * φ x)
  have hi (b : ℝ) (hb : 0 < b) : Integrable (F b) :=
    (memD hb hp).integrable_mul (φ.memLp 2 volume)
  have hj (b : ℝ) (hb : 0 < b) : Integrable (J b) :=
    ((damp hb hp).integrable_mul (φ.memLp 2 volume)).neg
  rw [G_eq ha φ hp, ← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := J) (Ioi_mem_nhds (half_lt_self ha))
    (eventually_gt_nhds ha |>.mono fun b hb => (hi b hb).1)
    (hi a ha) (hj a ha).1 ?_ (hj _ (half_pos ha)).norm ?_).2
  · refine .of_forall fun x b hb => ?_
    simp only [J, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, gs,
      abs_of_pos (Real.exp_pos _)]
    gcongr
    exact le_of_lt hb
  · filter_upwards [show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    intro b _
    have h := (((((hasDerivAt_id' b).neg.mul_const ‖x‖).exp.ofReal_comp.div_const
      (R x)).mul_const (P x)).mul_const (φ x))
    change HasDerivAt (fun t => (Real.exp (-t*‖x‖) : ℂ) / R x * P x * φ x) _ b
    convert h using 1
    simp only [J, gs, R, Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    have hn : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
    field_simp

theorem dG (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (hp : P ∈ slow) :
    HasDerivAt (fun b => ∫ x, (gs b x : ℂ) * P x * φ x) (-G ha φ (R*P)) a := by
  refine (dbr ha φ (slow_mul slow_R hp)).congr_of_eventuallyEq (.of_forall fun b => ?_)
  refine integral_congr_ae ?_
  filter_upwards [D_R b P] with x hx
  rw [hx]

theorem base_grad (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (i : Fin 3) :
    G ha (∂_{eb i} φ) 1 = a * br ha φ (X i) := by
  rw [G_one, integral_gs_mul_lineDeriv ha.le, br_eq ha φ (slow_X i), ← integral_const_mul]
  congr 1
  funext x
  simp only [D, X, R, gsD, EuclideanSpace.inner_basisFun_real]
  push_cast; ring

theorem base_lap (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) :
    G ha (Δ φ) 1 = (a : ℂ)^2 * G ha φ 1 - 2*a * br ha φ 1 := by
  have h := integral_gs_zmul_laplacian ha.le Complex.I_sq 0 φ
  simpa only [zmul_apply, pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one,
    G_one, br_one] using h

theorem rad_grad (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (i : Fin 3) :
    G ha (∂_{eb i} φ) R = a * br ha φ (X i * R) - br ha φ (X i) := by
  have h := (hasDerivAt_id' a).ofReal_comp.mul (dbr ha φ (slow_X i))
  have hd := (dG ha (∂_{eb i} φ) Term.one.slow_mem).unique
    (h.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds ha] with b hb
      simpa only [G_one, br_eq hb φ (slow_X i), Pi.one_apply, mul_one, Pi.mul_apply]
        using base_grad hb φ i))
  rw [mul_one, Complex.ofReal_one, one_mul] at hd
  rw [mul_comm (X i), br_eq ha φ (slow_X i)]
  change _ = _ * G ha φ (X i) - _
  linear_combination -hd

theorem rad_lap (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) :
    G ha (Δ φ) R = (a : ℂ)^2 * G ha φ R - 4*a * br ha φ R + 2 * br ha φ 1 := by
  have t := (hasDerivAt_id' a).ofReal_comp
  have h := ((t.pow 2).mul (dG ha φ Term.one.slow_mem)).sub
    ((t.const_mul 2).mul (dbr ha φ Term.one.slow_mem))
  have hd := (dG ha (Δ φ) Term.one.slow_mem).unique
    (h.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds ha] with b hb
      simpa only [G_one, br_eq hb φ Term.one.slow_mem, Pi.one_apply, mul_one, Pi.pow_apply,
        Pi.mul_apply, Pi.sub_apply]
        using base_lap hb φ))
  have e : br ha φ R = G ha φ 1 := by change _ = br ha φ (R*1); rw [mul_one]
  simp only [mul_one, Complex.ofReal_one, Nat.cast_ofNat, G_one, Pi.one_apply, Pi.pow_apply] at hd
  rw [e, G_one, br_eq ha φ Term.one.slow_mem]
  linear_combination -hd

end
end ISM.Hydrogen.Coulomb
