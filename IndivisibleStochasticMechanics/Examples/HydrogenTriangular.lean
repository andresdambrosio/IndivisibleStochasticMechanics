/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.HydrogenWeights

/-!
# Solving the Coulomb equation by degree

In the weak equation (T + a²/2) exp(-ar) P = exp(-ar) Q/r, the top degree
of Q is a(n+1) times the degree n part of P. The product rule on Schwartz tests
gives the lower terms. Since the lower diagonal entries are different, correct
each leading form to obtain a solution. See chapter 16, section 5.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped SchwartzMap Laplacian LineDeriv
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace ISM.Hydrogen.Coulomb
noncomputable section


variable {n : ℕ} {P Q : Fun3} {a : ℝ}

def coord (i : Fin 3) : ℝ³ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

def times (i : Fin 3) (φ : 𝓢(ℝ³, ℂ)) := SchwartzMap.smulLeftCLM ℂ (coord i) φ

theorem times_eq (i : Fin 3) (φ : 𝓢(ℝ³, ℂ)) (x : ℝ³) :
    times i φ x = X i x * φ x := by
  rw [times, SchwartzMap.smulLeftCLM_apply_apply (coord i).hasTemperateGrowth]
  rfl

theorem times_grad (i j : Fin 3) (φ : 𝓢(ℝ³, ℂ)) :
    ∂_{eb j} (times i φ) = times i (∂_{eb j} φ) + X i (eb j) • φ := by
  ext x
  have h := ((coord i).hasFDerivAt (x := x)).mul φ.differentiableAt.hasFDerivAt
  rw [show (⇑(coord i) * ⇑φ) = times i φ from
    funext fun y => (times_eq i φ y).symm] at h
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h.fderiv]
  simp only [add_apply, smul_apply, times_eq, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    smul_eq_mul]
  change X i x * _ + φ x * X i (eb j) = _
  ring

theorem times_lap (i : Fin 3) (φ : 𝓢(ℝ³, ℂ)) :
    Δ (times i φ) = times i (Δ φ) + (2 : ℂ) • ∂_{eb i} φ := by
  ext x
  simp only [SchwartzMap.laplacian_eq_sum eb, times_grad, LineDeriv.lineDerivOp_add,
    LineDeriv.lineDerivOp_smul, add_apply, smul_apply, times_eq, smul_eq_mul,
    Fin.sum_univ_three]
  fin_cases i <;> simp [X] <;> ring

theorem br_times (ha : 0 < a) (i : Fin 3) (φ : 𝓢(ℝ³, ℂ)) (hp : P ∈ slow) :
    br ha (times i φ) P = br ha φ (X i * P) := by
  rw [br_eq ha _ hp, br_eq ha φ (slow_mul (slow_X i) hp)]
  congr 1; funext x; simp only [D, Pi.mul_apply, times_eq]; ring

theorem G_times (ha : 0 < a) (i : Fin 3) (φ : 𝓢(ℝ³, ℂ)) (hp : P ∈ slow) :
    G ha (times i φ) P = G ha φ (X i * P) := by
  change br ha (times i φ) (R*P) = br ha φ (R*(X i*P))
  rw [br_times ha i φ (slow_mul slow_R hp), mul_left_comm]

theorem G_lin (ha : 0 < a) (φ ψ : 𝓢(ℝ³, ℂ)) (c : ℂ) (hp : P ∈ slow) :
    G ha (φ + c • ψ) P = G ha φ P + c * G ha ψ P := by
  have hi (χ : 𝓢(ℝ³, ℂ)) : Integrable (fun x => (gs a x : ℂ) * P x * χ x) :=
    (damp ha hp).integrable_mul (χ.memLp 2 volume)
  rw [G_eq ha _ hp, G_eq ha _ hp, G_eq ha _ hp, ← integral_const_mul,
    ← integral_add (hi φ) ((hi ψ).const_mul c)]
  congr 1; funext x; simp only [add_apply, smul_apply, smul_eq_mul]; ring

theorem grad (ha : 0 < a) (h : Term n P) (i : Fin 3) :
    ∃ Q ∈ layer n, ∀ φ : 𝓢(ℝ³, ℂ), G ha (∂_{eb i} φ) P =
      a * br ha φ (X i * P) - br ha φ Q := by
  induction h with
  | one => exact ⟨0, zero_mem _, fun φ => by rw [base_grad, mul_one, map_zero, sub_zero]⟩
  | rad => exact ⟨_, (Term.next i .one).mem, fun φ => by simpa using rad_grad ha φ i⟩
  | @next n p j hp ih =>
    obtain ⟨q, hq, e⟩ := ih
    refine ⟨X j * q + X j (eb i) • (R*p), add_mem (layer_x _ hq)
      (Submodule.smul_mem _ _ (layer_r hp.mem)), fun φ => ?_⟩
    have he := e (times j φ)
    rw [times_grad, G_lin ha _ _ _ hp.slow_mem, G_times ha _ _ hp.slow_mem,
      br_times ha _ _ (slow_mul (slow_X i) hp.slow_mem), br_times ha _ _ (small n hq),
      mul_left_comm (X j) (X i)] at he
    rw [map_add, map_smul, smul_eq_mul, show br ha φ (R*p) = G ha φ p from rfl]
    linear_combination he

theorem low_x (i : Fin 3) (hp : P ∈ low n) : X i * P ∈ low (n+1) := by
  suffices low n ≤ (low (n+1)).comap (LinearMap.mulLeft ℂ (X i)) from this hp
  exact iSup₂_le fun k hk _ h => below (Nat.succ_lt_succ hk) (layer_x i h)

/-- Test the free operator shifted by a²/2 against the damped form. -/
def L (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) : Fun3 →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • ((a : ℂ)^2 • G ha φ - G ha (Δ φ))

theorem L_eq (ha : 0 < a) (φ : 𝓢(ℝ³, ℂ)) (p : Fun3) :
    L ha φ p = (2 : ℂ)⁻¹ * ((a : ℂ)^2 * G ha φ p - G ha (Δ φ) p) := rfl

theorem triangular (ha : 0 < a) (h : Term n P) :
    ∃ Q ∈ low n, ∀ φ, L ha φ P = a * (n+1 : ℂ) * br ha φ P + br ha φ Q := by
  induction h with
  | one =>
    refine ⟨0, zero_mem _, fun φ => ?_⟩
    rw [L_eq, base_lap, map_zero, Nat.cast_zero]; ring
  | rad =>
    refine ⟨-1, neg_mem (below (by decide : 0 < 1) Term.one.mem), fun φ => ?_⟩
    rw [L_eq, rad_lap, map_neg, Nat.cast_one]; ring
  | @next n p i hp ih =>
    obtain ⟨q,hq,e⟩ := ih
    obtain ⟨s,hs,g⟩ := grad ha hp i
    refine ⟨X i*q - s, sub_mem (low_x _ hq) (below (Nat.lt_succ_self _) hs), fun φ => ?_⟩
    have he := e (times i φ)
    rw [L_eq, times_lap, G_lin ha _ _ _ hp.slow_mem, G_times ha _ _ hp.slow_mem,
      G_times ha _ _ hp.slow_mem, br_times ha _ _ hp.slow_mem,
      br_times ha _ _ (small_low _ hq), g] at he
    rw [L_eq, map_sub, Nat.cast_succ]
    linear_combination he

def reachable (ha : 0 < a) (n : ℕ) : Submodule ℂ Fun3 where
  carrier := {q | ∃ p ∈ low n, ∀ φ, L ha φ p - a * (n+1 : ℂ) * br ha φ p = br ha φ q}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,e⟩ ⟨q,hq,g⟩
    refine ⟨_, add_mem hp hq, fun φ => ?_⟩
    simp only [map_add]
    linear_combination e φ + g φ
  smul_mem' := by
    rintro c _ ⟨p,hp,e⟩
    refine ⟨_, (low n).smul_mem c hp, fun φ => ?_⟩
    simp only [map_smul, smul_eq_mul]
    linear_combination c * e φ

theorem solve (ha : 0 < a) (n : ℕ) : low n ≤ reachable ha n := by
  refine iSup₂_le fun k hk => ?_
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine Submodule.span_le.mpr fun p hp => ?_
    obtain ⟨q,hq,e⟩ := triangular ha hp
    have hle : low k ≤ reachable ha n :=
      iSup₂_le fun j hj => ih j hj (hj.trans hk)
    let c : ℂ := a * (k+1 : ℂ) - a * (n+1 : ℂ)
    have hc : c ≠ 0 := by
      unfold c
      rw [← mul_sub, add_sub_add_right_eq_sub]
      exact mul_ne_zero (by exact_mod_cast ha.ne') (sub_ne_zero.mpr (by exact_mod_cast hk.ne))
    have h : c • p + q ∈ reachable ha n := by
      refine ⟨p, below hk (Term.mem hp), fun φ => ?_⟩
      rw [map_add, map_smul, smul_eq_mul, e]
      unfold c; ring
    apply (Submodule.smul_mem_iff _ hc).mp
    simpa only [add_sub_cancel_right] using sub_mem h (hle hq)

theorem corrected (ha : 0 < a) (hp : P ∈ layer n) :
    ∃ q ∈ low n, ∀ φ, L ha φ (P - q) = a * (n+1 : ℂ) * br ha φ (P - q) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨s,hs,e⟩ := triangular ha hp
    obtain ⟨q,hq,g⟩ := solve ha n hs
    refine ⟨q,hq, fun φ => ?_⟩
    simp only [map_sub]
    linear_combination e φ - g φ
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add p s _ _ h g =>
    obtain ⟨q,hq,e⟩ := h
    obtain ⟨t,ht,f⟩ := g
    refine ⟨_,add_mem hq ht, fun φ => ?_⟩
    rw [add_sub_add_comm, map_add, map_add, e, f, ← mul_add]
  | smul c p _ h =>
    obtain ⟨q,hq,e⟩ := h
    refine ⟨_,(low n).smul_mem c hq, fun φ => ?_⟩
    rw [← smul_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, e, mul_left_comm]

/-- Correct each leading form by lower degrees to solve the weak equation exactly. -/
theorem lift_exists (ha : 0 < a) (n : ℕ) :
    ∃ T : layer n →ₗ[ℂ] Fun3, (∀ p, p.val - T p ∈ low n) ∧
      ∀ p φ, L ha φ (T p) = a * (n+1 : ℂ) * br ha φ (T p) := by
  let := (layer_dim n).1
  let b := Module.finBasis ℂ (layer n)
  choose q hq e using fun i => corrected ha (b i).property
  let T := b.constr ℂ (fun i => (b i).val - q i)
  have eq (i) : T (b i) = (b i).val - q i := b.constr_basis ℂ _ i
  refine ⟨T, fun p => ?_, fun p φ => ?_⟩
  · change (layer n).subtype p - T p ∈ _
    rw [← b.sum_repr p, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, map_smul, ← smul_sub, eq, Submodule.subtype_apply, sub_sub_cancel]
    exact (low n).smul_mem _ (hq i)
  · rw [← b.sum_repr p, map_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, map_smul, eq, e, smul_eq_mul, smul_eq_mul, mul_left_comm]

end
end ISM.Hydrogen.Coulomb
