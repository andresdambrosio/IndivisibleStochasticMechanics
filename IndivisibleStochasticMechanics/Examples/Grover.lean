/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.UnitaryProcess
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Grover search (quant-ph/9605043)

Use real amplitudes in units of the initial amplitude 1/√N. On the two
classes of strings the mean is weighted by the marked fraction p.
-/

@[expose] public section

namespace ISM.Grover
open Real

noncomputable def roundStep (p : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let μ := -p * v.1 + (1 - p) * v.2
  (2 * μ + v.1, 2 * μ - v.2)

noncomputable def ray (θ α : ℝ) : ℝ × ℝ := (sin α / sin θ, cos α / cos θ)

theorem rotation (θ α : ℝ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    roundStep (sin θ ^ 2) (ray θ α) = ray θ (α + 2 * θ) := by
  have h : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  ext <;> simp only [roundStep, ray, h, sin_add, cos_add, sin_two_mul, cos_two_mul] <;>
    field_simp <;> ring_nf
  grind [sin_sq_add_cos_sq]

theorem iterate (θ : ℝ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (k : ℕ) :
    (roundStep (sin θ ^ 2))^[k] (1, 1) = ray θ ((2 * k + 1) * θ) := by
  induction k with
  | zero => simp [ray, hs, hc]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rotation θ _ hs hc]
    push_cast
    congr 1
    ring

theorem success {p θ : ℝ} (hp : 0 < p) (hl : p < 1) (ht : sin θ ^ 2 = p) (k : ℕ) :
    p * ((roundStep p)^[k] (1, 1)).1 ^ 2 = sin ((2 * k + 1) * θ) ^ 2 := by
  subst p
  have hs : sin θ ≠ 0 := by intro h; simp [h] at hp
  have hc : cos θ ≠ 0 := by
    intro h
    nlinarith [sin_sq_add_cos_sq θ]
  rw [iterate θ hs hc]
  simp only [ray]
  field_simp

noncomputable def queries (θ : ℝ) : ℕ := ⌊π / (4 * θ)⌋₊

theorem cost {θ N : ℝ} (ht : 0 < θ) (hn : 0 < N) (hs : sin θ = 1 / √N) :
    (queries θ : ℝ) ≤ π / 4 * √N := by
  refine (Nat.floor_le (by positivity : 0 ≤ π / (4 * θ))).trans ?_
  have h := sin_le ht.le
  rw [hs, div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]

theorem near_peak {θ : ℝ} (ht : 0 < θ) (hb : θ ≤ π / 2) :
    1 - sin θ ^ 2 ≤ sin ((2 * (queries θ : ℝ) + 1) * θ) ^ 2 := by
  let d := (2 * (queries θ : ℝ) + 1) * θ - π / 2
  have lo : (queries θ : ℝ) ≤ π / (4 * θ) := Nat.floor_le (by positivity)
  have hi : π / (4 * θ) < (queries θ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_lt_iff₀ (by positivity)] at hi
  have hd : |d| ≤ θ := abs_le.mpr (by unfold d; constructor <;> linarith)
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (by linarith : θ ≤ π) hd
  rw [cos_abs] at h
  unfold d at h
  rw [cos_sub_pi_div_two] at h
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, hb⟩)
  nlinarith [sin_sq_add_cos_sq θ]

open Matrix
variable {X : Type} [Fintype X] [DecidableEq X]

/-- One phase query followed by reflection about the uniform mean. -/
noncomputable def searchStep (S : Finset X) (v : X → ℝ) (i : X) : ℝ :=
  let w := fun x => if x ∈ S then -v x else v x
  2 * ((∑ x, w x) / Fintype.card X) - w i

noncomputable def expand (S : Finset X) (v : ℝ × ℝ) (i : X) : ℝ :=
  if i ∈ S then v.1 else v.2

theorem reduce [Nonempty X] (S : Finset X) (v : ℝ × ℝ) :
    searchStep S (expand S v) = expand S (roundStep (S.card / (Fintype.card X : ℝ)) v) := by
  have h : ∀ x, (if x ∈ S then -expand S v x else expand S v x) =
      (if x ∈ S then -v.1 - v.2 else 0) + v.2 := by
    intro x
    by_cases hx : x ∈ S <;> simp [expand, hx]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  funext i
  simp only [searchStep, h, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [show Finset.univ.filter (· ∈ S) = S by ext; simp]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, expand, roundStep]
  split <;> field_simp <;> ring

theorem marked [Nonempty X] (S : Finset X) {θ : ℝ}
    (hp : 0 < S.card / (Fintype.card X : ℝ)) (hl : S.card / (Fintype.card X : ℝ) < 1)
    (ht : sin θ ^ 2 = S.card / (Fintype.card X : ℝ)) (k : ℕ) :
    (∑ i ∈ S, ((searchStep S)^[k] (fun _ => 1) i) ^ 2 / Fintype.card X) =
      sin ((2 * k + 1) * θ) ^ 2 := by
  have h : (searchStep S)^[k] (fun _ => 1) =
      expand S ((roundStep (S.card / (Fintype.card X : ℝ)))^[k] (1, 1)) := by
    induction k with
    | zero => ext; simp [expand]
    | succ k ih => rw [Function.iterate_succ_apply', ih, reduce, Function.iterate_succ_apply']
  rw [h, ← success hp hl ht k]
  let v := (roundStep (S.card / (Fintype.card X : ℝ)))^[k] (1, 1)
  have hv : ∀ i ∈ S, expand S v i = v.1 := fun i hi => by simp [expand, hi]
  change (∑ i ∈ S, expand S v i ^ 2 / Fintype.card X) = _ * v.1 ^ 2
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => x ^ 2 / Fintype.card X)
    (hv i hi)), Finset.sum_const, nsmul_eq_mul]
  ring

/-- Recording all strings after the first query leaves a uniform mixture. -/
theorem recorded (U : unitaryGroup X ℂ) (S : Finset X) :
    (∑ i ∈ S, ∑ j, ‖U.val i j‖ ^ 2 * (1 / (Fintype.card X : ℝ))) =
      S.card / (Fintype.card X : ℝ) := by
  simp_rw [← Finset.sum_mul, unitary_row_normSq_sum U.property]
  simp [div_eq_mul_inv]

end ISM.Grover
