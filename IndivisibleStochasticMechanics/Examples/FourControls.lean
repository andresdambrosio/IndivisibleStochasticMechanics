/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Two correlated phase kicks

Chapter 13's classical source test, inspired by Hahn (Phys. Rev. 80, 580)
and Pollock et al. (arXiv:1801.09811). Coordinates are weighted expectations
of X and Y. All identities extend algebraically outside the physical range 0 ≤ q ≤ 1.
-/

@[expose] public section

namespace ISM.FourControls

open Real
noncomputable section

/-- A fair sign persists with probability q, independently of the probe control. -/
def joint (q : ℝ) (i j : Bool) : ℝ := if i = j then q / 2 else (1 - q) / 2

theorem marginals (q : ℝ) (i : Bool) :
    joint q i true + joint q i false = 1 / 2 ∧
    joint q true i + joint q false i = 1 / 2 := by
  cases i <;> simp [joint] <;> ring

/-- First coordinate after a rotation by the second sign times a. -/
def rotateX (a : ℝ) (j : Bool) (x y : ℝ) : ℝ :=
  cos a * x - (if j then sin a else -sin a) * y

/-- Sum over second signs. Each input triple contains mass, weighted X and weighted Y. -/
def readout (a : ℝ) (p m : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 + m.1 + rotateX a true p.2.1 p.2.2 + rotateX a false m.2.1 m.2.2) / 2

/-- With unit mass only total X and sign-weighted Y enter the last step. -/
theorem compress (a : ℝ) (p m : ℝ × ℝ × ℝ) (h : p.1 + m.1 = 1) :
    readout a p m = (1 + cos a * (p.2.1 + m.2.1) - sin a * (p.2.2 - m.2.2)) / 2 := by
  unfold readout
  rw [h]
  simp [rotateX]
  ring

/-- Probe-only actions between kicks. Discard measures in the computational basis. -/
inductive Action where
  | free | echo | dephase | reset

open Action

/-- Start at +X. Apply the first kick and intervention before mixing the branches. -/
def prepare (a : ℝ) (u : Action) (i : Bool) : ℝ × ℝ :=
  let y := if i then sin a else -sin a
  match u with
  | free => (cos a, y)
  | echo => (cos a, -y)
  | dephase => (0, 0)
  | reset => (1, 0)

/-- Transfer the two weighted branches to the new sign, without normalization. -/
def branch (q a : ℝ) (u : Action) (j : Bool) : ℝ × ℝ × ℝ :=
  let p := joint q true j
  let m := joint q false j
  let v := prepare a u true
  let w := prepare a u false
  (p + m, p * v.1 + m * w.1, p * v.2 + m * w.2)

/-- Return to +X after both kicks. -/
def predict (q a : ℝ) (u : Action) : ℝ :=
  readout a (branch q a u true) (branch q a u false)

theorem laws (q a : ℝ) :
    predict q a free = 1 - q * sin a ^ 2 ∧
    predict q a echo = 1 - (1 - q) * sin a ^ 2 ∧
    predict q a dephase = 1 / 2 ∧
    predict q a reset = cos (a / 2) ^ 2 := by
  have h : cos a = 2 * cos (a / 2) ^ 2 - 1 := by
    simpa only [show 2 * (a / 2) = a by ring] using cos_two_mul (a / 2)
  simp [predict, readout, branch, prepare, joint, rotateX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [sin_sq_add_cos_sq a]
  · linarith [sin_sq_add_cos_sq a]
  · ring
  · linarith

theorem distinguish (q r a : ℝ) :
    predict q a free = predict r a free ↔ q = r ∨ sin a = 0 := by
  rw [(laws q a).1, (laws r a).1, sub_right_inj, ← sub_eq_zero, ← sub_mul]
  simp [sub_eq_zero]

/-- Same unconditional probe, but the correlation with the incoming sign varies. -/
theorem hidden (q a : ℝ) :
    let p := branch q a free true
    let m := branch q a free false
    p.2.1 + m.2.1 = cos a ∧ p.2.2 + m.2.2 = 0 ∧
      p.2.2 - m.2.2 = (2 * q - 1) * sin a := by
  simp [branch, prepare, joint]
  constructor
  · ring
  · ring

private theorem weightedError (q r a b : ℝ) (hr : |r| ≤ 1) :
    |q * sin a ^ 2 - r * sin b ^ 2| ≤ |q - r| + |a - b| := by
  have hs : |sin a ^ 2 - sin b ^ 2| ≤ |a - b| := by
    have h := abs_cos_sub_cos_le (2 * b) (2 * a)
    rw [cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub, ← mul_sub, abs_mul, abs_sub_comm b a] at h
    rw [show 1 - 2 * sin b ^ 2 - (1 - 2 * sin a ^ 2) =
      2 * (sin a ^ 2 - sin b ^ 2) by ring, abs_mul] at h
    norm_num at h
    linarith
  rw [show q * sin a ^ 2 - r * sin b ^ 2 =
    (q - r) * sin a ^ 2 + r * (sin a ^ 2 - sin b ^ 2) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg (sin a))]
    exact mul_le_of_le_one_right (abs_nonneg _) (by
      nlinarith [sin_sq_add_cos_sq a, sq_nonneg (cos a)])
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hs

/-- Uniform absolute calibration error, angles in radians. -/
theorem stability (q r a b : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (u : Action) :
    |predict q a u - predict r b u| ≤ |q - r| + |a - b| := by
  obtain ⟨f, e, d, t⟩ := laws q a
  obtain ⟨g, k, l, v⟩ := laws r b
  cases u with
  | free =>
    rw [f, g, sub_sub_sub_cancel_left, abs_sub_comm]
    exact weightedError q r a b (by rwa [abs_of_nonneg hr])
  | echo =>
    rw [e, k, sub_sub_sub_cancel_left, abs_sub_comm]
    have h := weightedError (1 - q) (1 - r) a b (by rw [abs_le]; constructor <;> linarith)
    rwa [sub_sub_sub_cancel_left, abs_sub_comm r q] at h
  | dephase => rw [d, l, sub_self, abs_zero]; positivity
  | reset =>
    have half (x : ℝ) : cos (x / 2) ^ 2 = (1 + cos x) / 2 := by
      have h := cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      linarith
    rw [t, v, half, half, ← sub_div, add_sub_add_left_eq_sub, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_cos_sub_cos_le a b, abs_nonneg (q - r), abs_nonneg (a - b)]

end
end ISM.FourControls
