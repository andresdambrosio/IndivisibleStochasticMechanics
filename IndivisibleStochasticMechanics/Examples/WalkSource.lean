/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.IntegerBell

/-!
# Preparing a CHSH experiment by transport on a ring

An application of the integer Hadamard walk (Nayak and Vishwanath, quant-ph/0010117)
to the signed-array composition law of chapter 19. Site is a spectator label in the
joint readout. We sum squared entries over all sites, with no conditioning. The
walk prepares the source before the settings are chosen.
-/

@[expose] public section

namespace ISM.WalkSource
open IntegerBell IntegerWalk

variable {N : ℕ} [NeZero N]

/-- One occupied channel, at the origin. -/
def pulse (N : ℕ) : RingState N := fun z => if z = 0 then (1,0) else (0,0)

/-- Preparation after t simultaneous mix-and-shift steps. -/
def walk (N t : ℕ) : RingState N := step^[t] (pulse N)

theorem pulse_weight (N : ℕ) [NeZero N] : ∑ z, weight (pulse N) z = 1 := by
  rw [Finset.sum_eq_single 0]
  · norm_num [pulse, weight]
  · intro z _ hz; simp [pulse, weight, hz]
  · simp

theorem budget (N t : ℕ) [NeZero N] : ∑ z, weight (walk N t) z = 2^t := by
  rw [walk, IntegerWalk.total, pulse_weight, mul_one]

theorem channel_bound (t : ℕ) (z : ZMod N) :
    (walk N t z).1^2 + (walk N t z).2^2 ≤ 2^t := by
  change weight (walk N t) z ≤ _
  rw [← budget N t]
  exact Finset.single_le_sum (f := weight (walk N t))
    (fun i _ => by unfold weight; positivity) (Finset.mem_univ z)

/-- At every site couple a fresh split port with the local two-channel input. -/
def block (u : ℤ × ℤ) : Pair :=
  couple (fun i j => mix 1 ![1,0] i * ![u.1,u.2] j)

theorem block_eq (u : ℤ × ℤ) : block u = source u.1 u.2 := by
  have he : mix 1 ![1,0] = ![1,1] := by funext i; fin_cases i <;> norm_num [mix]
  rw [block, he, prepare]

/-- Squared integer contribution of a site to a pair of records. -/
def count (u : ℤ × ℤ) (x y : Port) (ij : Port × Port) : ℤ :=
  (right y (left x (block u)) ij.1 ij.2)^2

noncomputable section

/-- All sites have the same denominator, including sites with zero weight. -/
def joint (N t : ℕ) [NeZero N] (x y : Port) (z : ZMod N) (ij : Port × Port) : ℝ :=
  (count (walk N t z) x y ij : ℝ) / (gain y * (gain x * (2 * 2^t)))

/-- Ignore the site by addition of probabilities, keeping every trial. -/
def read (N t : ℕ) [NeZero N] (x y : Port) (ij : Port × Port) : ℝ :=
  ∑ z, joint N t x y z ij

theorem split_site (t : ℕ) (x y : Port) (z : ZMod N) (ij : Port × Port) :
    joint N t x y z ij =
      detector (walk N t) z * prob (block (walk N t z)) x y ij := by
  unfold joint count detector prob
  rw [budget, block_eq, source_total]
  simp only [weight, Int.cast_pow, Int.cast_add, Int.cast_ofNat]
  let u := walk N t z
  have hx := gain_pos x
  have hy := gain_pos y
  by_cases h : (u.1 : ℝ)^2 + (u.2 : ℝ)^2 = 0
  · have h1 : u.1 = 0 := by
      exact_mod_cast (show (u.1 : ℝ) = 0 by nlinarith [sq_nonneg (u.2 : ℝ)])
    have h2 : u.2 = 0 := by
      exact_mod_cast (show (u.2 : ℝ) = 0 by nlinarith [sq_nonneg (u.1 : ℝ)])
    have e : source u.1 u.2 = fun _ _ => 0 := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [source, h1, h2]
    rw [e, h]
    simp [left, right, mix]
  · field_simp
    rw [mul_div_cancel_right₀ _ h]

theorem site_law (t : ℕ) (x y : Port) (z : ZMod N) :
    ∑ ij, joint N t x y z ij = detector (walk N t) z := by
  simp only [split_site, ← Finset.mul_sum]
  by_cases hz : weight (walk N t) z = 0
  · simp [detector, hz]
  have hp : 0 < IntegerBell.total (block (walk N t z)) := by
    rw [block_eq, source_total]
    apply mul_pos (by norm_num)
    exact_mod_cast (show 0 < weight (walk N t) z from
      lt_of_le_of_ne (by unfold weight; positivity) (Ne.symm hz))
  rw [(IntegerBell.law hp x y).sum_eq_one, mul_one]

theorem law (N t : ℕ) [NeZero N] (x y : Port) : IsProbDist (read N t x y) := by
  have h := IntegerWalk.law (pulse N) (by rw [pulse_weight]; norm_num) t
  constructor
  · intro ij
    have hx := gain_pos x
    have hy := gain_pos y
    refine Finset.sum_nonneg fun z _ => ?_
    unfold joint count
    push_cast
    positivity
  · unfold read
    rw [Finset.sum_comm]
    simp_rw [site_law]
    exact h.sum_eq_one

/-- Exact site states after three ticks from a single occupied port. -/
theorem three_steps :
    walk 3 3 0 = (1,1) ∧ walk 3 3 1 = (2,1) ∧ walk 3 3 2 = (-1,0) := by
  decide

/-- No signalling for all times and ring sizes, including empty sites. -/
theorem uniform (N t : ℕ) [NeZero N] (x y i : Port) :
    (∑ j, read N t x y (i,j)) = 1/2 ∧ (∑ j, read N t x y (j,i)) = 1/2 := by
  have h (z : ZMod N) :
      (∑ j, joint N t x y z (i,j)) = detector (walk N t) z * (1/2) ∧
      (∑ j, joint N t x y z (j,i)) = detector (walk N t) z * (1/2) := by
    simp only [split_site, block_eq, ← Finset.mul_sum]
    by_cases hz : weight (walk N t) z = 0
    · simp [detector, hz]
    have hp : 0 < IntegerBell.total (source (walk N t z).1 (walk N t z).2) := by
      rw [source_total]
      apply mul_pos (by norm_num)
      exact_mod_cast (show 0 < weight (walk N t) z from
        lt_of_le_of_ne (by unfold weight; positivity) (Ne.symm hz))
    rw [(IntegerBell.uniform _ _ hp x y i).1, (IntegerBell.uniform _ _ hp x y i).2]
    exact ⟨rfl,rfl⟩
  have hd : ∑ z, detector (walk N t) z = 1 :=
    (IntegerWalk.law (pulse N) (by rw [pulse_weight]; norm_num) t).sum_eq_one
  unfold read
  constructor
  · rw [Finset.sum_comm]
    simp_rw [fun z => (h z).1, ← Finset.sum_mul, hd, one_mul]
  · rw [Finset.sum_comm]
    simp_rw [fun z => (h z).2, ← Finset.sum_mul, hd, one_mul]

/-- Signed contribution to the excess over the positive CHSH threshold. -/
def excess (u : ℤ × ℤ) : ℤ := u.2 * (u.1 - u.2)

theorem site_score (t : ℕ) (z : ZMod N) :
    chsh (corr (fun x y => joint N t x y z)) =
      (2 * (weight (walk N t) z : ℝ) + 4 * excess (walk N t z)) / 2^t := by
  simp [chsh, corr, joint, count, block_eq, source, left, right, mix, gain, weight, excess,
    div_mul_eq_div_div]
  ring

theorem score (N t : ℕ) [NeZero N] :
    chsh (corr (read N t)) = 2 + 4 * (↑(∑ z, excess (walk N t z)) : ℝ) / 2^t := by
  have he : chsh (corr (read N t)) =
      ∑ z, chsh (corr (fun x y => joint N t x y z)) := by
    simp only [chsh, corr, read, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he]
  simp_rw [site_score]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Int.cast_sum, budget, Int.cast_pow, Int.cast_ofNat, Int.cast_sum, add_div,
    mul_div_cancel_right₀ _ (by positivity)]

/-- Positive CHSH violation in the specified orientation. -/
theorem violation_iff (N t : ℕ) [NeZero N] :
    2 < chsh (corr (read N t)) ↔ 0 < ∑ z, excess (walk N t z) := by
  rw [score, lt_add_iff_pos_right, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by norm_num), Int.cast_pos]

/-- Scores are from independent trials, each stopped at the stated time. -/
theorem evolution :
    chsh (corr (read 3 0)) = 2 ∧ chsh (corr (read 3 1)) = 0 ∧
    chsh (corr (read 3 2)) = 1 ∧ chsh (corr (read 3 3)) = 5/2 := by
  simp only [score,
    show ∑ z, excess (walk 3 0 z) = 0 by decide,
    show ∑ z, excess (walk 3 1 z) = -1 by decide,
    show ∑ z, excess (walk 3 2 z) = -1 by decide,
    show ∑ z, excess (walk 3 3 z) = 1 by decide]
  norm_num

/-- All sixteen raw integer weights, before division by 16, 32 or 64. -/
theorem counts (x y i j : Port) :
    ∑ z, count (walk 3 3 z) x y (i,j) =
      if x = 0 ∧ y = 0 then (if i = j then 6 else 2)
      else if x = 1 ∧ y = 1 then (if i = j then 8 else 24)
      else (if i = j then 14 else 2) := by
  fin_cases x <;> fin_cases y <;> fin_cases i <;> fin_cases j <;> decide

/-- The unconditional port law at the first violation. -/
theorem tables (x y i j : Port) :
    read 3 3 x y (i,j) =
      if x = 0 ∧ y = 0 then (if i = j then 3/8 else 1/8)
      else if x = 1 ∧ y = 1 then (if i = j then 1/8 else 3/8)
      else (if i = j then 7/16 else 1/16) := by
  unfold read joint
  rw [← Finset.sum_div, ← Int.cast_sum, counts]
  fin_cases x <;> fin_cases y <;> by_cases h : i = j <;> norm_num [gain, h]

/-- The unconditional correlations rule out a common finite local hidden law. -/
theorem no_local {Λ : Type*} [Fintype Λ] (L : LHVModel Λ) :
    L.corr ≠ corr (read 3 3) := by
  intro h
  have hb := L.abs_chsh_corr_le_two
  rw [h, evolution.2.2.2] at hb
  norm_num at hb

/-- The unobserved site produces a setting-independent mixture of CHSH scores. -/
theorem average (N t : ℕ) [NeZero N] :
    chsh (corr (read N t)) = ∑ z, detector (walk N t) z *
      chsh (corr (prob (source (walk N t z).1 (walk N t z).2))) := by
  simp only [chsh, corr, read, split_site, block_eq, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem bounded (N t : ℕ) [NeZero N] {b : ℝ}
    (h : ∀ z, |chsh (corr (prob (source (walk N t z).1 (walk N t z).2)))| ≤ b) :
    |chsh (corr (read N t))| ≤ b := by
  have hd : IsProbDist (detector (walk N t)) :=
    IntegerWalk.law (pulse N) (by rw [pulse_weight]; norm_num) t
  rw [average]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, detector (walk N t) z * b := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul, abs_of_nonneg (hd.nonneg z)]
      exact mul_le_mul_of_nonneg_left (h z) (hd.nonneg z)
    _ = b := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]

theorem tsirelson (N t : ℕ) [NeZero N] : |chsh (corr (read N t))| ≤ 2 * Real.sqrt 2 := by
  apply bounded
  intro z
  let u := walk N t z
  by_cases h : (u.1 : ℝ)^2 + (u.2 : ℝ)^2 = 0
  · rw [source_score, h, div_zero, abs_zero]
    positivity
  · apply (IntegerBell.strict _).le
    rw [source_total]
    exact mul_pos (by norm_num) (lt_of_le_of_ne (by positivity) (Ne.symm h))

/-- Single occupied channel or equal magnitudes. Each such source obeys the
classical bound for these two controls, by IntegerBell.restricted. -/
def simple (u : ℤ × ℤ) : Prop :=
  u.1 = 0 ∨ u.2 = 0 ∨ u.1 = u.2 ∨ u.1 = -u.2

theorem simple_mix (a b : ℤ) (h : simple (a,b)) : simple (a+b,a-b) := by
  simp only [simple] at *
  omega

/-- On one or two sites the two predecessors always coincide. -/
theorem small_ring (hN : N ≤ 2) (t : ℕ) (z : ZMod N) : simple (walk N t z) := by
  have h2 : (2 : ZMod N) = 0 := by
    have hn := NeZero.ne N
    interval_cases N <;> first | contradiction | decide
  induction t generalizing z with
  | zero => simp [walk, pulse, simple]; split <;> simp
  | succ t ih =>
    have he : z + 1 = z - 1 := by
      rw [show z + 1 = z - 1 + 2 by ring, h2, add_zero]
    rw [walk, Function.iterate_succ_apply', step, he]
    exact simple_mix _ _ (ih (z-1))

omit [NeZero N] in
/-- For any ring size, before the third tick no site has unequal nonzero magnitudes. -/
theorem early {t : ℕ} (ht : t < 3) (z : ZMod N) : simple (walk N t z) := by
  have h : z - 1 - 1 = 0 → z = 0 → z + 1 + 1 = 0 := by
    intro he hz
    subst z
    linear_combination -he
  interval_cases t <;>
    simp only [walk, Function.iterate_succ_apply', Function.iterate_zero_apply, step, pulse,
      sub_add_cancel, simple] <;>
    split_ifs <;> norm_num <;> grind

/-- Necessity for the specified pulse, transport, coupling and fixed CHSH expression. -/
theorem minimal (N t : ℕ) [NeZero N] (h : 2 < |chsh (corr (read N t))|) :
    3 ≤ N ∧ 3 ≤ t := by
  by_contra! hn
  apply (not_le.mpr h)
  apply bounded
  intro z
  apply restricted
  by_cases hN : N ≤ 2
  · exact small_ring hN t z
  · exact early (hn (by omega)) z

/-- Three sites and three steps attain the minimum simultaneously. -/
theorem first_violation : 2 < |chsh (corr (read 3 3))| ∧
    ∀ (N t : ℕ) [NeZero N], 2 < |chsh (corr (read N t))| → 3 ≤ N ∧ 3 ≤ t := by
  refine ⟨?_, fun N t _ => minimal N t⟩
  rw [evolution.2.2.2]
  norm_num

end
end ISM.WalkSource
