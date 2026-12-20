/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.FourControls
public import IndivisibleStochasticMechanics.Examples.ClockPair

/-!
# A walk register schedules two phase kicks

Chapters 13 and 20. Hahn echo (Phys. Rev. 80, 580) with independent monitored
return times (Bourgain et al., arXiv:1302.7286). The fair source changes sign
only at the first recorded tick. A separate dephasing coin precedes the control.
-/

@[expose] public section

namespace ISM.TimedProbe
open FourControls FourControls.Action WalkSource
noncomputable section

/-- Wait n+1 two-step blocks for the next recorded tick. -/
def mass (p : ℝ) (n : ℕ) := (1-p)^n * p

theorem walk_mass (resetClock : Bool) (p : ℝ) (n : ℕ) :
    WalkClock.counter resetClock (2*p) 0 (pulse 4) 0 n -
      WalkClock.counter resetClock (2*p) 0 (pulse 4) 0 (n+1) = mass p n := by
  rw [WalkClock.silent, WalkClock.silent]
  simp only [mass, pow_succ]
  ring_nf

/-- Average of the positive-sign phase factor over one geometric interval. -/
def response (p : ℝ) (u : ℂ) : ℂ := p * u / (1 - (1 - p) * u)

theorem phase_sum {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun n => (mass p n : ℂ) * u^(n+1)) (response p u) := by
  have hr : ‖(1 - (p : ℂ)) * u‖ < 1 := by
    rw [norm_mul, hu, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1-p)]
    linarith
  convert (hasSum_geometric_of_norm_lt_one hr).mul_left ((p : ℂ)*u) using 1
  · funext n
    unfold mass
    push_cast
    rw [mul_pow, pow_succ]
    ring
  · rw [response, div_eq_mul_inv]

/-- Averaging an affine readout requires just the two quadratures. -/
theorem affine {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {u : ℂ} (hu : ‖u‖ = 1)
    (f : ℂ → ℝ) (a b c : ℝ) (hf : ∀ z, f z = a + b*z.re + c*z.im) :
    HasSum (fun n => mass p n * f (u^(n+1))) (f (response p u)) := by
  have h := phase_sum hp hp' hu
  have h1 : HasSum (mass p) 1 := by
    convert (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1-p)
      (by linarith : 1-p < 1)).mul_right p using 1
    · rfl
    · simp [hp.ne']
  convert ((h1.mul_left a).add ((Complex.hasSum_re h).mul_left b)).add
    ((Complex.hasSum_im h).mul_left c) using 1
  · funext n
    rw [hf]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · rw [hf, mul_one]

/-- Two independent phase factors x,y. With probability 1-d the first tick
also dephases the probe in the Z basis immediately before the action. -/
def law (q d : ℝ) (a : Action) (x y : ℂ) : ℝ :=
  match a with
  | free => (1 + d * (x.re*y.re - (2*q-1)*x.im*y.im)) / 2
  | echo => (1 + d * (x.re*y.re + (2*q-1)*x.im*y.im)) / 2
  | dephase => 1 / 2
  | reset => (1 + y.re) / 2

/-- Run the original conditional branches with unequal angles. -/
def kicks (q r s : ℝ) (a : Action) :=
  readout s (branch q r a true) (branch q r a false)

/-- A discarded Z result before the chosen control leaves reset effective. -/
def disturbed : Action → Action
  | reset => reset
  | _ => dephase

theorem from_kicks (q d r s : ℝ) (a : Action) :
    law q d a ⟨Real.cos r, Real.sin r⟩ ⟨Real.cos s, Real.sin s⟩ =
      d * kicks q r s a + (1-d) * kicks q r s (disturbed a) := by
  cases a <;> simp [law, kicks, disturbed, readout, branch, prepare,
    FourControls.joint, rotateX] <;> ring

theorem fixed (q r : ℝ) (a : Action) :
    law q 1 a ⟨Real.cos r, Real.sin r⟩ ⟨Real.cos r, Real.sin r⟩ = predict q r a := by
  rw [from_kicks]
  simp [kicks, predict]

private theorem linear (q d : ℝ) (a : Action) (w : ℂ) (side : Bool) :
    let f := fun z => if side then law q d a z w else law q d a w z
    ∀ z : ℂ, f z = f 0 + (f 1 - f 0)*z.re + (f Complex.I - f 0)*z.im := by
  cases side <;> cases a <;> simp [law] <;> intro z <;> ring

/-- Independent waits. Sum the second wait first and then the first. -/
theorem scheduled {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {u : ℂ} (hu : ‖u‖ = 1)
    (q d : ℝ) (a : Action) :
    HasSum (fun n => mass p n * ∑' m, mass p m * law q d a (u^(n+1)) (u^(m+1)))
      (law q d a (response p u) (response p u)) := by
  have right (x : ℂ) :
      HasSum (fun m => mass p m * law q d a x (u^(m+1))) (law q d a x (response p u)) :=
    affine hp hp' hu (law q d a x) _ _ _ (linear q d a x false)
  have left := affine hp hp' hu (fun z => law q d a z (response p u)) _ _ _
    (linear q d a (response p u) true)
  exact left.congr_fun fun n => by rw [(right _).tsum_eq]

theorem echo_loss (d : ℝ) (z : ℂ) :
    1 - law 1 d echo z z = (1 - Complex.normSq z)/2 +
      (1-d)*Complex.normSq z/2 := by
  simp [law, Complex.normSq_apply]
  ring

theorem memory (q d : ℝ) (z : ℂ) :
    law q d echo z z - law q d free z z = d*(2*q-1)*z.im^2 := by
  simp [law]
  ring

/-- Repeating the same duration cancels the phase of a persistent source. -/
theorem replay (d : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    law 1 d echo (u^n) (u^n) = (1+d)/2 := by
  have h := echo_loss d (u^n)
  rw [Complex.normSq_eq_norm_sq, norm_pow, hu, one_pow] at h
  linarith

theorem contrast (p : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.normSq (response p u) = p^2 / (p^2 + 2*(1-p)*(1-u.re)) := by
  have h : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [response, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_sub,
    Complex.normSq_mul, h, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  rw [Complex.normSq_ofReal (1-p)]
  simp [Complex.normSq_ofReal, pow_two]
  congr 1
  ring

theorem strict_loss {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {u : ℂ} (hu : ‖u‖ = 1) (hx : u.re < 1) :
    law 1 1 echo (response p u) (response p u) < 1 := by
  have h := echo_loss 1 (response p u)
  rw [contrast p hu] at h
  have ha := sub_pos.mpr hp'
  have hb := sub_pos.mpr hx
  have hlt : p^2 / (p^2 + 2*(1-p)*(1-u.re)) < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  linarith

/-- With a calibrated response, precisely these degeneracies erase the sign memory. -/
theorem identify (q r d : ℝ) (z : ℂ) :
    law q d free z z = law r d free z z ↔ q = r ∨ d = 0 ∨ z.im = 0 := by
  rw [← sub_eq_zero, show law q d free z z - law r d free z z =
    -(q-r) * (d*z.im^2) by unfold law; ring]
  simp [sub_eq_zero, eq_comm]

end
end ISM.TimedProbe
