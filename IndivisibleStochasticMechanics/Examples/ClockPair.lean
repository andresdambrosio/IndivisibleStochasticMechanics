/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.WalkClock
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Reading one monitored clock at another's ticks

Chapter 20. Independent copies of the monitored four-site walk, with two external
steps per block. Both counters advance before sampling. This project applies the
random-sum generating function to a record-only calibration and an ambiguous link.
-/

@[expose] public section

namespace ISM.ClockPair
open WalkClock WalkSource

noncomputable section

/-- Probability generating function of B's increment over one block. -/
def block (b z : ℝ) := 1 - b + b*z

/-- Geometric waiting transform, including the successful block. -/
def waitPGF (p x : ℝ) := p*x / (1 - (1-p)*x)

/-- PGF at the kth A tick under independent successive waiting intervals.
Here p and b are retention probabilities divided by two. -/
def reading (p b : ℝ) (k : ℕ) (z : ℝ) := waitPGF p (block b z) ^ k

private theorem gap {p x : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hx : x ≤ 1) :
    0 < 1 - (1-p)*x := by nlinarith

/-- Sum over the first recorded tick of A. Its arrival mass is the drop in
silence. Independence supplies the product with the fixed-duration B law. -/
theorem stopped (ra rb : Bool) {p b z : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasSum (fun n : ℕ =>
      (counter ra (2*p) 0 (pulse 4) 0 n - counter ra (2*p) 0 (pulse 4) 0 (n+1)) *
        counter rb (2*b) z (pulse 4) 0 (n+1)) (reading p b 1 z) := by
  have h₀ : 0 ≤ block b z := by unfold block; nlinarith
  have h₁ : block b z ≤ 1 := by unfold block; nlinarith
  have h := hasSum_geometric_of_lt_one (mul_nonneg (by linarith : 0 ≤ 1-p) h₀)
    (show (1-p)*block b z < 1 by nlinarith)
  convert h.mul_left (p * block b z) using 1
  · funext n
    rw [silent, silent, count_law rb (2*b) z initial]
    simp only [block, mul_pow, pow_succ, pow_zero]
    ring_nf
  · simp [reading, waitPGF, div_eq_mul_inv]

theorem normalized {p : ℝ} (hp : 0 < p) (b : ℝ) (k : ℕ) :
    reading p b k 1 = 1 := by simp [reading, waitPGF, block, hp.ne']

/-- Derivative of the one-tick PGF. -/
def slope (p b z : ℝ) := p*b / (1 - (1-p)*block b z)^2

theorem derivative (p b z : ℝ) (h : 1 - (1-p)*block b z ≠ 0) :
    HasDerivAt (reading p b 1) (slope p b z) z := by
  have hb : HasDerivAt (block b) b z := by
    unfold block
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul b).const_add (1-b))
  have hd := (hb.const_mul p).div ((hb.const_mul (1-p)).const_sub 1) h
  convert hd using 1
  · funext x; simp [reading, waitPGF]
  · unfold slope; ring

theorem mean {p : ℝ} (hp : 0 < p) (b : ℝ) (k : ℕ) :
    HasDerivAt (reading p b k) (k * (b/p)) 1 := by
  have h := derivative p b 1 (by simpa [block] using hp.ne')
  convert h.pow k using 1
  · funext z; simp [reading]
  · rw [normalized hp]
    simp [slope, block]
    field_simp
    simp

theorem second {p : ℝ} (hp : 0 < p) (b : ℝ) :
    HasDerivAt (slope p b) (2*(1-p)*b^2/p^2) 1 := by
  have hb : HasDerivAt (block b) b 1 := by
    unfold block
    simpa only [mul_one] using (((hasDerivAt_id' (1 : ℝ)).const_mul b).const_add (1-b))
  have hd := ((hasDerivAt_const (1 : ℝ) (p*b))).div
    (((hb.const_mul (1-p)).const_sub 1).pow 2) (by simp [block, hp.ne'])
  convert hd using 1
  · rfl
  · simp [block]
    field_simp

/-- Variance of the increment per A tick, from the first two factorial moments. -/
def noise (p b : ℝ) := b*(1-b)/p + (1-p)*b^2/p^2

theorem variance (p b : ℝ) (hp : 0 < p) :
    2*(1-p)*b^2/p^2 + b/p - (b/p)^2 = noise p b := by
  unfold noise
  field_simp
  ring

/-- Given only the B count during m recorded A ticks, predict a fresh k-tick increment. -/
def forecast (m k : ℕ) (x : ℝ) := (k : ℝ) * x / m

/-- Mean squared prediction error. The hypotheses are the two centered second
moments and zero covariance for disjoint calibration and prediction windows. -/
theorem risk {ι : Type*} {w x y : ι → ℝ} {m k : ℕ} (hm : 0 < m) (μ v : ℝ)
    (hx : HasSum (fun i => w i * (x i - m * μ)^2) (m * v))
    (hy : HasSum (fun i => w i * (y i - k * μ)^2) (k * v))
    (hc : HasSum (fun i => w i * (x i - m * μ) * (y i - k * μ)) 0) :
    HasSum (fun i => w i * (y i - forecast m k (x i))^2)
      (v * (k + (k : ℝ)^2 / m)) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  convert (hy.add (hx.mul_left (((k : ℝ)/m)^2))).sub (hc.mul_left ((2 : ℝ)*k/m)) using 1
  · funext i
    unfold forecast
    field_simp
    ring
  · field_simp
    ring

/-- A tail bound at any fixed horizon, given the risk and the mass of the event. -/
theorem tail {ι : Type*} {w e : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {d mse prob : ℝ} (hd : 0 < d) (h : HasSum (fun i => w i * e i ^ 2) mse)
    (ht : HasSum (fun i => if d ≤ |e i| then w i else 0) prob) :
    prob ≤ mse / d^2 := by
  rw [le_div_iff₀ (by positivity)]
  refine hasSum_le (fun i => ?_) (ht.mul_right (d^2)) h
  split_ifs with hi
  · apply mul_le_mul_of_nonneg_left _ (hw i)
    simpa using pow_le_pow_left₀ hd.le hi 2
  · simpa using mul_nonneg (hw i) (sq_nonneg (e i))

/-- Additional delay per message. With probability r/p add nothing.
Otherwise add an independent geometric wait with parameter r. -/
def extra (p r x : ℝ) := r/p + (1-r/p)*waitPGF r x

/-- A growing delay makes the whole arrival sequence look like slower emissions.
The transform variable x can also be the single-block PGF of B. -/
theorem mimic {p r x : ℝ} (hr : 0 < r) (hrp : r ≤ p) (hp : p ≤ 1)
    (hx : x ≤ 1) (k : ℕ) :
    (waitPGF p x * extra p r x)^k = waitPGF r x ^ k := by
  have h := hr.trans_le hrp
  have a := (gap h hp hx).ne'
  have b := (gap hr (hrp.trans hp) hx).ne'
  congr 1
  unfold extra waitPGF
  rw [div_mul_eq_mul_div, div_eq_div_iff a b]
  rw [mul_assoc (p*x), add_mul, mul_assoc (1-r/p), div_mul_cancel₀ _ b]
  field_simp
  ring

end
end ISM.ClockPair
