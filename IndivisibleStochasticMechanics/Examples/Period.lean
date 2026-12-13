/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import IndivisibleStochasticMechanics.Quantum.Circuit
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Period sampling (Shor, quant-ph/9508027)

The register contains a uniform progression a, a+r, ..., a+(m-1)r.
Evaluate the ideal Fourier readout before classical postprocessing.
-/

@[expose] public section

namespace ISM.Period
open Finset

noncomputable def weight (ζ : ℂ) (N a r m k : ℕ) : ℝ :=
  ‖∑ j ∈ range m, ζ ^ ((a + j * r) * k)‖ ^ 2 / ((N : ℝ) * m)

theorem progression (ζ : ℂ) (a r m k : ℕ) :
    (∑ j ∈ range m, ζ ^ ((a + j * r) * k)) =
      ζ ^ (a * k) * ∑ j ∈ range m, (ζ ^ (r * k)) ^ j := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_add]
  ring_nf

theorem peaks {ζ : ℂ} {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hz : IsPrimitiveRoot ζ (r * m)) (a k : ℕ) :
    weight ζ (r * m) a r m k = if m ∣ k then 1 / (r : ℝ) else 0 := by
  have hu : ‖ζ‖ = 1 := hz.norm'_eq_one (by positivity)
  have h : ζ ^ (r * k) = 1 ↔ m ∣ k := by
    rw [hz.pow_eq_one_iff_dvd, Nat.mul_dvd_mul_iff_left hr]
  unfold weight
  rw [progression, norm_mul, norm_pow, hu, one_pow, one_mul]
  split
  next hd =>
    rw [h.mpr hd]
    simp
    field_simp
  next hd =>
    rw [geom_sum_eq (mt h.mp hd)]
    have he : (ζ ^ (r * k)) ^ m = 1 := by
      rw [← pow_mul, hz.pow_eq_one_iff_dvd]
      exact ⟨k, by ring⟩
    simp [he]

/-- A nontrivial square root of unity modulo N yields a proper divisor. -/
theorem factor {N x : ℕ} (hn : 1 < N) (hs : N ∣ x ^ 2 - 1)
    (hm : ¬ N ∣ x - 1) (hp : ¬ N ∣ x + 1) :
    1 < Nat.gcd N (x - 1) ∧ Nat.gcd N (x - 1) < N ∧ Nat.gcd N (x - 1) ∣ N := by
  have hd := Nat.gcd_dvd_left N (x - 1)
  refine ⟨?_, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) ?_, hd⟩
  · have hne : Nat.gcd N (x - 1) ≠ 1 := by
      intro he
      apply hp
      apply (Nat.coprime_iff_gcd_eq_one.mpr he).dvd_of_dvd_mul_left
      rw [Nat.sub_mul, one_mul, mul_add, mul_one, ← sq,
        show x ^ 2 + x - (x + 1) = x ^ 2 - 1 by omega]
      exact hs
    have := Nat.gcd_pos_of_pos_left (x - 1) (by omega : 0 < N)
    omega
  · intro h
    exact hm (h ▸ Nat.gcd_dvd_right N (x - 1))

/-- A Fourier butterfly reads the low bit of the input at the outermost split. -/
theorem butterfly (ζ : ℂ) (v : ℕ → ℂ) (m k : ℕ) :
    (∑ j ∈ range (2 * m), v j * ζ ^ (j * k)) =
      (∑ j ∈ range m, v (2 * j) * (ζ ^ 2) ^ (j * k)) +
      ζ ^ k * ∑ j ∈ range m, v (2 * j + 1) * (ζ ^ 2) ^ (j * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ,
      add_mul, one_mul, pow_add, ← pow_mul, mul_assoc]
    ring

/-- Recursive evaluation with low bits removed first. Normalise once at the output. -/
noncomputable def transform : ℕ → ℂ → (ℕ → ℂ) → ℕ → ℂ
  | 0, _, v, _ => v 0
  | n + 1, z, v, k => transform n (z ^ 2) (fun j => v (2 * j)) k +
      z ^ k * transform n (z ^ 2) (fun j => v (2 * j + 1)) k

theorem transform_eq (n : ℕ) (ζ : ℂ) (v : ℕ → ℂ) (k : ℕ) :
    transform n ζ v k = ∑ j ∈ range (2 ^ n), v j * ζ ^ (j * k) := by
  induction n generalizing ζ v with
  | zero => simp [transform]
  | succ n ih => rw [transform, pow_succ' (2 : ℕ) n, butterfly, ih, ih]

/-- Sufficient phase alignment for a peak, without a divisibility assumption. -/
theorem aligned {ζ : ℂ} {N r m k : ℕ} (hn : 0 < N) (hm : 0 < m) (hu : ‖ζ‖ = 1)
    (ha : ∀ j < m, 1 / 2 ≤ ((ζ ^ (r * k)) ^ j).re) (a : ℕ) :
    (m : ℝ) / (4 * N) ≤ weight ζ N a r m k := by
  let z := fun j : ℕ => (ζ ^ (r * k)) ^ j
  have hb : (m : ℝ) * (1 / 2) ≤ ‖∑ j ∈ range m, z j‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    simpa using (Finset.sum_le_sum (s := range m)
      (f := fun _ => (1 : ℝ) / 2) (g := fun j => (z j).re)
      (fun j hj => ha j (mem_range.mp hj)))
  unfold weight
  rw [progression, norm_mul, norm_pow, hu, one_pow, one_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  field_simp
  linarith

/-- Legendre reconstruction for a nearest bin and a reduced target fraction. -/
theorem recover {q : ℚ} {k N : ℕ} (hN : q.den ^ 2 < N)
    (hk : |(k : ℝ) / N - q| ≤ 1 / (2 * (N : ℝ))) :
    ∃ i, ((k / (N : ℝ)).convergent i).den = q.den := by
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hn : (q.den : ℝ) ^ 2 < N := by exact_mod_cast hN
  have h : 1 / (2 * (N : ℝ)) < 1 / (2 * (q.den : ℝ) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent (hk.trans_lt h)
  exact ⟨i, congrArg Rat.den hi.symm⟩

/-- Repeated squaring, most significant bit first. -/
def modPow (a D : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (fun y b => (y ^ 2 * if b then a else 1) % D) (1 % D)

theorem modPow_eq (a D : ℕ) (bits : List Bool) :
    modPow a D bits = a ^ (bits.foldl (fun e b => 2 * e + b.toNat) 0) % D := by
  induction bits using List.reverseRecOn with
  | nil => simp [modPow]
  | append_singleton l b ih =>
    unfold modPow at *
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons, ih]
    simp only [List.foldl_nil, pow_add, mul_comm 2, pow_mul]
    cases b <;> simp [← Nat.pow_mod]
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- Independent restarts with failure probability at most 1-p. -/
theorem retries {p : ℝ} (hp' : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ Real.exp (-(n * p)) := by
  rw [show -((n : ℝ) * p) = n * (-p) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n

/-- Geometric peak bound when the accumulated phase drift is at most π. -/
theorem drift {m : ℕ} {δ : ℝ} (hd : m * |δ| ≤ Real.pi) :
    2 / Real.pi * m ≤ ‖∑ j ∈ range m, Complex.exp (Complex.I * δ) ^ j‖ := by
  by_cases hδ : δ = 0
  · simp [hδ]
    nlinarith [Real.pi_gt_three, show (0 : ℝ) ≤ m by positivity,
      show 2 / Real.pi ≤ 1 by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]]
  let z := Complex.exp (Complex.I * δ)
  have hs := Real.mul_abs_le_abs_sin (x := m * δ / 2) (by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have hz : z ^ m = Complex.exp (Complex.I * ((m * δ : ℝ) : ℂ)) := by
    unfold z
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hδ)
  calc
    _ ≤ ‖z ^ m - 1‖ := by
      rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    _ = ‖∑ j ∈ range m, z ^ j‖ * ‖z - 1‖ := by rw [← norm_mul, geom_sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := δ))) (norm_nonneg _)

theorem near_bin {ζ : ℂ} {N r m k : ℕ} {δ : ℝ} (hu : ‖ζ‖ = 1)
    (he : ζ ^ (r * k) = Complex.exp (Complex.I * δ)) (hd : m * |δ| ≤ Real.pi) (a : ℕ) :
    (2 / Real.pi * m) ^ 2 / ((N : ℝ) * m) ≤ weight ζ N a r m k := by
  unfold weight
  rw [progression, norm_mul, norm_pow, hu, one_pow, one_mul, he]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (drift hd) 2) (by positivity)

end ISM.Period
