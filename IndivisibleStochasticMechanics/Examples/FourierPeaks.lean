/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.ModularCircuit

/-!
# A finite-register peak bound for arbitrary periods

For every numerator we test the actual amplitude against a character of
the orbit. Cauchy–Schwarz and the sine estimate in Period give a finite-size
bound. Euclidean remainders give an explicit stopping index for the convergents.
See Shor (arXiv:quant-ph/9508027, §5) and Cleve et al. (quant-ph/9708016).
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

variable {D n d N r : ℕ} [NeZero D]

omit [NeZero D] in
theorem label_eq (a : (ZMod D)ˣ) (i j : ℕ) :
    label a i = label a j ↔ i % orderOf a = j % orderOf a := by
  simp only [label, Prod.mk.injEq, and_true, ← Units.ext_iff, pow_inj_mod]

omit [NeZero D] in
theorem label_inj (a : (ZMod D)ˣ) :
    Function.Injective (fun i : Fin (orderOf a) => label a i.val) := by
  intro i j h
  exact Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    using (label_eq a i j).mp h)

def twist (r s j : ℕ) := (root r ^ (j*s))⁻¹

theorem twist_mod (hr : 0 < r) (s j : ℕ) : twist r s (j%r) = twist r s j := by
  unfold twist
  rw [pow_mul, pow_mul, ← pow_mod_orderOf (root r) j, (prim hr).eq_orderOf.symm]

omit [NeZero D] in
theorem correlation (a : (ZMod D)ˣ) (N s k : ℕ) :
    (∑ i : Fin (orderOf a), twist (orderOf a) s i.val * amp a N k (label a i.val)) =
      (∑ j ∈ range N, (root N ^ k * (root (orderOf a)^s)⁻¹)^j) / N := by
  simp only [amp, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let t : Fin (orderOf a) := ⟨j % orderOf a, Nat.mod_lt _ (orderOf_pos a)⟩
  have ht : label a t.val = label a j := (label_eq _ _ _).mpr (Nat.mod_mod _ _)
  rw [Finset.sum_eq_single t]
  · rw [ite_eq_left ht, show t.val = j % orderOf a from rfl, twist_mod (orderOf_pos a),
      mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm s, mul_comm]
    rfl
  · intro i _ hi
    rw [ite_eq_right (fun he => hi (label_inj a (he.trans ht.symm))), mul_zero]
  · simp

theorem mass (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (s : ℕ) (k : Fin (2^n)) :
    ‖∑ j ∈ range (2^n), (root (2^n) ^ k.val * (root (orderOf a)^s)⁻¹)^j‖^2 /
      ((↑(2^n : ℕ) : ℝ)^2) ≤ (orderOf a : ℝ) * prob d n a k := by
  let r := orderOf a
  let F := fun w => amp a (2^n) k.val w
  have ht (i : Fin r) : ‖twist r s i.val‖ = 1 := by
    rw [twist, norm_inv, norm_pow, (prim (orderOf_pos a)).norm'_eq_one (orderOf_pos a).ne',
      one_pow, inv_one]
  have h := norm_sum_le (univ : Finset (Fin r))
    (fun i => twist r s i.val * F (label a i.val))
  simp only [norm_mul, ht, one_mul, F, r, correlation, norm_div, Complex.norm_natCast] at h
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r)) (fun _ => (1:ℝ))
    (fun i => ‖F (label a i.val)‖)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hc
  rw [← div_pow, prob_eq hd]
  apply (pow_le_pow_left₀ (by positivity) h 2).trans
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_image (f := fun w => ‖F w‖ ^ 2) (s := univ) (label_inj a).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

def nearest (N r s : ℕ) := ⌊(s : ℝ) / r * N + 1/2⌋₊

theorem close {s : ℕ} (hr : 0 < r) (hN : 0 < N) :
    |(nearest N r s : ℝ) - s / (r : ℝ) * N| ≤ 1/2 := by
  unfold nearest
  rw [abs_le]
  have h := Nat.floor_le (show 0 ≤ (s : ℝ) / r * N + 1/2 by positivity)
  have g := Nat.lt_floor_add_one ((s : ℝ) / r * N + 1/2)
  constructor <;> linarith

theorem gaps {s t : ℕ} (hr : 0 < r) (h : r < N) (hst : s < t) :
    (s : ℝ) / r * N + 1 < (t : ℝ) / r * N := by
  have hr' : (0 : ℝ) < r := by positivity
  field_simp
  exact_mod_cast show s * N + r < N * t by nlinarith

theorem nearest_lt {s : ℕ} (h : r < N) (hs : s < r) : nearest N r s < N := by
  have hr : 0 < r := by omega
  have g := gaps hr h hs
  rw [div_self (by positivity : (r : ℝ) ≠ 0), one_mul] at g
  have hc := (abs_le.mp (close (s := s) hr (by omega : 0 < N))).2
  exact_mod_cast (show (nearest N r s : ℝ) < N by linarith)

theorem nearest_strict (hr : 0 < r) (h : r < N) : StrictMono (nearest N r) := by
  intro s t hst
  have hN : 0 < N := by omega
  have hs := (abs_le.mp (close (s := s) hr hN)).2
  have ht := (abs_le.mp (close (s := t) hr hN)).1
  exact_mod_cast (show (nearest N r s : ℝ) < nearest N r t by linarith [gaps hr h hst])

/-- No assumption that the order divides the Fourier register size. -/
theorem peak (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (s : ℕ) (k : Fin (2^n))
    (hk : k.val = nearest (2^n) (orderOf a) s) :
    4 / (Real.pi^2 * orderOf a) ≤ prob d n a k := by
  let N := 2^n
  let r := orderOf a
  let δ := 2 * Real.pi * ((k.val : ℝ) / N - (s : ℝ) / r)
  have hN : 0 < N := by unfold N; positivity
  have hr : 0 < r := orderOf_pos a
  have hδ : (N : ℝ) * |δ| ≤ Real.pi := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)), ← abs_mul,
      show (N : ℝ)*δ = 2 * Real.pi * (k.val - (s : ℝ) / r * N) by
        unfold δ; field_simp,
      abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi), hk]
    change 2 * Real.pi * |(nearest N r s : ℝ) - _| ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (close (s := s) hr hN) Real.pi_pos.le]
  have he : root N ^ k.val * (root r ^ s)⁻¹ = Complex.exp (Complex.I * δ) := by
    unfold root δ
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_neg,
      ← Complex.exp_add]
    push_cast; congr 1; ring
  have hm := mass hd a s k
  rw [he] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (orderOf a : ℝ))
  refine le_trans ?_ hm
  apply le_trans _ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Period.drift hδ) 2) (by positivity))
  change _ ≤ (2 / Real.pi * (N : ℝ))^2 / (N : ℝ)^2
  have ho := orderOf_pos a
  exact le_of_eq (by field_simp; norm_num)

theorem half_rem {b c : ℕ} (hc : c < b) (hp : c ≠ 0) : 2 * (b % c) ≤ b := by
  have hm := Nat.mod_lt b (by omega : 0 < c)
  have hl := Nat.le_div_iff_mul_le (by omega : 0 < c) |>.mpr
    (show 1*c ≤ b by omega)
  nlinarith [Nat.mod_add_div b c]

/-- Every two continued fraction steps at least halve the current denominator. -/
theorem stable (n b u i : ℕ) (hb : b ≤ 2^n) (hi : 2*n+1 ≤ i) :
    ((u : ℝ)/b).convergent i = ((u : ℝ)/b).convergent (2*n+1) := by
  induction n generalizing b u i with
  | zero =>
    have h : b = 0 ∨ b = 1 := by simp at hb; omega
    rcases h with rfl | rfl
    · simp [Real.convergent_of_zero]
    · rw [Nat.cast_one, div_one, ← Int.cast_natCast, Real.convergent_of_int,
        Real.convergent_of_int]
  | succ n ih =>
    by_cases hb0 : b = 0
    · subst b; simp [Real.convergent_of_zero]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1+1 := ⟨i-2,by omega⟩
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Real.convergent_succ, Real.convergent_succ _ (2*n+1+1),
      Int.fract_div_natCast_eq_div_natCast_mod, inv_div]
    by_cases hg : u % b = 0
    · simp [hg, Real.convergent_of_zero]
    have he := half_rem (Nat.mod_lt u (by omega : 0 < b)) hg
    rw [pow_succ] at hb
    rw [Real.convergent_succ, Real.convergent_succ _ (2*n+1),
      Int.fract_div_natCast_eq_div_natCast_mod, inv_div, ih _ _ j (by omega) (by omega)]

/-- Compute a convergent with natural Euclidean divisions and rational arithmetic. -/
def fraction : ℕ → ℕ → ℕ → ℚ
  | u,b,0 => ((u : ℤ) / (b : ℤ) : ℤ)
  | u,b,j+1 => (((u : ℤ) / (b : ℤ) : ℤ) : ℚ) + (fraction b (u%b) j)⁻¹

theorem fraction_eq (u b j : ℕ) : fraction u b j = ((u : ℝ)/b).convergent j := by
  induction j generalizing u b with
  | zero => rw [fraction, Real.convergent_zero, Int.floor_div_natCast, Int.floor_natCast]
  | succ j ih =>
    rw [fraction, Real.convergent_succ, Int.floor_div_natCast, Int.floor_natCast, ih,
      Int.fract_div_natCast_eq_div_natCast_mod, inv_div]

def denominators (n k : ℕ) : Finset ℕ :=
  (range (2*n+2)).image fun i => (fraction k (2^n) i).den

theorem recovered {s : ℕ} (h : r^2 < 2^n) (hr : 0 < r) (hs : r.Coprime s) :
    r ∈ denominators n (nearest (2^n) r s) := by
  let N := 2^n
  let k := nearest N r s
  let q := (s : ℚ) / r
  have hN : 0 < N := by positivity
  have hq : q.den = r := by
    have he := Rat.den_div_eq_of_coprime (a := s) (b := r) (by positivity) (by simpa using hs.symm)
    rw [Int.cast_natCast, Int.cast_natCast] at he
    exact Int.ofNat_injective he
  have hc : |(k : ℝ) / N - q| ≤ 1 / (2 * (N : ℝ)) := by
    have e : (q : ℝ) = (s : ℝ) / r := by simp [q]
    rw [e, div_sub' (by positivity), abs_div, abs_of_pos (by positivity : 0 < (N : ℝ)),
      ← div_div]
    simpa [mul_comm] using div_le_div_of_nonneg_right (close (s := s) hr hN)
      (by positivity : 0 ≤ (N : ℝ))
  obtain ⟨i,hi⟩ := Period.recover (by rwa [hq]) hc
  apply mem_image.mpr
  by_cases hi' : i < 2*n+2
  · exact ⟨i,mem_range.mpr hi', by rw [fraction_eq]; exact hi.trans hq⟩
  · refine ⟨2*n+1,mem_range.mpr (by omega), ?_⟩
    rw [stable n N k i le_rfl (by omega)] at hi
    simp only [fraction_eq]; exact hi.trans hq

end
end ISM.Shor
