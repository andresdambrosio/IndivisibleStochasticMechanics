/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.FourierPeaks

/-!
# Two preparations of the modular circuit

A diagnostic for Shor's circuit (quant-ph/9508027, §§3–5). The most significant
input bit reverses the relative phase of the two halves. When the order divides
half the register, the final parity recovers the bit. The two-input comparison
and its sharp prediction error are applications developed in this project.
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

variable {D n d : ℕ} [NeZero D]

/-- All digits zero except possibly the most significant one. -/
def probe : (n : ℕ) → Fin 2 → Bits (n+1)
  | 0, b => fun _ => b
  | n+1, b => Fin.cons 0 (probe n b)

theorem probe_value (n : ℕ) (b : Fin 2) : value (probe n b) = 2^n * b.val := by
  induction n with
  | zero => simp [value, probe]
  | succ n ih =>
    rw [value_step, show Fin.tail (probe (n+1) b) = probe n b by ext; simp [probe]]
    simp [probe, ih, pow_succ', mul_assoc]

theorem probe_sign (x : Bits (n+1)) (b : Fin 2) :
    (DoubleHadamard.layer (n+1)).val x (probe n b) =
      (if value x < 2^n then 1 else (-1 : ℂ)^b.val) *
        (Real.sqrt ((2^(n+1) : ℕ) : ℝ) : ℂ)⁻¹ := by
  induction n with
  | zero =>
    rw [DoubleHadamard.layer, head_apply]
    change BellPair.hadamard (x 0) b * _ = _
    rw [H, show Fin.tail (probe 0 b) = 0 from Subsingleton.elim _ _, uniform, value_step]
    have ht := value_lt (Fin.tail x)
    have he : value (Fin.tail x) = 0 := by omega
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (x 0) with h|h <;>
      simp [he, h, div_eq_mul_inv]
  | succ n ih =>
    rw [DoubleHadamard.layer, head_apply,
      show Fin.tail (probe (n+1) b) = probe n b by ext; simp [probe], ih]
    change BellPair.hadamard (x 0) 0 * _ = _
    have he : value x < 2^(n+1) ↔ value (Fin.tail x) < 2^n := by
      rw [value_step, pow_succ]; have := (x 0).isLt; omega
    rw [H, if_congr he rfl rfl, pow_succ' 2 (n+1), Nat.cast_mul,
      Nat.cast_ofNat, Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
    simp only [Fin.val_zero, zero_mul, pow_zero, _root_.mul_inv_rev]
    ring

/-- Joint configuration law at the end of the reversible program, before the QFT. -/
def beforeQFT (d : ℕ) (a : (ZMod D)ˣ) (x : Bits n) (z : Bits n × Work D) : ℝ :=
  normSqMatrix (run (place (Equiv.refl _) (DoubleHadamard.layer n) ::
    (program d n a).map permutation)).val z (x,0)

/-- The law is the actual column of the circuit process just before its last gate. -/
theorem cut_column (d : ℕ) (a : (ZMod D)ˣ) (x : Bits n) (z : Bits n × Work D) :
    beforeQFT d a x z =
      (process (circuit d n a)).Γ (↑((circuit d n a).length - 1 : ℕ)) z (x,0) := by
  rw [process_nat]
  simp [circuit, prefixMatrix, beforeQFT, run]

/-- Equal columns for every exponent input with clean work registers. -/
theorem same_cut (d : ℕ) (a : (ZMod D)ˣ) (x y : Bits n) :
    beforeQFT d a x = beforeQFT d a y := by
  funext z
  let p := act (program d n a)
  have h (i : Bits n × Work D) : z = act (program d n a) i ↔ p.symm z = i :=
    p.symm_apply_eq.symm
  simp only [beforeQFT, run, List.reverse_cons, List.prod_append, List.prod_singleton,
    Submonoid.coe_mul, normSqMatrix, of_apply]
  rw [show ((List.map permutation (program d n a)).reverse.prod).val =
    (permutation (act (program d n a))).val from perm_run _]
  simp only [Matrix.mul_apply, permutation, submatrix_apply, Equiv.refl_apply,
    Matrix.one_apply, h, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    place_apply, Equiv.refl_apply]
  by_cases hz : (p.symm z).2 = 0 <;> simp only [hz, ↓reduceIte]
  · exact (DoubleHadamard.layer_flat n _ x).trans (DoubleHadamard.layer_flat n _ y).symm

omit [NeZero D] in
theorem blocks (a : (ZMod D)ˣ) (w : Work D) (z : ℂ) (m : ℕ) :
    (∑ j ∈ range (orderOf a * m), if w = label a j then z ^ j else 0) =
      (∑ j ∈ range (orderOf a), if w = label a j then z ^ j else 0) *
      ∑ i ∈ range m, (z ^ orderOf a) ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have he : label a (orderOf a * m + j) = label a j := by
      simp [label, pow_add, pow_mul, pow_orderOf_eq_one]
    rw [he, pow_add, pow_mul, mul_comm, ite_mul, zero_mul]

theorem probe_amp (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (b : Fin 2)
    (k : Bits (n+1)) (w : Work D) :
    (run (circuit d (n+1) a)).val (k,w) (probe n b,0) =
      (∑ j ∈ range (2^(n+1)), (if w = label a j then
        (root (2^(n+1)) ^ value k)^j else 0) *
        (if j < 2^n then 1 else (-1 : ℂ)^b.val)) / (2^(n+1) : ℕ) := by
  rw [compiled, Matrix.mul_apply, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_div]
  apply Fintype.sum_equiv (encoding (n+1))
  intro x
  rw [Finset.sum_eq_single (0 : Work D)]
  · rw [perm_col, program_eq hd, place_apply, place_apply]
    simp only [Equiv.refl_apply, ite_true, qft_eq, probe_sign,
      show (encoding (n+1) x).val = value x from rfl]
    have hs : (Real.sqrt ((2^(n+1) : ℕ) : ℝ) : ℂ)^2 = ((2^(n+1) : ℕ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    rw [← pow_mul, mul_comm (value k)]
    by_cases h : w = label a (value x)
    · rw [ite_eq_left h, ite_eq_left h, ← hs]; ring
    · simp [h]
  · intro y _ hy
    rw [place_apply]
    simp [hy]
  · simp

theorem paired (hd : D ≤ 2^d) (a : (ZMod D)ˣ) {m : ℕ} (hm : 2^n = orderOf a * m)
    (b : Fin 2) (k : Bits (n+1)) (w : Work D) :
    let z := root (2^(n+1)) ^ value k
    (run (circuit d (n+1) a)).val (k,w) (probe n b,0) =
      (∑ j ∈ range (orderOf a), if w = label a j then z ^ j else 0) *
      (∑ i ∈ range m, (z ^ orderOf a) ^ i) *
      (1 + (-1 : ℂ)^value k * (-1 : ℂ)^b.val) / (2^(n+1) : ℕ) := by
  intro z
  have he (j : ℕ) : label a (2^n+j) = label a j := by
    simp [label, hm, pow_add, pow_mul, pow_orderOf_eq_one]
  have hz : z^(2^n) = (-1 : ℂ)^value k := by
    dsimp [z]; rw [← pow_mul, mul_comm (value k), pow_mul, half]
  rw [probe_amp hd, ← blocks, ← hm]
  congr 1
  rw [show 2^(n+1) = 2^n + 2^n by rw [pow_succ]; omega, sum_range_add,
    ← sum_add_distrib, Finset.sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < 2^n := mem_range.mp hj
  rw [ite_eq_left hj', ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), he]
  rw [show root (2^n + 2^n) ^ value k = z by dsimp [z]; rw [pow_succ]; ring_nf,
    pow_add, hz]
  by_cases hw : w = label a j <;> simp only [hw, ↓reduceIte] <;> ring

theorem geom_test {r m : ℕ} (hm : 2^n = r * m) (k : ℕ) :
    (∑ i ∈ range m, ((root (2^(n+1)) ^ k) ^ r) ^ i) ≠ 0 ↔
      2^(n+1) ∣ r*k ∨ Odd k := by
  let t := (root (2^(n+1)) ^ k) ^ r
  have h : t = 1 ↔ 2^(n+1) ∣ r*k := by
    dsimp [t]
    rw [← pow_mul, mul_comm k, (prim (by positivity)).pow_eq_one_iff_dvd]
  have ht : t ^ m = (-1 : ℂ)^k := by
    dsimp [t]
    rw [← pow_mul, ← hm, ← pow_mul, mul_comm k, pow_mul, half]
  change (∑ i ∈ range m, t ^ i) ≠ 0 ↔ _
  by_cases h1 : t = 1
  · have hm' : m ≠ 0 := by intro e; simp [e] at hm
    simp [h.mp h1, h1, hm']
  rw [geom_sum_eq h1, ht, or_iff_right (mt h.mpr h1)]
  rcases Nat.even_or_odd k with hk|hk
  · simp [hk.neg_one_pow, ← Nat.not_even_iff_odd, hk]
  · simp only [hk, iff_true, hk.neg_one_pow]
    exact div_ne_zero (by norm_num) (sub_ne_zero.mpr h1)

/-- Terminal exponent law with the two work registers discarded. -/
def probeLaw (d n : ℕ) (a : (ZMod D)ˣ) (b : Fin 2) (k : Bits (n+1)) : ℝ :=
  readout (circuit d (n+1) a) k (probe n b)

theorem output_law (d n : ℕ) (a : (ZMod D)ˣ) (b : Fin 2) :
    IsProbDist (probeLaw d n a b) :=
  ⟨fun _ => nonneg_of_mem_colStochastic (readout_stochastic _),
    sum_col_of_mem_colStochastic (readout_stochastic _) _⟩

theorem support_test (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n)
    (b : Fin 2) (k : Bits (n+1)) :
    probeLaw d n a b k ≠ 0 ↔
      (2^(n+1) ∣ orderOf a * value k ∨ Odd (value k)) ∧
      1 + (-1 : ℂ)^value k * (-1 : ℂ)^b.val ≠ 0 := by
  obtain ⟨m, hm⟩ := ha
  rw [← geom_test hm]
  unfold probeLaw readout envMarginal
  simp only [prefixMatrix, List.take_length, of_apply]
  change (∑ w, ‖(run (circuit d (n+1) a)).val (k,w) (probe n b,0)‖ ^ 2) ≠ 0 ↔ _
  simp only [paired hd a hm]
  constructor
  · intro h
    contrapose! h
    apply sum_eq_zero
    intro w _
    by_cases hg : (∑ i ∈ range m, ((root (2^(n+1)) ^ value k) ^ orderOf a) ^ i) = 0
    · simp [hg]
    · simp [h hg]
  · rintro ⟨hg,hs⟩
    apply ne_of_gt
    apply sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨label a 0, mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ?_)⟩
    apply div_ne_zero (mul_ne_zero (mul_ne_zero _ hg) hs) (Nat.cast_ne_zero.mpr (by positivity))
    rw [sum_eq_single 0]
    · simp
    · intro j hj hj0
      have he : label a 0 ≠ label a j := by
        rw [Ne, label_eq, Nat.zero_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
        exact Ne.symm hj0
      simp [he]
    · simp [orderOf_pos a]

/-- The standard input has precisely the aligned peaks. -/
theorem support_zero (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n)
    (k : Bits (n+1)) :
    probeLaw d n a 0 k ≠ 0 ↔ 2^(n+1) ∣ orderOf a * value k := by
  rw [support_test hd a ha]
  rcases Nat.even_or_odd (value k) with h|h
  · norm_num [h.neg_one_pow, ← Nat.not_even_iff_odd, h]
  · have he : ¬ 2^(n+1) ∣ orderOf a * value k := by
      obtain ⟨m, hm⟩ := ha
      rw [pow_succ, hm, mul_assoc, Nat.mul_dvd_mul_iff_left (orderOf_pos a)]
      exact fun e => (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr
        (dvd_trans (dvd_mul_left 2 m) e))
    simp [he, h.neg_one_pow]

/-- Flipping the high input bit gives positive probability at every odd bin. -/
theorem support_high (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n)
    (k : Bits (n+1)) :
    probeLaw d n a 1 k ≠ 0 ↔ Odd (value k) := by
  rw [support_test hd a ha]
  rcases Nat.even_or_odd (value k) with h|h
  · simp [h.neg_one_pow, ← Nat.not_even_iff_odd, h]
  · norm_num [h, h.neg_one_pow]

/-- The two inputs are 0 and 128 by `probe_value`. -/
theorem fifteen (k : Bits 8) :
    let a := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 15)
    (probeLaw 4 7 a 0 k ≠ 0 ↔ 64 ∣ value k) ∧
    (probeLaw 4 7 a 1 k ≠ 0 ↔ Odd (value k)) := by
  intro a
  have hr : orderOf a = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
    (by unfold a; decide) (by unfold a; decide)
  have ha : orderOf a ∣ 2^7 := by rw [hr]; decide
  rw [support_zero (by decide) a ha, support_high (by decide) a ha, hr]
  norm_num
  omega

/-- Total variation of two finite laws. -/
def tv {α : Type} [Fintype α] (p q : α → ℝ) := (∑ i, |p i - q i|) / 2

theorem separated (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n) :
    tv (probeLaw d n a 0) (probeLaw d n a 1) = 1 := by
  have h (k : Bits (n+1)) : |probeLaw d n a 0 k - probeLaw d n a 1 k| =
      probeLaw d n a 0 k + probeLaw d n a 1 k := by
    rcases Nat.even_or_odd (value k) with he|ho
    · have e : probeLaw d n a 1 k = 0 := by
        by_contra h
        exact Nat.not_even_iff_odd.mpr ((support_high hd a ha k).mp h) he
      rw [e, sub_zero, add_zero, abs_of_nonneg ((output_law _ _ _ _).nonneg k)]
    · have e : probeLaw d n a 0 k = 0 := by
        by_contra h
        have := ((support_test hd a ha 0 k).mp h).2
        simp [ho.neg_one_pow] at this
      rw [e, zero_sub, abs_neg, zero_add, abs_of_nonneg ((output_law _ _ _ _).nonneg k)]
  unfold tv
  simp_rw [h]
  rw [sum_add_distrib, (output_law _ _ _ _).sum_eq_one, (output_law _ _ _ _).sum_eq_one]
  norm_num

theorem tv_triangle {α : Type} [Fintype α] (p q u : α → ℝ) :
    tv p q ≤ tv p u + tv q u := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [abs_sub_comm (q i) (u i)]
  exact abs_sub_le _ _ _

/-- Even an arbitrary function of the cut law must pay this error on one input. -/
theorem half_error (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n)
    (f : (Bits (n+1) × Work D → ℝ) → Bits (n+1) → ℝ) :
    ∃ b : Fin 2, 1 / 2 ≤ tv (probeLaw d n a b) (f (beforeQFT d a (probe n b))) := by
  by_contra! h
  have h1 := h 1
  rw [same_cut d a _ (probe n 0)] at h1
  have t := tv_triangle (probeLaw d n a 0) (probeLaw d n a 1) (f (beforeQFT d a (probe n 0)))
  rw [separated hd a ha] at t
  linarith [h 0]

theorem before_law (d : ℕ) (a : (ZMod D)ˣ) (x : Bits n) :
    IsProbDist (beforeQFT d a x) :=
  ⟨fun _ => sq_nonneg _, unitary_col_normSq_sum (run _).property _⟩

/-- A constant stochastic kernel attains the lower bound for both inputs. -/
theorem attain_half (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n) :
    ∃ K : Bits (n+1) × Work D → Bits (n+1) → ℝ, (∀ z, IsProbDist (K z)) ∧
      ∀ b : Fin 2, tv (probeLaw d n a b)
        (fun k => ∑ z, beforeQFT d a (probe n b) z * K z k) = 1 / 2 := by
  let p := probeLaw d n a 0
  let q := probeLaw d n a 1
  let u := fun k => (p k + q k) / 2
  have hp : IsProbDist p := output_law _ _ _ _
  have hq : IsProbDist q := output_law _ _ _ _
  refine ⟨fun _ => u, fun _ => ⟨fun k => div_nonneg (add_nonneg (hp.nonneg k)
    (hq.nonneg k)) (by norm_num), ?_⟩, ?_⟩
  · simp only [u, ← sum_div, sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]
    norm_num
  intro b
  simp only [← Finset.sum_mul, (before_law _ _ _).sum_eq_one, one_mul]
  have h (k : Bits (n+1)) : |probeLaw d n a b k - u k| = |p k - q k| / 2 := by
    rw [← abs_of_pos (show (0 : ℝ) < 2 by norm_num), ← abs_div]
    fin_cases b
    · change |p k - u k| = _
      unfold u; congr 1; ring
    · change |q k - u k| = _
      rw [← abs_neg (q k - u k)]
      unfold u; congr 1; ring
  unfold tv
  simp_rw [h]
  rw [← sum_div]
  exact congrArg (· / 2) (separated hd a ha)

/-- A deterministic label works for this fixed continuation exactly when it
distinguishes the two preparations. The decoder can store the two laws. -/
theorem bit_iff (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n)
    {M : Type} (tag : Fin 2 → M) :
    (∃ f : M → (Bits (n+1) × Work D → ℝ) → Bits (n+1) → ℝ,
      ∀ b, f (tag b) (beforeQFT d a (probe n b)) = probeLaw d n a b) ↔ tag 0 ≠ tag 1 := by
  classical
  constructor
  · rintro ⟨f,h⟩ e
    obtain ⟨b,hb⟩ := half_error hd a ha (f (tag 0))
    have ht : tag 0 = tag b := by fin_cases b; rfl; exact e
    rw [ht, h] at hb
    norm_num [tv] at hb
  · intro h
    refine ⟨fun t _ => if t = tag 0 then probeLaw d n a 0 else probeLaw d n a 1, ?_⟩
    intro b
    fin_cases b <;> simp [Ne.symm h]

/-- Keeping the preparation bit is sufficient, for these two inputs alone. -/
theorem one_bit (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (ha : orderOf a ∣ 2^n) :
    ∃ f : Fin 2 → (Bits (n+1) × Work D → ℝ) → Bits (n+1) → ℝ,
      ∀ b, f b (beforeQFT d a (probe n b)) = probeLaw d n a b :=
  (bit_iff hd a ha id).mpr (by decide)

end
end ISM.Shor
