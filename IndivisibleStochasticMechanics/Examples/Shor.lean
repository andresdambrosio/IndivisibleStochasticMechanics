/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.ShorReduction

/-!
# Shor's splitting algorithm with finite error and cost bounds

One proper divisor per successful invocation on a composite input. Uniform
bit draws, fresh independent trials, exact rotations and arithmetic operations.
Count controlled modular additions as primitives and charge integer roots,
gcd and inversion as arithmetic operations. See chapter 18 for the cost model
and Shor (arXiv:quant-ph/9508027, §§3–5) for the algorithm.
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

variable {n d D : ℕ} [NeZero D]

theorem flat (x k : Bits n) :
    ‖(run (qft n)).val k x‖^2 = 1 / (2^n : ℕ) := by
  rw [qft_eq, norm_div, norm_pow, (prim (by positivity)).norm'_eq_one (by positivity),
    one_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- Complete basis recording just before the QFT destroys the peaks, for
any incoming distribution on the full register. -/
theorem recorded (P : Matrix (Bits n × Work D) (Bits n × Work D) ℝ)
    (hp : P ∈ colStochastic ℝ (Bits n × Work D)) (k : Bits n) :
    let F : Gate (Bits n × Work D) := place (Equiv.refl _) (run (qft n))
    (∑ w : Work D, (normSqMatrix F.val * P) (k,w) (0,0)) = 1 / (2^n : ℕ) := by
  intro F
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  have h (x : Bits n × Work D) :
      (∑ w, normSqMatrix F.val (k,w) x * P x (0,0)) = 1 / (2^n : ℕ) * P x (0,0) := by
    rw [sum_eq_single x.2]
    · simp only [normSqMatrix, of_apply, F, place_apply, Equiv.refl_apply, ite_true, flat]
    · intro w _ hw
      simp [normSqMatrix,F,place_apply,hw]
    · simp
  simp_rw [h]
  rw [← Finset.mul_sum, sum_col_of_mem_colStochastic hp, mul_one]

theorem peak_above_uniform (hd : D ≤ 2^d) (hN : 4*D ≤ 2^n) (a : (ZMod D)ˣ) :
    1 / (↑(2^n : ℕ) : ℝ) < prob d n a 0 := by
  have h0 : (0 : Fin (2^n)).val = nearest (2^n) (orderOf a) 0 := by
    simp [nearest]; norm_num
  apply lt_of_lt_of_le _ (peak hd a 0 0 h0)
  have h1 : Real.pi^2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h2 : 4 * (orderOf a : ℝ) ≤ ↑(2^n : ℕ) := by
    exact_mod_cast (Nat.mul_le_mul_left 4 (order_le a)).trans hN
  have hr := orderOf_pos a
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h1 (show 0 < (orderOf a : ℝ) by positivity)]

/-- Bit length, with one leading bit even at zero. -/
def width (D : ℕ) := Nat.log 2 D + 1

/-- Check two and all integer roots through the bit length. Accept only divisors. -/
def early (D : ℕ) : Finset ℕ :=
  (insert 2 ((range (width D + 1)).image fun k => Nat.nthRoot k D)).filter (proper D)

omit [NeZero D] in
theorem early_sound {g : ℕ} (h : g ∈ early D) : proper D g := (mem_filter.mp h).2

omit [NeZero D] in
theorem remaining (h : 2 < D) (hc : ¬ D.Prime) (he : early D = ∅) :
    Odd D ∧ ¬ IsPrimePow D := by
  have hem (g : ℕ) : g ∉ early D := by simp [he]
  constructor
  · apply Nat.not_even_iff_odd.mp
    intro hv
    exact hem 2 (mem_filter.mpr ⟨mem_insert_self _ _, by
      exact ⟨by decide, h, even_iff_two_dvd.mp hv⟩⟩)
  · intro hp
    obtain ⟨k,hk,hk0,p,_,hpow,hp⟩ := (isPrimePow_nat_iff_bounded_log D).mp hp
    have hdiv : p ∣ D := hpow.symm ▸ dvd_pow_self p hk0.ne'
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdiv) (by
      intro hh; exact hc (hh ▸ hp))
    apply hem p
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr
      ⟨k,mem_range.mpr (by unfold width; omega),?_⟩),hp.one_lt,hlt,hdiv⟩
    exact (congrArg (Nat.nthRoot k) hpow).trans (Nat.nthRoot_pow hk0.ne' p)

def rounds (d t : ℕ) := 16 * (d+1)^2 * t

/-- Independent trials with fresh bits and fresh registers, after the classical checks. -/
def failure (D t : ℕ) [NeZero D] : ℝ :=
  if early D = ∅ then (1 - attempt D (width D) (2 * width D)) ^ rounds (width D) t else 0

omit [NeZero D] in
theorem sizes (h : 0 < D) :
    D < 2^width D ∧ 2^width D ≤ 2*D ∧ D^2 < 2^(2*width D) := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  refine ⟨ht, ?_, ?_⟩
  · rw [width, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ h.ne')
  · rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left ht (by decide)

/-- A proper divisor of a composite input, with failure probability at most exp(-t). -/
theorem shor (h : 2 < D) (hc : ¬ D.Prime) (t : ℕ) :
    0 ≤ failure D t ∧ failure D t ≤ Real.exp (-(t : ℝ)) := by
  obtain ⟨hd,hb,hN⟩ := sizes (by omega : 0 < D)
  unfold failure
  split
  next he =>
    obtain ⟨ho,hp⟩ := remaining h hc he
    have hu := attempt_le (n := 2 * width D) hd.le
    have hl := attempt_ge h ho hp hd.le hb hN
    refine ⟨pow_nonneg (sub_nonneg.mpr hu) _, (Period.retries hu _).trans ?_⟩
    rw [Real.exp_le_exp, neg_le_neg_iff]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (rounds (width D) t : ℝ)))
    unfold rounds
    push_cast
    have hpi := Real.pi_pos
    have hpi2 : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hpi2 (Nat.cast_nonneg (α := ℝ) t)]
  next => exact ⟨le_rfl, (Real.exp_pos _).le⟩

/-- Classical return value after one readout. A failed check forces a restart. -/
def output (n k : ℕ) (a : (ZMod D)ˣ) : Option ℕ :=
  let g := divisor a (guess n k a)
  if proper D g then some g else none

omit [NeZero D] in
theorem checked (a : (ZMod D)ˣ) {k g : ℕ} (h : output n k a = some g) :
    proper D g := by
  simp only [output] at h
  split at h
  next he => exact (Option.some.inj h) ▸ he
  next => contradiction

theorem output_mass (a : (ZMod D)ˣ) :
    (∑ k : Fin (2^n), if (output n k.val a).isSome then prob d n a k else 0) =
      success d n a := by
  apply sum_congr rfl
  intro k _
  simp only [output]
  split <;> simp

/-- Exact count after expanding the QFT and the reversible arithmetic program.
Count a controlled modular translation, a controlled swap and the final
wire permutation as one operation each. -/
def quantumCost (d : ℕ) (a : (ZMod D)ˣ) :=
  2*d + (program d (2*d) a).length + (qft (2*d)).length

omit [NeZero D] in
theorem quantum_count (a : (ZMod D)ˣ) :
    quantumCost d a = 6*d^2 + 5*d + 2 := by
  simp only [quantumCost, program, List.length_cons, mod_count, qft, List.length_append,
    List.length_nil]
  nlinarith [count (2*d)]

theorem scan_size (n k : ℕ) : (denominators n k).card ≤ 2*n+2 :=
  card_image_le.trans (card_range _).le

theorem guess_le (a : (ZMod D)ˣ) (n k : ℕ) : guess n k a < 2^width D := by
  apply lt_of_le_of_lt _ (sizes (NeZero.pos D)).1
  simp only [guess]
  split
  next h => exact (mem_filter.mp (Finset.min'_mem _ h)).2.2.1
  next => exact Nat.zero_le _

/-- Sanity check with an inexact peak. The second convergent of 171/1024
after zero is 1/6. The gcd step returns seven. -/
theorem twenty_one :
    ∃ a : (ZMod 21)ˣ, a.val = 2 ∧ orderOf a = 6 ∧ output 10 171 a = some 7 := by
  let a : (ZMod 21)ˣ := ⟨2, 11, by decide, by decide⟩
  have ho : orderOf a = 6 := by
    apply (orderOf_eq_iff (by decide : 0 < 6)).mpr
    constructor
    · decide
    · intro m hm hp
      interval_cases m <;> decide
  have hg : orderOf a ∈ denominators 10 171 := by
    rw [ho]
    exact mem_image.mpr ⟨2, by decide, by norm_num [fraction]⟩
  refine ⟨a,rfl,ho,?_⟩
  unfold output
  rw [guess_eq a hg, ho]
  decide

/-- A uniform d-bit draw. Out-of-range and nonunit words cost a restart. -/
def draw (D d n : ℕ) [NeZero D] (j : ℕ) : ℝ :=
  if h : j < D ∧ j.Coprime D then success d n (ZMod.unitOfCoprime j h.2) else 0

theorem uniform_draw (hd : D ≤ 2^d) (n : ℕ) :
    (∑ j ∈ range (2^d), draw D d n j) / (2^d : ℕ) = attempt D d n := by
  unfold attempt
  congr 1
  let S := (range (2^d)).filter (fun j => j < D ∧ j.Coprime D)
  have he : S = univ.image (fun a : (ZMod D)ˣ => a.val.val) := by
    ext j
    constructor
    · intro h
      have h' := (mem_filter.mp h).2
      exact mem_image.mpr ⟨ZMod.unitOfCoprime j h'.2,mem_univ _, ZMod.val_natCast_of_lt h'.1⟩
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr ((ZMod.val_lt _).trans_le hd),
        ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩
  have hi : Function.Injective (fun a : (ZMod D)ˣ => a.val.val) :=
    fun _ _ h => Units.ext (ZMod.val_injective _ h)
  rw [← sum_subset (s₁ := S) (filter_subset _ _) (f := draw D d n) (by
    intro j hj hn
    rw [draw, dite_eq_right (fun h => hn (mem_filter.mpr ⟨hj,h⟩))]), he, sum_image hi.injOn]
  refine sum_congr rfl fun a _ => ?_
  have h := ZMod.val_coe_unit_coprime a
  rw [draw, dite_eq_left (And.intro (ZMod.val_lt a.val) h)]
  exact congrArg (success d n) (Units.ext (ZMod.natCast_zmod_val _))

/-- Recompute each convergent from scratch. Count Euclidean levels, including
the last quotient, and budget 2d + 3 operations per distinct denominator
for range checking, binary modular powering and updating the best candidate. -/
def scanCost (d n k : ℕ) : ℕ :=
  (∑ i ∈ range (2*n+2), (i+1)) + (denominators n k).card * (2*d+3)

theorem scan_bound (d n k : ℕ) :
    scanCost d n k ≤ (2*n+2) * (2*n+2 + (2*d+3)) := by
  rw [scanCost, mul_add (2*n+2) (2*n+2)]
  apply Nat.add_le_add
  · have h := sum_le_sum (s := range (2*n+2)) (g := fun _ => 2*n+2)
      (f := fun i => i+1) (fun _ hi => mem_range.mp hi)
    simpa using h
  · exact Nat.mul_le_mul_right _ (scan_size n k)

/-- Per-trial budget. In addition to the scan and quantum gates, allow d draws,
two tables of 2d squares, 2d modular multiplications for the final power,
and ten operations for gcd, inversion, comparisons and control. -/
def trialCost (d : ℕ) (a : (ZMod D)ˣ) (k : ℕ) :=
  quantumCost d a + scanCost d (2*d) k + 7*d + 10

omit [NeZero D] in
theorem trial_bound (d : ℕ) (a : (ZMod D)ˣ) (k : ℕ) :
    trialCost d a k ≤ 32 * (d+1)^2 := by
  rw [trialCost, quantum_count]
  nlinarith [scan_bound d (2*d) k]

omit [NeZero D] in
/-- Preprocessing charges one root and one divisor test per index plus a test
for two. The bound allows a full trial for every slot, even after success. -/
theorem total_cost (d t : ℕ) (bases : Fin (rounds d t) → (ZMod D)ˣ)
    (bins : Fin (rounds d t) → ℕ) :
    2*(d+1)+1 + ∑ j, trialCost d (bases j) (bins j) ≤ 2*d+3 + 512*t*(d+1)^4 := by
  have h := sum_le_sum (s := univ) fun j _ => trial_bound d (bases j) (bins j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold rounds at *
  exact (Nat.add_le_add_left h _).trans (by apply le_of_eq; ring)

end
end ISM.Shor
