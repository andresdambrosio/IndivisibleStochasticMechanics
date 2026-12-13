/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import IndivisibleStochasticMechanics.Examples.DoubleHadamard
public import IndivisibleStochasticMechanics.Examples.Period
public import IndivisibleStochasticMechanics.Quantum.CircuitReadout

/-!
# The quantum Fourier circuit on little-endian words

Implement the positive-sign transform with Hadamards, two-wire rotations and
one final reversal. The recursive core processes higher input bits first.
See Shor (arXiv:quant-ph/9508027, §4) and Nielsen and Chuang (2010), §5.1.
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Fin 2
variable {n : ℕ}

/-- Wire zero carries the least significant bit. -/
def value (x : Bits n) : ℕ := ∑ i, 2^i.val * (x i).val

theorem value_step (x : Bits (n+1)) : value x = (x 0).val + 2 * value (Fin.tail x) := by
  simp only [value, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ', Fin.tail, Finset.mul_sum, mul_assoc]

def flipBits (n : ℕ) : Equiv.Perm (Bits n) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem flipped (x : Bits (n+1)) :
    value (flipBits _ x) = value (flipBits _ (Fin.tail x)) + 2^n * (x 0).val := by
  simp only [value, Fin.sum_univ_castSucc, flipBits, Equiv.coe_fn_mk, Fin.rev_castSucc,
    Fin.rev_last, Fin.val_last, Fin.val_castSucc, Fin.tail]

theorem value_lt (x : Bits n) : value x < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_step, pow_succ']
    have := ih (Fin.tail x)
    have := (x 0).isLt
    omega

theorem value_inj (n : ℕ) : Function.Injective (@value n) := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    rw [value_step, value_step] at h
    have hx := (x 0).isLt
    have hy := (y 0).isLt
    have ht : Fin.tail x = Fin.tail y := ih (by omega)
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext (by omega)
    | succ i => exact congrFun ht i

def encoding (n : ℕ) : Bits n ≃ Fin (2^n) :=
  Equiv.ofBijective (fun x => ⟨value x, value_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => value_inj _ (congrArg Fin.val h), by simp [Bits]⟩)

def root (m : ℕ) := Complex.exp (2 * Real.pi * Complex.I / m)

theorem prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp _ hm.ne'

theorem half (n : ℕ) : root (2^(n+1)) ^ (2^n) = -1 := by
  unfold root
  rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1
  rw [pow_succ]
  field_simp

theorem twice (n : ℕ) : root (2^(n+1)) ^ 2 = root (2^n) := by
  unfold root
  rw [← Complex.exp_natCast_mul]
  push_cast
  congr 1
  rw [pow_succ]
  field_simp

abbrev Gate (α : Type) [DecidableEq α] [Fintype α] := unitaryGroup α ℂ

def run {α : Type} [DecidableEq α] [Fintype α] (l : List (Gate α)) : Gate α :=
  l.reverse.prod

theorem run_cat {α : Type} [DecidableEq α] [Fintype α] (l s : List (Gate α)) :
    (run (l ++ s)).val = (run s).val * (run l).val := by simp [run,List.prod_append]

theorem tail_run (l : List (Gate (Bits n))) :
    (run (l.map (onHead 1))).val = (onHead 1 (run l)).val := by
  induction l with
  | nil => simp [run, onHead]
  | cons g l ih =>
    simp only [List.map_cons, run, List.reverse_cons, List.prod_append, List.prod_singleton,
      Submonoid.coe_mul] at *
    rw [ih, onHead_mul, one_mul]

def digit (i : Fin n) (x : Bits (n+1)) :=
  (x 0).val * (2^i.val * (x i.rev.succ).val)

/-- The head bit and wire i.rev.succ control one diagonal phase. -/
def rotation (i : Fin n) : Gate (Bits (n+1)) :=
  ⟨diagonal (fun x => root (2^(n+1)) ^ digit i x), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext x
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', norm_pow,
      (prim (by positivity : 0 < 2^(n+1))).norm'_eq_one (by positivity)]
    simp⟩

theorem rotations (n : ℕ) :
    (run (List.ofFn (@rotation n))).val =
      diagonal (fun x => root (2^(n+1)) ^ ((x 0).val * value (flipBits n (Fin.tail x)))) := by
  have h (l : List (Fin n)) : (run (l.map rotation)).val =
      diagonal (fun x => root (2^(n+1)) ^ (l.map (fun i => digit i x)).sum) := by
    induction l with
    | nil => simp [run]
    | cons i l ih =>
      simp only [List.map_cons, run, List.reverse_cons, List.prod_append, List.prod_singleton,
        Submonoid.coe_mul] at *
      rw [ih]
      simp only [rotation, diagonal_mul_diagonal, List.sum_cons, pow_add]
      congr 1; funext x; ring
  simpa only [List.map_ofFn, Function.comp_id, List.sum_ofFn, digit, value,
    Finset.mul_sum, flipBits, Equiv.coe_fn_mk, Fin.tail] using h (List.ofFn id)

def core : (n : ℕ) → List (Gate (Bits n))
  | 0 => []
  | n+1 => (core n).map (onHead 1) ++ List.ofFn (@rotation n) ++
      [onHead DoubleHadamard.gate 1]

def qft (n : ℕ) := core n ++ [permutation (flipBits n)]

theorem count (n : ℕ) : 2 * (core n).length = n * (n+1) := by
  induction n with
  | zero => simp [core]
  | succ n ih =>
    simp only [core, List.length_append, List.length_map, List.length_ofFn,
      List.length_cons, List.length_nil]
    nlinarith

theorem head_apply (A : Gate (Fin 2)) (B : Gate (Bits n)) (y x : Bits (n+1)) :
    (onHead A B).val y x = A.val (y 0) (x 0) * B.val (Fin.tail y) (Fin.tail x) := rfl

theorem step (y x : Bits (n+1)) :
    (run (core (n+1))).val y x =
      BellPair.hadamard (y 0) (x 0) *
        (root (2^(n+1)) ^ ((x 0).val * value (flipBits n (Fin.tail y))) *
        (run (core n)).val (Fin.tail y) (Fin.tail x)) := by
  rw [core, run_cat, run_cat, rotations, tail_run, Matrix.mul_apply]
  let z : Bits (n+1) := Fin.cons (x 0) (Fin.tail y)
  have he : (run [onHead DoubleHadamard.gate (1 : Gate (Bits n))]).val =
      (onHead DoubleHadamard.gate (1 : Gate (Bits n))).val := by simp [run]
  rw [he, Finset.sum_eq_single z]
  · have h0 : z 0 = x 0 := rfl
    have ht : Fin.tail z = Fin.tail y := by ext; simp [z]
    rw [diagonal_mul, head_apply, head_apply, h0, ht]
    simp [DoubleHadamard.gate]
  · intro w _ hw
    rw [diagonal_mul, head_apply, head_apply]
    by_cases h : w 0 = x 0
    · have g : Fin.tail y ≠ Fin.tail w := by
        intro hg
        apply hw
        rw [show z = Fin.cons (x 0) (Fin.tail y) from rfl, hg, ← h, Fin.cons_self_tail]
      simp [Matrix.one_apply, g]
    · simp [Matrix.one_apply, h]
  · simp

theorem H (i j : Fin 2) :
    BellPair.hadamard i j = (-1 : ℂ) ^ (j.val * i.val) / Real.sqrt 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [BellPair.hadamard]

theorem exponents (n b c j k : ℕ) :
    root (2^(n+1)) ^ ((b+2*j)*(k+2^n*c)) =
      (-1 : ℂ) ^ (b*c) * (root (2^(n+1)) ^ (b*k) * root (2^n) ^ (j*k)) := by
  rw [show (b+2*j)*(k+2^n*c) = 2^(n+1)*(j*c) + (2^n*(b*c) + (b*k+2*(j*k))) by
    rw [pow_succ]; ring, pow_add, pow_mul, (prim (by positivity)).pow_eq_one, one_pow,
    one_mul, pow_add, pow_mul, half, pow_add, pow_mul _ 2, twice]

theorem core_eq (y x : Bits n) : (run (core n)).val y x =
    root (2^n) ^ (value x * value (flipBits n y)) / (Real.sqrt ((2^n : ℕ) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    have h : y = x := Subsingleton.elim _ _
    simp [core, run, value, h]
  | succ n ih =>
    rw [step, H, ih, value_step x, flipped, exponents]
    rw [show Real.sqrt ((2^(n+1) : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt ((2^n : ℕ) : ℝ) by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]]
    rw [Complex.ofReal_mul]
    ring

/-- The positive-sign Fourier matrix in little-endian order, after wire reversal. -/
theorem qft_eq (y x : Bits n) : (run (qft n)).val y x =
    root (2^n) ^ (value x * value y) / (Real.sqrt ((2^n : ℕ) : ℝ) : ℂ) := by
  have he : (run [permutation (flipBits n)]).val = (permutation (flipBits n)).val :=
    by simp [run]
  rw [qft, run_cat, he, Matrix.mul_apply, Finset.sum_eq_single ((flipBits n).symm y)]
  · change (1 : Matrix (Bits n) (Bits n) ℂ) y (flipBits n ((flipBits n).symm y)) * _ = _
    rw [Equiv.apply_symm_apply, Matrix.one_apply_eq, one_mul, core_eq, Equiv.apply_symm_apply]
  · intro i _ hi
    have h : y ≠ flipBits n i := fun h => hi ((flipBits n).symm_apply_eq.mpr h).symm
    simp [permutation, h]
  · simp

theorem uniform (x : Bits n) :
    (DoubleHadamard.layer n).val x 0 = (Real.sqrt ((2^n : ℕ) : ℝ) : ℂ)⁻¹ := by
  induction n with
  | zero => simp [DoubleHadamard.layer, show x = 0 from Subsingleton.elim _ _]
  | succ n ih =>
    rw [DoubleHadamard.layer, head_apply, show Fin.tail (0 : Bits (n+1)) = 0 from rfl, ih]
    change BellPair.hadamard (x 0) 0 * _ = _
    rw [H, pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
    simp [mul_comm]

end
end ISM.Shor
