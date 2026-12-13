/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.FourierCircuit

/-!
# Reversible modular exponentiation and the actual readout

Use the controlled multiplications of Shor (arXiv:quant-ph/9508027, §3).
Each multiplication uses modular translations by constants, a swap, and
translations with the negative inverse. Work on residue registers, with
clean scratch on return. The QFT list is bundled as a single unitary at readout.
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

variable {D n d : ℕ} [NeZero D]
abbrev Work (D : ℕ) := ZMod D × ZMod D

def act {α : Type} (l : List (Equiv.Perm α)) : Equiv.Perm α := l.reverse.prod

theorem act_cat {α : Type} (l s : List (Equiv.Perm α)) (x : α) :
    act (l ++ s) x = act s (act l x) := by simp [act,List.prod_append]

theorem perm_run {α : Type} [Fintype α] [DecidableEq α] (l : List (Equiv.Perm α)) :
    (run (l.map permutation)).val = (permutation (act l)).val := by
  induction l with
  | nil => ext; simp [run, act, permutation]
  | cons g l ih =>
    simp only [List.map_cons, run, act, List.reverse_cons, List.prod_append,
      List.prod_singleton, Submonoid.coe_mul] at *
    rw [ih, permutation_mul]
    rfl

def bits (d : ℕ) (x : ZMod D) : Bits d :=
  (encoding d).symm ⟨x.val % 2^d, Nat.mod_lt _ (by positivity)⟩

/-- A single translation of the target, controlled by one source digit. -/
def addBit (c : ZMod D) (i : Fin d) : Equiv.Perm (Work D) :=
  Equiv.prodShear (Equiv.refl _) fun y =>
    Equiv.addRight (c * ↑(2^i.val * (bits d y i).val : ℕ))

theorem add_bits (hd : D ≤ 2^d) (c y z : ZMod D) :
    act (List.ofFn (@addBit D d c)) (y,z) = (y,z+c*y) := by
  have h (l : List (Fin d)) (w : ZMod D) : act (l.map (addBit c)) (y,w) =
      (y,w+c*↑(l.map (fun i => 2^i.val * (bits d y i).val)).sum) := by
    induction l generalizing w with
    | nil => simp [act]
    | cons i l ih =>
      change act ([addBit c i] ++ l.map (addBit c)) _ = _
      rw [act_cat, show act [addBit c i] (y,w) =
        (y,w+c*↑(2^i.val * (bits d y i).val : ℕ)) by simp [act, addBit]]
      rw [ih]
      simp [mul_add,add_assoc]
  have he : value (bits d y) = y.val := by
    change (encoding d (bits d y)).val = _
    simp [bits, Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt y) hd)]
  unfold value at he
  simpa only [List.map_ofFn, Function.comp_id, List.sum_ofFn, he,
    ZMod.natCast_zmod_val] using h (List.ofFn id) z

def multiply (d : ℕ) (c : (ZMod D)ˣ) : List (Equiv.Perm (Work D)) :=
  List.ofFn (@addBit D d c.val) ++ [Equiv.prodComm _ _] ++
    List.ofFn (@addBit D d (-(c⁻¹).val))

theorem clean (hd : D ≤ 2^d) (c : (ZMod D)ˣ) (y : ZMod D) :
    act (multiply d c) (y,0) = (c.val*y,0) := by
  rw [multiply, act_cat, act_cat, add_bits hd c.val y 0, zero_add,
    show act [Equiv.prodComm _ _] (y,c.val*y) = (c.val*y,y) by simp [act],
    add_bits hd, neg_mul, ← mul_assoc, Units.inv_mul, one_mul, add_neg_cancel]

def control (i : Fin n) (g : Equiv.Perm (Work D)) : Equiv.Perm (Bits n × Work D) :=
  Equiv.prodShear (Equiv.refl _) fun x => if x i = 0 then 1 else g

omit [NeZero D] in
theorem ctrl_run (i : Fin n) (l : List (Equiv.Perm (Work D))) (x : Bits n) (w : Work D) :
    act (l.map (control i)) (x,w) = (x, if x i = 0 then w else act l w) := by
  induction l generalizing w with
  | nil => simp [act]
  | cons g l ih =>
    change act ([control i g] ++ l.map (control i)) _ = (x, if _ then w else act ([g] ++ l) w)
    rw [act_cat, act_cat]
    by_cases h : x i = 0
    · rw [show act [control i g] (x,w) = (x,w) by simp [act, control,h], ih,
        ite_eq_left h, ite_eq_left h]
    · rw [show act [control i g] (x,w) = (x, g w) by simp [act, control,h], ih, ite_eq_right h,
        ite_eq_right h, show act [g] w = g w by simp [act]]

def modular (d n : ℕ) (a : (ZMod D)ˣ) : List (Equiv.Perm (Bits n × Work D)) :=
  (List.ofFn id).flatMap (fun i : Fin n => (multiply d (a ^ (2^i.val))).map (control i))

omit [NeZero D] in
theorem mod_count (a : (ZMod D)ˣ) : (modular d n a).length = n * (2*d+1) := by
  have h (l : List (Fin n)) :
      (l.flatMap fun i => (multiply d (a ^ (2^i.val))).map (control i)).length =
        l.length * (2*d+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul l.length]
      simp [multiply]; omega
  simpa only [modular, List.length_ofFn] using h (List.ofFn id)

theorem modular_eq (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (x : Bits n) (y : ZMod D) :
    act (modular d n a) (x,y,0) = (x,(a^value x).val*y,0) := by
  have h (l : List (Fin n)) (z : ZMod D) :
      act (l.flatMap fun i => (multiply d (a ^ (2^i.val))).map (control i)) (x,z,0) =
        (x,(a^(l.map fun i => 2^i.val * (x i).val).sum).val*z,0) := by
    induction l generalizing z with
    | nil => simp [act]
    | cons i l ih =>
      rw [List.flatMap_cons, act_cat, ctrl_run, clean hd, List.map_cons, List.sum_cons]
      rcases show x i = 0 ∨ x i = 1 by exact (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) _ with e|e
      · rw [ite_eq_left e, ih, e]; simp
      · rw [ite_eq_right (by simp [e]), ih, e, add_comm, pow_add, Units.val_mul, mul_assoc]; simp
  simpa only [modular, List.map_ofFn, Function.comp_id, List.sum_ofFn, value]
    using h (List.ofFn id) y

def program (d n : ℕ) (a : (ZMod D)ˣ) : List (Equiv.Perm (Bits n × Work D)) :=
  Equiv.addRight ((0 : Bits n), (1 : ZMod D), (0 : ZMod D)) :: modular d n a

def label (a : (ZMod D)ˣ) (j : ℕ) : Work D := ((a^j).val,0)

theorem program_eq (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (x : Bits n) :
    act (program d n a) (x,0) = (x,label a (value x)) := by
  let g := Equiv.addRight ((0 : Bits n), (1 : ZMod D), (0 : ZMod D))
  change act ([g] ++ modular d n a) _ = _
  rw [act_cat, show act [g] (x,0) = (x,1,0) by simp [act,g], modular_eq hd, mul_one]
  rfl

def circuit (d n : ℕ) (a : (ZMod D)ˣ) : List (Gate (Bits n × Work D)) :=
  [place (Equiv.refl _) (DoubleHadamard.layer n)] ++
    ((program d n a).map permutation ++ [place (Equiv.refl _) (run (qft n))])

theorem compiled (d n : ℕ) (a : (ZMod D)ˣ) :
    (run (circuit d n a)).val =
      ((place (Equiv.refl _) (run (qft n)) : Gate (Bits n × Work D)).val *
       (permutation (act (program d n a))).val) *
       (place (Equiv.refl _) (DoubleHadamard.layer n)).val := by
  rw [circuit, run_cat, run_cat, perm_run]
  simp [run]

theorem perm_col {α : Type} [DecidableEq α] [Fintype α] (A : Matrix α α ℂ)
    (p : Equiv.Perm α) (i j : α) : (A * (permutation p).val) i j = A i (p j) := by
  simp [Matrix.mul_apply, permutation, Matrix.one_apply]

def amp (a : (ZMod D)ˣ) (N k : ℕ) (w : Work D) : ℂ :=
  (∑ j ∈ range N, if w = label a j then root N ^ (j*k) else 0) / N

theorem amplitude (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (k : Bits n) (w : Work D) :
    (run (circuit d n a)).val (k,w) (0,0) = amp a (2^n) (value k) w := by
  rw [compiled, Matrix.mul_apply, Fintype.sum_prod_type, amp, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_div]
  apply Fintype.sum_equiv (encoding n)
  intro x
  rw [Finset.sum_eq_single (0 : Work D)]
  · rw [perm_col, program_eq hd, place_apply, place_apply]
    simp only [Equiv.refl_apply, ite_true, qft_eq, uniform]
    change _ = (if w = label a (value x) then _ else _) / _
    have hs : (Real.sqrt ((2^n : ℕ) : ℝ) : ℂ)^2 = ((2^n : ℕ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    split
    · rw [show ((encoding n) x).val = value x from rfl, ← hs]; ring
    · simp
  · intro y _ hy
    rw [place_apply]
    simp [hy]
  · simp

def prob (d n : ℕ) (a : (ZMod D)ˣ) (k : Fin (2^n)) : ℝ :=
  readout (circuit d n a) ((encoding n).symm k) 0

theorem prob_eq (hd : D ≤ 2^d) (a : (ZMod D)ˣ) (k : Fin (2^n)) :
    prob d n a k = ∑ w, ‖amp a (2^n) k.val w‖^2 := by
  have hk : value ((encoding n).symm k) = k.val :=
    congrArg Fin.val ((encoding n).apply_symm_apply k)
  unfold prob readout envMarginal
  simp only [prefixMatrix, List.take_length, of_apply]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (fun z : ℂ => ‖z‖^2) ((amplitude hd a ((encoding n).symm k) w).trans
    (by rw [hk]))

end
end ISM.Shor
