/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.FourierPeaks

/-!
# Recovering the order from one measured bin

Count distinct bins with coprime numerators. A simple product estimate for
Euler's totient gives a uniform lower bound in terms of the input bit length.
See Shor (arXiv:quant-ph/9508027, §5).
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

variable {n d r D : ℕ} [NeZero D]

theorem prime_product (S : Finset ℕ) (h : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, p) ≤ (S.card+1) * ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hmax ih =>
    have hp := h p (mem_insert_self _ _)
    have hh (x) (hx : x ∈ S) := h x (mem_insert_of_mem hx)
    have hc : S.card ≤ p-2 := by
      have hs : S ⊆ Ico 2 p := fun x hx => mem_Ico.mpr ⟨hh x hx, hmax x hx⟩
      simpa using card_le_card hs
    have hn : p ∉ S := fun h => lt_irrefl p (hmax p h)
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn]
    refine (Nat.mul_le_mul_left p (ih hh)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have he : p = p-1+1 := by omega
    nlinarith [show S.card+1 ≤ p-1 by omega, congrArg (fun x => x*S.card) he]

theorem totient_bound (hr : 0 < r) (hd : r ≤ 2^d) :
    r ≤ (d+1)*r.totient := by
  have h : ∀ p ∈ r.primeFactors, 2 ≤ p := fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hc : r.primeFactors.card ≤ d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have hp := Finset.prod_le_prod (f := fun _ => 2) (g := id) h
    rw [prod_const] at hp
    exact hp.trans ((Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)).trans hd)
  have ht : 0 < ∏ p ∈ r.primeFactors, (p-1) :=
    prod_pos fun p hp => by have := h p hp; omega
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc, ← Nat.totient_mul_prod_primeFactors]
  calc
    _ ≤ r.totient * ((r.primeFactors.card+1) * ∏ p ∈ r.primeFactors, (p-1)) :=
      Nat.mul_le_mul_left _ (prime_product _ h)
    _ ≤ _ := by rw [mul_left_comm]; gcongr

theorem order_le (a : (ZMod D)ˣ) : orderOf a ≤ D := by
  have h := orderOf_le_card (x := a)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
  exact h.trans (Nat.totient_le _)

/-- Test the denominators by modular powers. Return zero if none pass. -/
def guess (n k : ℕ) (a : (ZMod D)ˣ) : ℕ := by
  classical
  let S := (denominators n k).filter fun t => 0 < t ∧ t ≤ D ∧ a^t = 1
  exact if h : S.Nonempty then S.min' h else 0

theorem guess_eq {k : ℕ} (a : (ZMod D)ˣ) (h : orderOf a ∈ denominators n k) :
    guess n k a = orderOf a := by
  classical
  let S := (denominators n k).filter fun t => 0 < t ∧ t ≤ D ∧ a^t = 1
  have hm : orderOf a ∈ S := mem_filter.mpr ⟨h, orderOf_pos a, order_le a, pow_orderOf_eq_one a⟩
  have he : S.Nonempty := ⟨_,hm⟩
  have ht := (mem_filter.mp (S.min'_mem he)).2
  unfold guess
  rw [dite_eq_left he]
  exact le_antisymm (S.min'_le _ hm) (orderOf_le_of_pow_eq_one ht.1 ht.2.2)

theorem prob_nonneg (a : (ZMod D)ˣ) (k : Fin (2^n)) : 0 ≤ prob d n a k :=
  nonneg_of_mem_colStochastic (readout_stochastic _)

theorem prob_sum (d n : ℕ) (a : (ZMod D)ˣ) : ∑ k, prob d n a k = 1 := by
  rw [← sum_col_of_mem_colStochastic (readout_stochastic (circuit d n a)) (0 : Bits n)]
  exact Fintype.sum_equiv (encoding n).symm _ _ (fun _ => rfl)

/-- One sample of the actual two-register circuit and a bounded classical scan. -/
theorem find_order (hd : D ≤ 2^d) (hN : D^2 < 2^n) (a : (ZMod D)ˣ) :
    4 / (Real.pi^2 * (d+1 : ℝ)) ≤
      ∑ k : Fin (2^n), if guess n k.val a = orderOf a then prob d n a k else 0 := by
  let r := orderOf a
  have hr : 0 < r := orderOf_pos _
  have hsq : r^2 < 2^n := lt_of_le_of_lt (Nat.pow_le_pow_left (order_le a) _) hN
  have hn : r < 2^n := by nlinarith
  let S := (range r).filter (fun s => r.Coprime s)
  let e := fun s => (⟨nearest (2^n) r s % 2^n, Nat.mod_lt _ (by positivity)⟩ : Fin (2^n))
  have he (s) (hs : s ∈ S) : (e s).val = nearest (2^n) r s :=
    Nat.mod_eq_of_lt (nearest_lt hn (mem_range.mp (mem_filter.mp hs).1))
  have hi : Set.InjOn e S := by
    intro s hs t ht h
    apply (nearest_strict hr hn).injective
    rw [← he s hs, ← he t ht, h]
  refine le_trans (b := ∑ _s ∈ S, 4 / (Real.pi^2 * (r : ℝ))) ?_ ?_
  · rw [sum_const, nsmul_eq_mul, show S.card = r.totient from rfl]
    have ht : (r : ℝ) ≤ (d+1 : ℝ)*r.totient := by
      exact_mod_cast totient_bound hr ((order_le a).trans hd)
    field_simp
    nlinarith
  · apply Finset.sum_le_sum_of_injOn e hi (subset_univ _)
    · intro s hs
      rw [ite_eq_left (guess_eq a (by
        rw [he s hs]; exact recovered hsq hr (mem_filter.mp hs).2))]
      exact peak hd a s _ (he s hs)
    · intro k _ _; split
      · exact prob_nonneg _ _
      · exact le_rfl

end
end ISM.Shor
