/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.OrderFinding

/-!
# From order finding to a nontrivial factor

The common exponent is a proof device. CRT provides a unit that pairs
every failing sign with a successful one. The algorithm only evaluates
a power at half the candidate order. See Shor (arXiv:quant-ph/9508027, §5).
-/

@[expose] public section

open Matrix hiding hadamard
open Finset
namespace ISM.Shor
open Circuit
noncomputable section

variable {D m n d : ℕ}

theorem odd_split (hD : 2 < D) (ho : Odd D) (hp : ¬ IsPrimePow D) :
    ∃ u v, 2 < u ∧ 2 < v ∧ Nat.Coprime u v ∧ u*v = D := by
  let p := D.minFac
  let u := p ^ D.factorization p
  let v := D / u
  have h0 : D ≠ 0 := by omega
  have h : p.Prime := Nat.minFac_prime (by omega)
  have he : u*v = D := Nat.ordProj_mul_ordCompl_eq_self D p
  have hu : 0 < D.factorization p := h.factorization_pos_of_dvd h0 D.minFac_dvd
  have hc : u.Coprime v := (Nat.coprime_ordCompl h h0).pow_left _
  have hl : 1 < u := one_lt_pow₀ h.one_lt hu.ne'
  have hv : v ≠ 1 := fun e => hp ((isPrimePow_nat_iff D).mpr
    ⟨p,_,h,hu,by change u = D; rw [e, mul_one] at he; exact he⟩)
  have hz : v ≠ 0 := fun e => h0 (by rw [← he, e, mul_zero])
  have hodd {x : ℕ} (hx : x ∣ D) (hl : 1 < x) : 2 < x := by
    have := Nat.not_even_iff_odd.mpr (ho.of_dvd_nat hx)
    rw [Nat.even_iff] at this
    omega
  exact ⟨u,v,hodd ⟨v,he.symm⟩ hl, hodd ⟨u,by rw [mul_comm]; exact he.symm⟩
    (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hz,hv⟩), hc, he⟩

theorem signs (h : 2 < D) : (-1 : (ZMod D)ˣ) ≠ 1 := by
  intro he
  have hx : (-1 : ZMod D) = 1 := congrArg Units.val he
  have hz : ((2 : ℕ) : ZMod D) = 0 := by
    rw [Nat.cast_two, ← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
    exact hx
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  omega

/-- A common half-exponent produces at least one mixed sign by CRT. -/
theorem mixed (hm : 2 < m) (hn : 2 < n) (hc : m.Coprime n) :
    ∃ t : ℕ, (∀ a : (ZMod (m*n))ˣ, a^(2*t) = 1) ∧
      ∃ b : (ZMod (m*n))ˣ, b^t ≠ 1 ∧ b^t ≠ -1 := by
  let : NeZero (m*n) := ⟨by have : 0 < m*n := Nat.mul_pos (by omega) (by omega); omega⟩
  let G := (ZMod (m*n))ˣ
  let E := Monoid.exponent G
  have hE : E ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have he : Even E := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    exact signs (by nlinarith : 2 < m*n) ((ho.neg_one_pow).symm.trans
      (Monoid.pow_exponent_eq_one (-1 : (ZMod (m*n))ˣ)))
  obtain ⟨t,ht⟩ := he
  rw [← two_mul] at ht
  refine ⟨t, fun a => by rw [← ht]; exact Monoid.pow_exponent_eq_one a, ?_⟩
  have ha : ∃ a : (ZMod (m*n))ˣ, a^t ≠ 1 := by
    by_contra! h
    have hdiv : E ∣ t := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h
    have := Nat.le_of_dvd (by omega : 0 < t) hdiv
    omega
  obtain ⟨a,ha⟩ := ha
  let e := (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans
    (MulEquiv.prodUnits (M := ZMod m) (N := ZMod n))
  have en : e (-1) = (-1,-1) := by
    apply Prod.ext <;> apply Units.ext
    · change ((ZMod.chineseRemainder hc) (-1)).1 = -1
      simp
    · change ((ZMod.chineseRemainder hc) (-1)).2 = -1
      simp
  have ht' : (e a).1 ^ t ≠ 1 ∨ (e a).2 ^ t ≠ 1 := by
    by_contra! h
    apply ha
    apply e.injective
    rw [map_pow,map_one]
    exact Prod.ext h.1 h.2
  rcases ht' with h|h
  · refine ⟨e.symm ((e a).1,1),fun he => h ?_,fun he => signs hn ?_⟩
    · apply_fun e at he
      rw [map_pow,e.apply_symm_apply,map_one] at he
      exact congrArg Prod.fst he
    · apply_fun e at he
      rw [map_pow,e.apply_symm_apply,en] at he
      simpa using congrArg Prod.snd he.symm
  · refine ⟨e.symm (1,(e a).2),fun he => h ?_,fun he => signs hm ?_⟩
    · apply_fun e at he
      rw [map_pow,e.apply_symm_apply,map_one] at he
      exact congrArg Prod.snd he
    · apply_fun e at he
      rw [map_pow,e.apply_symm_apply,en] at he
      simpa using congrArg Prod.fst he.symm

def divisor (a : (ZMod D)ˣ) (r : ℕ) : ℕ :=
  Nat.gcd D ((a^(r/2)).val.val - 1)

def proper (D g : ℕ) : Prop := 1 < g ∧ g < D ∧ g ∣ D

instance properDecidable (D g : ℕ) : Decidable (proper D g) := by
  unfold proper; infer_instance

variable [NeZero D]

theorem from_root (hD : 1 < D) (x : (ZMod D)ˣ) (hx : x^2 = 1)
    (hp : x ≠ 1) (hm : x ≠ -1) : proper D (Nat.gcd D (x.val.val - 1)) := by
  have : Fact (1 < D) := ⟨hD⟩
  have hn : 0 < x.val.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr x.ne_zero)
  apply Period.factor hD
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hn),
      Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one, ← Units.val_pow_eq_pow_val, hx]
    simp
  · intro h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn, Nat.cast_one, ZMod.natCast_zmod_val,
      sub_eq_zero] at h
    exact hp (Units.ext h)
  · intro h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
      add_eq_zero_iff_eq_neg] at h
    exact hm (Units.ext h)

/-- The exponent t is used only in the proof. The algorithm uses the measured order. -/
theorem from_order (hD : 1 < D) {t : ℕ} (a : (ZMod D)ˣ)
    (he : a^(2*t) = 1) (hp : a^t ≠ 1) (hm : a^t ≠ -1) :
    proper D (divisor a (orderOf a)) := by
  have hd := orderOf_dvd_of_pow_eq_one he
  have hev : 2 ∣ orderOf a := by
    by_contra h
    have ho : Odd (orderOf a) := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    exact hp (orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd))
  have ht : orderOf a / 2 ∣ t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (by rwa [Nat.mul_div_cancel' hev])
  apply from_root hD
  · rw [← pow_mul, Nat.div_mul_cancel hev, pow_orderOf_eq_one]
  · intro h
    exact hp (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans ht))
  · intro h
    obtain ⟨j,rfl⟩ := ht
    rw [pow_mul,h] at hp hm
    rcases Nat.even_or_odd j with he | ho
    · exact hp he.neg_one_pow
    · exact hm ho.neg_one_pow

theorem partners (hD : 2 < D) (ho : Odd D) (hp : ¬ IsPrimePow D) :
    ∃ b : (ZMod D)ˣ, ∀ a : (ZMod D)ˣ,
      proper D (divisor a (orderOf a)) ∨ proper D (divisor (b*a) (orderOf (b*a))) := by
  obtain ⟨m,n,hm,hn,hc,h⟩ := odd_split hD ho hp
  subst D
  obtain ⟨t,ht,b,hb,hb'⟩ := mixed hm hn hc
  have h1 : 1 < m*n := by omega
  refine ⟨b, fun a => ?_⟩
  by_cases hs : a^t = 1
  · right
    apply from_order h1 _ (ht _)
    · rwa [mul_pow, hs, mul_one]
    · rwa [mul_pow, hs, mul_one]
  by_cases hg : a^t = -1
  · right
    apply from_order h1 _ (ht _)
    · rw [mul_pow, hg, mul_neg, mul_one, ne_eq, neg_eq_iff_eq_neg]
      exact hb'
    · rw [mul_pow, hg, mul_neg, mul_one, ne_eq, neg_inj]
      exact hb
  exact Or.inl (from_order h1 a (ht a) hs hg)

def success (d n : ℕ) (a : (ZMod D)ˣ) :=
  ∑ k : Fin (2^n), if proper D (divisor a (guess n k.val a)) then prob d n a k else 0

theorem success_bounds (d n : ℕ) (a : (ZMod D)ˣ) :
    0 ≤ success d n a ∧ success d n a ≤ 1 := by
  constructor
  · exact sum_nonneg fun _ _ => ite_nonneg (prob_nonneg _ _) le_rfl
  · apply le_trans _ (prob_sum d n a).le
    apply sum_le_sum
    intro k _; split
    · exact le_rfl
    · exact prob_nonneg _ _

theorem useful (hd : D ≤ 2^d) (hN : D^2 < 2^n) (a : (ZMod D)ˣ)
    (h : proper D (divisor a (orderOf a))) :
    4 / (Real.pi^2 * (d+1 : ℝ)) ≤ success d n a := by
  apply (find_order hd hN a).trans
  apply sum_le_sum
  intro k _
  split
  next he => rw [he, ite_eq_left h]
  next => exact ite_nonneg (prob_nonneg _ _) le_rfl

/-- Draw d fair bits. Reject out-of-range words and nonunits, even when gcd
would have given an immediate factor. Each unit has mass 2^(-d). -/
def attempt (D d n : ℕ) [NeZero D] : ℝ :=
  (∑ a : (ZMod D)ˣ, success d n a) / (2^d : ℕ)

theorem attempt_le (hd : D ≤ 2^d) : attempt D d n ≤ 1 := by
  rw [attempt, div_le_iff₀ (by positivity), one_mul]
  apply le_trans (sum_le_sum (s := univ) (fun a _ => (success_bounds d n (D := D) a).2))
  rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.totient_le D).trans hd

theorem attempt_ge (hD : 2 < D) (ho : Odd D) (hp : ¬ IsPrimePow D)
    (hd : D ≤ 2^d) (hb : 2^d ≤ 2*D) (hN : D^2 < 2^n) :
    1 / (Real.pi^2 * (d+1 : ℝ)^2) ≤ attempt D d n := by
  obtain ⟨b, h⟩ := partners hD ho hp
  have hs (a : (ZMod D)ˣ) : 4 / (Real.pi^2 * (d+1 : ℝ)) ≤
      success d n a + success d n (b*a) := by
    rcases h a with h|h
    · exact le_add_of_le_of_nonneg (useful hd hN _ h) (success_bounds _ _ _).1
    · exact le_add_of_nonneg_of_le (success_bounds _ _ _).1 (useful hd hN _ h)
  have ht := sum_le_sum (s := univ) fun a _ => hs a
  rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    sum_add_distrib, show ∑ a : (ZMod D)ˣ, success d n (b*a) = ∑ a, success d n a from
      Equiv.sum_comp (Equiv.mulLeft b) (success d n), ← two_mul] at ht
  rw [attempt, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_trans ?_ ht
  have hc : (↑(2^d : ℕ) : ℝ) ≤ 2 * ((d+1 : ℝ) * D.totient) := by
    exact_mod_cast hb.trans (Nat.mul_le_mul_left 2 (totient_bound (NeZero.pos D) hd))
  field_simp
  nlinarith

end
end ISM.Shor
