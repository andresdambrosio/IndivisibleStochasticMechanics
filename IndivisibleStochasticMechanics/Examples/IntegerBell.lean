/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Bell
public import IndivisibleStochasticMechanics.Examples.IntegerWalk

/-!
# A two-party integer model for CHSH

Use the sum/difference mixer of IntegerWalk on either index of one signed array.
Read the ports before transport. The composition law is an assumption. After
normalization this is a real two-qubit experiment with Z and X settings.
We derive the bound by integer arithmetic and a polynomial identity, without
calling the quantum bound. See Cirel'son (1980) and Brunner et al. (arXiv:1303.2849).
-/

@[expose] public section

namespace ISM.IntegerBell
noncomputable section

/-- The two settings and the two detector ports use the same index type. -/
abbrev Port := Fin 2
/-- Signed integers indexed by the pair of ports. -/
abbrev Pair := Port → Port → ℤ

/-- Setting zero reads directly. Setting one uses the walk's mixer. -/
def mix (x : Port) (u : Port → ℤ) (i : Port) : ℤ :=
  if x = 0 then u i else if i = 0 then u 0 + u 1 else u 0 - u 1

/-- Act on the first index, one column at a time. -/
def left (x : Port) (m : Pair) : Pair := fun i j => mix x (fun k => m k j) i

/-- Act on the second index, one row at a time. -/
def right (y : Port) (m : Pair) : Pair := fun i => mix y (m i)

/-- Separated operations can be evaluated in either order. -/
theorem commute (m : Pair) (x y : Port) :
    right y (left x m) = left x (right y m) := by
  funext i j
  simp only [left, right, mix]
  split_ifs <;> ring

/-- Change in total weight for one setting. -/
def gain (x : Port) : ℝ := if x = 0 then 1 else 2

theorem gain_pos (x : Port) : 0 < gain x := by unfold gain; split <;> norm_num

/-- Weight of the two incoming channels at one wing. -/
def mass (u : Port → ℤ) : ℝ := (u 0 : ℝ)^2 + (u 1 : ℝ)^2

theorem balance (x : Port) (u : Port → ℤ) : mass (mix x u) = gain x * mass u := by
  fin_cases x <;> simp [mass, gain, mix]; ring

/-- Weight of the entire preparation. -/
def total (m : Pair) : ℝ := mass (m 0) + mass (m 1)

theorem total_right (m : Pair) (y : Port) : total (right y m) = gain y * total m := by
  simp only [total, right, balance, mul_add]

theorem total_left (m : Pair) (x : Port) : total (left x m) = gain x * total m := by
  fin_cases x <;> simp [total, left, mass, mix, gain]; ring

/-- One source for all settings. Outcomes 0 and 1 represent +1 and −1. -/
def prob (m : Pair) (x y : Port) (ij : Port × Port) : ℝ :=
  (right y (left x m) ij.1 ij.2 : ℝ)^2 / (gain y * (gain x * total m))

theorem law {m : Pair} (hm : 0 < total m) (x y : Port) : IsProbDist (prob m x y) := by
  have h := mul_pos (gain_pos y) (mul_pos (gain_pos x) hm)
  constructor
  · exact fun _ => div_nonneg (sq_nonneg _) h.le
  · unfold prob
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    change total (right y (left x m)) / _ = _
    rw [total_right, total_left, div_self h.ne']

theorem alice (m : Pair) (x y i : Port) :
    ∑ j, prob m x y (i,j) = mass (left x m i) / (gain x * total m) := by
  unfold prob
  rw [← Finset.sum_div, Fin.sum_univ_two]
  change mass (mix y (left x m i)) / _ = _
  rw [balance, mul_div_mul_left _ _ (gain_pos y).ne']

theorem bob (m : Pair) (x y j : Port) :
    ∑ i, prob m x y (i,j) = mass (fun i => right y m i j) / (gain y * total m) := by
  unfold prob
  rw [← Finset.sum_div, Fin.sum_univ_two, commute]
  change mass (mix x (fun i => right y m i j)) / _ = _
  rw [balance, mul_left_comm (gain y), mul_div_mul_left _ _ (gain_pos x).ne']

/-- A product preparation remains a product, including the readout. -/
theorem product (u v : Port → ℤ) (x y i j : Port) :
    prob (fun a b => u a * v b) x y (i,j) =
      ((mix x u i : ℝ)^2 / (gain x * mass u)) *
      ((mix y v j : ℝ)^2 / (gain y * mass v)) := by
  have h : right y (left x (fun a b => u a * v b)) i j = mix x u i * mix y v j := by
    simp only [right, left, mix]
    split_ifs <;> ring
  have ht : total (fun a b => u a * v b) = mass u * mass v := by
    simp [total, mass]; ring
  rw [prob, h, ht, Int.cast_mul, mul_pow, div_mul_div_comm, mul_mul_mul_comm]
  ring

/-- Correlation from the four joint probabilities. -/
def corr (P : Port → Port → Port × Port → ℝ) (x y : Port) : ℝ :=
  P x y (0,0) + P x y (1,1) - P x y (0,1) - P x y (1,0)

/-- Reduction of CHSH to two combinations of the four source entries. -/
theorem score (m : Pair) :
    let u := m 0 0 - m 1 1
    let v := m 0 1 + m 1 0
    chsh (corr (prob m)) = (↑(u^2 + 2*u*v - v^2 : ℤ) : ℝ) / total m := by
  intro u v
  simp [chsh, corr, prob, right, left, mix, gain, u, v, div_mul_eq_div_div]
  ring

theorem quadratic_bound (u v : ℝ) :
    |u^2 + 2*u*v - v^2| ≤ Real.sqrt 2 * (u^2 + v^2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, hs]
  nlinarith only [sq_nonneg (u^2 - 2*u*v - v^2)]

/-- Tsirelson's bound for this composition law. Every finite integer input
has rational score, so equality is impossible. -/
theorem strict {m : Pair} (hm : 0 < total m) :
    |chsh (corr (prob m))| < 2 * Real.sqrt 2 := by
  let u := m 0 0 - m 1 1
  let v := m 0 1 + m 1 0
  let r := u^2 + 2*u*v - v^2
  rw [score, abs_div, abs_of_pos hm]
  change |(r : ℝ)| / total m < _
  apply lt_of_le_of_ne
  · rw [div_le_iff₀ hm]
    have h : (u : ℝ)^2 + (v : ℝ)^2 ≤ 2 * total m := by
      simp only [u, v, total, mass, Int.cast_add, Int.cast_sub]
      nlinarith only [sq_nonneg ((m 0 0 : ℝ) + m 1 1), sq_nonneg ((m 0 1 : ℝ) - m 1 0)]
    have he : (r : ℝ) = (u : ℝ)^2 + 2*u*v - (v : ℝ)^2 := by simp [r]
    rw [he]
    exact (quadratic_bound u v).trans ((mul_le_mul_of_nonneg_left h
      (Real.sqrt_nonneg _)).trans_eq (by ring))
  · intro e
    apply irrational_sqrt_two.ne_rational |r|
      (2 * ((m 0 0)^2 + (m 0 1)^2 + ((m 1 0)^2 + (m 1 1)^2)))
    rw [Int.cast_abs, Int.cast_mul, Int.cast_ofNat]
    push_cast
    change Real.sqrt 2 = |(r : ℝ)| / (2 * total m)
    rw [mul_comm, div_mul_eq_div_div, e]
    ring

/-- A common signed source, fixed before the two setting choices. -/
def source (p q : ℤ) : Pair := ![![p,q], ![q,-p]]

theorem source_total (p q : ℤ) :
    total (source p q) = 2 * ((p : ℝ)^2 + (q : ℝ)^2) := by
  simp [source, total, mass]; ring

theorem source_score (p q : ℤ) :
    chsh (corr (prob (source p q))) =
      2 * ((p : ℝ)^2 + 2*p*q - (q : ℝ)^2) / ((p : ℝ)^2 + (q : ℝ)^2) := by
  rw [score, source_total]
  simp [source, div_mul_eq_div_div]
  ring

theorem witness : chsh (corr (prob (source 5 2))) = 82 / 29 := by
  rw [source_score]
  norm_num

theorem no_local {Λ : Type*} [Fintype Λ] (L : LHVModel Λ) :
    L.corr ≠ corr (prob (source 5 2)) := by
  intro e
  have h := L.abs_chsh_corr_le_two
  rw [e, witness] at h
  norm_num at h

/-- A preparation sequence with Pell residual of absolute value one. -/
def seeds : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => let (p,q) := seeds n; (2*p+q,p)

theorem seeds_spec (n : ℕ) :
    let (p,q) := seeds n
    (n : ℤ)+1 ≤ p ∧ 0 ≤ q ∧ (p^2 - 2*p*q - q^2)^2 = 1 := by
  induction n with
  | zero => norm_num [seeds]
  | succ n ih =>
    simp only [seeds] at *
    obtain ⟨hp,hq,h⟩ := ih
    exact ⟨by omega, by omega, by linarith only [h]⟩

theorem gap (p q : ℤ) (h : (p^2 - 2*p*q - q^2)^2 = 1) (hp : 0 < p) :
    8 - chsh (corr (prob (source p q)))^2 =
      4 / ((p : ℝ)^2 + (q : ℝ)^2)^2 := by
  have he : ((p : ℝ)^2 - 2*p*q - (q : ℝ)^2)^2 = 1 := by exact_mod_cast h
  rw [source_score]
  field_simp
  linarith only [he]

/-- No smaller constant bounds all the scores of finite signed sources. -/
theorem sharp : IsLUB {s : ℝ | ∃ m : Pair, 0 < total m ∧ s = |chsh (corr (prob m))|}
    (2 * Real.sqrt 2) := by
  constructor
  · rintro _ ⟨m,hm,rfl⟩
    exact (strict hm).le
  intro c hc
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc
    (show |chsh (corr (prob (source 5 2)))| ∈ _ from
      ⟨source 5 2, by rw [source_total]; norm_num, rfl⟩))
  by_contra! h
  have hd : 0 < 8 - c^2 := by
    nlinarith [sq_lt_sq' (show -(2 * Real.sqrt 2) < c by
      have hs : 0 < Real.sqrt 2 := by positivity
      linarith) h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / (8-c^2))
  obtain ⟨p,q,he⟩ : ∃ p q, seeds n = (p,q) := ⟨_,_,rfl⟩
  have hs := seeds_spec n
  rw [he] at hs
  obtain ⟨hp,_,hr⟩ := hs
  have hp' : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hN : (n : ℝ) < (p : ℝ)^2 + (q : ℝ)^2 := by
    nlinarith [sq_nonneg ((p : ℝ)-1), sq_nonneg (q : ℝ)]
  have hN' : (n : ℝ) < ((p : ℝ)^2 + (q : ℝ)^2)^2 := by
    nlinarith [sq_nonneg ((p : ℝ)-1), sq_nonneg (q : ℝ),
      sq_nonneg ((p : ℝ)^2 + (q : ℝ)^2 - 1)]
  have hgap : 8 - chsh (corr (prob (source p q)))^2 < 8 - c^2 := by
    rw [gap p q hr (by omega), div_lt_iff₀ (by exact lt_of_le_of_lt (by positivity) hN')]
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp (hn.trans hN')
  have hm : 0 < total (source p q) := by
    rw [source_total]
    exact mul_pos (by norm_num) ((Nat.cast_nonneg n).trans_lt hN)
  have hb : |chsh (corr (prob (source p q)))| ≤ c := hc ⟨source p q,hm,rfl⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hsq
  linarith

/-- A source interaction. The second row undergoes a signed exchange. -/
def couple (m : Pair) : Pair := ![m 0, ![m 1 1, -m 1 0]]

theorem couple_total (m : Pair) : total (couple m) = total m := by
  simp [total, mass, couple]; ring

theorem prepare (p q : ℤ) :
    couple (fun i j => (![1,1] : Port → ℤ) i * ![p,q] j) = source p q := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [couple, source]

/-- Neither observer alone can learn the source parameters with these controls. -/
theorem uniform (p q : ℤ) (h : 0 < total (source p q)) (x y i : Port) :
    (∑ j, prob (source p q) x y (i,j)) = 1/2 ∧
    (∑ j, prob (source p q) x y (j,i)) = 1/2 := by
  rw [alice, bob, div_eq_iff (mul_pos (gain_pos x) h).ne',
    div_eq_iff (mul_pos (gain_pos y) h).ne', source_total]
  constructor
  · fin_cases x <;> fin_cases i <;> simp [mass, left, mix, gain, source] <;> ring
  · fin_cases y <;> fin_cases i <;> simp [mass, right, mix, gain, source] <;> ring

/-- Even the full unmixed law can miss a sign that a joint comparison recovers. -/
theorem sign_memory :
    prob (source 1 1) 0 0 = prob (source 1 (-1)) 0 0 ∧
    corr (prob (source 1 1)) 0 1 = 1 ∧ corr (prob (source 1 (-1))) 0 1 = -1 := by
  constructor
  · funext ij
    obtain ⟨i,j⟩ := ij
    fin_cases i <;> fin_cases j <;>
      norm_num [prob, source_total, gain, source, left, right, mix, total, mass]
  · norm_num [corr, prob, source_total, gain, left, right, mix, source, total, mass]

/-- One setting-independent hidden law with conditionally independent local
responses implies the classical bound. Bell (1964), CHSH (1969). -/
theorem classical_bound {Λ : Type*} [Fintype Λ] (μ : Λ → ℝ) (hμ : IsProbDist μ)
    (A B : Port → Λ → Port → ℝ) (hA : ∀ x l, IsProbDist (A x l))
    (hB : ∀ y l, IsProbDist (B y l))
    (P : Port → Port → Port × Port → ℝ)
    (factor : ∀ x y i j, P x y (i,j) = ∑ l, μ l * (A x l i * B y l j)) :
    |chsh (corr P)| ≤ 2 := by
  have hj (p : Port → ℝ) (hp : IsProbDist p) : |p 0 - p 1| ≤ 1 := by
    have h := hp.sum_eq_one
    rw [Fin.sum_univ_two] at h
    rw [abs_le]
    constructor <;> linarith [hp.nonneg 0, hp.nonneg 1]
  let L : LHVModel Λ := ⟨μ, hμ, fun x l => A x l 0 - A x l 1,
    fun y l => B y l 0 - B y l 1, fun x l => hj _ (hA x l), fun y l => hj _ (hB y l)⟩
  have he : corr P = L.corr := by
    funext x y
    simp only [corr, factor, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      LHVModel.corr, L]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact L.abs_chsh_corr_le_two

/-- Popescu and Rohrlich (1994), with the bit convention for output signs. -/
def pr (x y : Port) (ij : Port × Port) : ℝ :=
  if ij.1 + ij.2 = x*y then 1/2 else 0

theorem pr_law (x y : Port) : IsProbDist (pr x y) := by
  constructor
  · intro ij
    unfold pr
    split <;> norm_num
  · rw [Fintype.sum_prod_type]
    fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_two, pr, Fin.reduceAdd]

theorem pr_uniform (x y i : Port) :
    (∑ j, pr x y (i,j)) = 1/2 ∧ (∑ j, pr x y (j,i)) = 1/2 := by
  fin_cases x <;> fin_cases y <;> fin_cases i <;>
    norm_num [Fin.sum_univ_two, pr, Fin.reduceAdd]

theorem pr_score : chsh (corr pr) = 4 := by
  norm_num [chsh, corr, pr, Fin.reduceAdd]

theorem pr_excluded {E : Port → Port → ℝ} (h : |chsh E| ≤ 2 * Real.sqrt 2) :
    E ≠ corr pr := by
  intro he
  rw [he, pr_score, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]


/-- All sixteen entries of the rational violation. The pair of numbers
in each case gives the probability of each equal and each unequal outcome. -/
theorem tables (x y i j : Port) :
    prob (source 5 2) x y (i,j) =
      if x = 0 ∧ y = 0 then (if i = j then 25/58 else 4/58)
      else if x = 1 ∧ y = 1 then (if i = j then 4/58 else 25/58)
      else (if i = j then 49/116 else 9/116) := by
  fin_cases x <;> fin_cases y <;> fin_cases i <;> fin_cases j <;>
    norm_num [prob, gain, left, right, mix, source, total, mass]

/-- With only an equal or single occupied input port on the second wing,
the same interaction and readouts cannot violate CHSH. -/
theorem restricted (p q : ℤ) (h : p = 0 ∨ q = 0 ∨ p = q ∨ p = -q) :
    |chsh (corr (prob (source p q)))| ≤ 2 := by
  rw [source_score]
  by_cases hz : (p : ℝ)^2 + (q : ℝ)^2 = 0
  · rw [hz, div_zero, abs_zero]; norm_num
  have ht := lt_of_le_of_ne (by positivity : 0 ≤ (p : ℝ)^2 + (q : ℝ)^2) (Ne.symm hz)
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
  rcases h with h|h|h|h <;> rw [h] <;> push_cast <;> constructor <;> nlinarith

/-- Repeating the original mixer on a single occupied input before this
specific source interaction does not supply the required imbalance. -/
theorem from_basis (n : ℕ) :
    let v := (mix 1)^[n] ![1,0]
    |chsh (corr (prob (source (v 0) (v 1))))| ≤ 2 := by
  intro v
  apply restricted
  suffices v 1 = 0 ∨ v 0 = v 1 by tauto
  unfold v
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · right; simp [mix, h]
    · left; simp [mix, h]

end
end ISM.IntegerBell
