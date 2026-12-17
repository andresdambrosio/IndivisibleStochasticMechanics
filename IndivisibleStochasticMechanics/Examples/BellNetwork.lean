/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.WalkSource

/-!
# Two independent walk sources and a central Bell measurement

Branciard, Rosset, Gisin and Pironio (2012), arXiv:1112.4502, §§II–III,
especially Eqs. (21)–(23). We implement their four-output scenario with
integer walk preparations and compare joint and pairwise computations.
-/

@[expose] public section

namespace ISM.BellNetwork
open IntegerBell

abbrev Bits := Port × Port
abbrev Data := Port × Bits × Port
abbrev Table := Port → Port → Data → ℝ

/-- A visible sign. -/
def s (i : Port) : ℤ := if i = 0 then 1 else -1

/-- The first two labels give weight two to the pulse. The other three
use all the sites after three walk steps, of total weight eight. -/
def seed (l : Fin 5) : Pair :=
  WalkSource.block (if l.val < 2 then (1,0) else WalkSource.walk 3 3 (l.val - 2 : ℕ))

def row (x i : Port) (l : Fin 5) : Port → ℤ := left x (seed l) i

/-- A joint array on the two central ports after choosing the outer rows. -/
def joint (x z a c : Port) (l r : Fin 5) : Pair :=
  fun i j => row x a l i * row z c r j

/-- Output bits are the parity and the sum/difference channel. -/
def center (m : Pair) (b : Bits) : ℤ :=
  m 0 b.1 + s b.2 * m 1 (b.1 + 1)

def counts (x z : Port) (o : Data) : ℤ :=
  ∑ l, ∑ r, (center (joint x z o.1 o.2.2 l r) o.2.1)^2

/-- The three signed moments of an outer row over the source labels. -/
def moments (x i : Port) : ℤ × ℤ × ℤ :=
  (∑ l, ((row x i l 0)^2 + (row x i l 1)^2),
   ∑ l, ((row x i l 0)^2 - (row x i l 1)^2),
   ∑ l, 2 * row x i l 0 * row x i l 1)

theorem values (x i : Port) :
    moments x i = (10 * 2^x.val, 6 * 2^x.val * s i, 6 * 2^x.val * s i * s x) := by
  fin_cases x <;> fin_cases i <;> decide

/-- The same central readout can be contracted using only three numbers
from each pair. This identity holds for arbitrary signed input rows. -/
theorem contract (u v : Port → ℤ) (b : Bits) :
    2 * (center (fun i j => u i * v j) b)^2 =
      (u 0^2 + u 1^2) * (v 0^2 + v 1^2) +
      s b.1 * ((u 0^2 - u 1^2) * (v 0^2 - v 1^2)) +
      s b.2 * ((2 * u 0 * u 1) * (2 * v 0 * v 1)) := by
  obtain ⟨j,k⟩ := b
  fin_cases j <;> fin_cases k <;> norm_num [center, s, Fin.reduceAdd] <;> ring

theorem pairwise (x z a c : Port) (b : Bits) :
    2 * counts x z (a,b,c) =
      (moments x a).1 * (moments z c).1 +
      s b.1 * ((moments x a).2.1 * (moments z c).2.1) +
      s b.2 * ((moments x a).2.2 * (moments z c).2.2) := by
  unfold counts joint
  simp only [Finset.mul_sum, contract]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, moments]

noncomputable section

/-- Two source weights of 20 and one central mixer with gain 2. -/
def read : Table := fun x z o =>
  (counts x z o : ℝ) / (800 * 2^x.val * 2^z.val)

/-- Balanced family, with v equal to half the visibility of Branciard et al. -/
def family (v : ℝ) : Table := fun x z o =>
  (1 + v * s o.1 * s o.2.2 * (s o.2.1.1 + (s x : ℝ) * s z * s o.2.1.2)) / 16

theorem table : read = family (9/25) := by
  funext x z ⟨a,b,c⟩
  have h := pairwise x z a c b
  rw [values, values] at h
  have e := congrArg (Int.cast (R := ℝ)) h
  push_cast at e
  unfold read family
  field_simp
  linarith

theorem endpoints (v : ℝ) (x z a c : Port) :
    ∑ b, family v x z (a,b,c) = 1/4 := by
  simp only [family, Fintype.sum_prod_type, Fin.sum_univ_two,
    show s 0 = 1 from rfl, show s 1 = -1 from rfl]
  ring

theorem left_center (v : ℝ) (x z a : Port) (b : Bits) :
    ∑ c, family v x z (a,b,c) = 1/8 := by
  simp only [family, Fin.sum_univ_two,
    show s 0 = 1 from rfl, show s 1 = -1 from rfl]
  ring

theorem right_center (v : ℝ) (x z c : Port) (b : Bits) :
    ∑ a, family v x z (a,b,c) = 1/8 := by
  simp only [family, Fin.sum_univ_two,
    show s 0 = 1 from rfl, show s 1 = -1 from rfl]
  ring

theorem law (x z : Port) : IsProbDist (read x z) := by
  constructor
  · intro o
    unfold read counts
    positivity
  · rw [table, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Bits) (α₂ := Port), left_center]
    norm_num [Bits, Port]

/-- The two signed functions of a single four-valued central outcome. -/
def bit (y : Port) (b : Bits) : ℝ := if y = 0 then s b.1 else s b.2

def phase (y x : Port) : ℝ := if y = 0 then 1 else s x

/-- I for y = 0, J for y = 1. Both use all trials. -/
def test (P : Table) (y : Port) : ℝ :=
  ∑ x, ∑ z, ∑ a, ∑ b, ∑ c,
    phase y x * phase y z * s a * bit y b * s c * P x z (a,b,c) / 4

theorem scores (v : ℝ) (y : Port) : test (family v) y = v := by
  fin_cases y <;>
    norm_num [test, family, Fintype.sum_prod_type, Fin.sum_univ_two, phase, bit, s] <;> ring

/-- Fourier coefficient of a binary outer response. -/
def coeff (A : Port → Port → ℝ) (y : Port) : ℝ :=
  ((A 0 0 - A 0 1) + phase y 1 * (A 1 0 - A 1 1)) / 2

theorem budget (A : Port → Port → ℝ) (h : ∀ x, IsProbDist (A x)) :
    |coeff A 0| + |coeff A 1| ≤ 1 := by
  have e (x : Port) := (h x).sum_eq_one
  simp only [Fin.sum_univ_two] at e
  norm_num [coeff, phase, s]
  rw [abs_eq_max_neg, abs_eq_max_neg]
  have h0 := (h 0).nonneg
  have h1 := (h 1).nonneg
  simp only [max_def]
  split_ifs <;> linarith [h0 0, h0 1, h1 0, h1 1, e 0, e 1]

theorem test_product (w : ℝ) (A C : Port → Port → ℝ) (B : Bits → ℝ) (y : Port) :
    test (fun x z o => w * (A x o.1 * B o.2.1 * C z o.2.2)) y =
      w * (coeff A y * (∑ b, bit y b * B b) * coeff C y) := by
  unfold test
  simp only [← Finset.sum_div]
  simp only [Fin.sum_univ_two,
    show s 0 = 1 from rfl, show s 1 = -1 from rfl,
    show phase y 0 = 1 by simp [phase, s], coeff]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem test_sum {ι : Type*} [Fintype ι] (f : ι → Table) (y : Port) :
    test (fun x z o => ∑ i, f i x z o) y = ∑ i, test (f i) y := by
  simp only [test, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_div,
    Finset.sum_add_distrib]

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Independent sources and separate responses. The center sees both labels
and neither setting. All distributions must be normalized in the bound. -/
def network (μ : L → ℝ) (ν : R → ℝ) (A : L → Port → Port → ℝ)
    (B : L → R → Bits → ℝ) (C : R → Port → Port → ℝ) : Table :=
  fun x z o => ∑ l, ∑ r, (μ l * ν r) * (A l x o.1 * B l r o.2.1 * C r z o.2.2)

def cost (μ : L → ℝ) (A : L → Port → Port → ℝ) (y : Port) : ℝ :=
  ∑ l, μ l * |coeff (A l) y|

theorem cost_le (μ : L → ℝ) (A : L → Port → Port → ℝ) (hμ : IsProbDist μ)
    (hA : ∀ l x, IsProbDist (A l x)) : cost μ A 0 + cost μ A 1 ≤ 1 := by
  unfold cost
  rw [← Finset.sum_add_distrib, ← hμ.sum_eq_one]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (hμ.nonneg l) (budget _ (hA l))

theorem central_bound (p : Bits → ℝ) (hp : IsProbDist p) (y : Port) :
    |∑ b, bit y b * p b| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← hp.sum_eq_one]
  refine Finset.sum_le_sum fun b _ => ?_
  have h : |bit y b| = 1 := by unfold bit s; split_ifs <;> norm_num
  rw [abs_mul, h, one_mul, abs_of_nonneg (hp.nonneg b)]

theorem test_le (μ : L → ℝ) (ν : R → ℝ) (A : L → Port → Port → ℝ)
    (B : L → R → Bits → ℝ) (C : R → Port → Port → ℝ)
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hB : ∀ l r, IsProbDist (B l r)) (y : Port) :
    |test (network μ ν A B C) y| ≤ cost μ A y * cost ν C y := by
  let f : L → R → Table := fun l r x z o =>
    (μ l * ν r) * (A l x o.1 * B l r o.2.1 * C r z o.2.2)
  rw [show network μ ν A B C = (fun x z o => ∑ l, ∑ r, f l r x z o) from rfl,
    test_sum (fun l x z o => ∑ r, f l r x z o)]
  simp_rw [fun l => test_sum (f l)]
  unfold cost
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  dsimp only [f]
  rw [test_product, abs_mul, abs_mul, abs_of_nonneg (hμ.nonneg l),
    abs_of_nonneg (hν.nonneg r), abs_mul, abs_mul]
  calc
    _ ≤ μ l * ν r * (|coeff (A l) y| * 1 * |coeff (C r) y|) := by
      have hl := hμ.nonneg l
      have hr := hν.nonneg r
      gcongr
      exact central_bound _ (hB l r) y
    _ = _ := by ring

/-- Finite version of the four-output bilocal inequality, Eq. (23) of
Branciard et al. (2012). The square roots use the independent source laws. -/
theorem bilocal_bound (μ : L → ℝ) (ν : R → ℝ) (A : L → Port → Port → ℝ)
    (B : L → R → Bits → ℝ) (C : R → Port → Port → ℝ)
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hA : ∀ l x, IsProbDist (A l x))
    (hB : ∀ l r, IsProbDist (B l r)) (hC : ∀ r z, IsProbDist (C r z)) :
    √|test (network μ ν A B C) 0| + √|test (network μ ν A B C) 1| ≤ 1 := by
  have h (y : Port) :
      2 * √|test (network μ ν A B C) y| ≤ cost μ A y + cost ν C y := by
    have ha : 0 ≤ cost μ A y :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hμ.nonneg l) (abs_nonneg _)
    have hc : 0 ≤ cost ν C y :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hν.nonneg r) (abs_nonneg _)
    apply le_of_sq_le_sq _ (add_nonneg ha hc)
    nlinarith [Real.sq_sqrt (abs_nonneg (test (network μ ν A B C) y)),
      sq_nonneg (cost μ A y - cost ν C y), test_le μ ν A B C hμ hν hB y]
  linarith [h 0, h 1, cost_le μ A hμ hA, cost_le ν C hν hC]

theorem violation : √|test read 0| + √|test read 1| = 6/5 := by
  rw [table, scores, scores, abs_of_pos (by norm_num : (0:ℝ) < 9/25),
    show Real.sqrt (9/25) = 3/5 from (Real.sqrt_eq_iff_eq_sq (by norm_num)
      (by norm_num)).mpr (by norm_num)]
  norm_num

/-- Each outer lab receives a mode and a fair output mask. -/
def outer (l : Bits) (x a : Port) : ℝ := if l.2 = a + x*l.1 then 1 else 0

/-- Two parity modes match with probability q. The masks remain independent. -/
def prior (q : ℝ) (p : Bits × Bits) : ℝ :=
  if p.1.1 = p.2.1 then q / 8 else (1-q) / 8

/-- When modes match, bias just the corresponding central bit. -/
def relay (w : ℝ) (l r : Bits) (b : Bits) : ℝ :=
  if l.1 = r.1 then (1 + w * s l.2 * s r.2 * bit l.1 b) / 4 else 1/4

theorem outer_law (l : Bits) (x : Port) : IsProbDist (outer l x) := by
  constructor
  · intro a; unfold outer; split <;> norm_num
  · rw [Fin.sum_univ_two]
    obtain ⟨i,j⟩ := l
    fin_cases i <;> fin_cases j <;> fin_cases x <;>
      norm_num [outer, Fin.reduceAdd]

theorem prior_law {q : ℝ} (h : q ∈ Set.Icc (0 : ℝ) 1) : IsProbDist (prior q) := by
  constructor
  · intro p; unfold prior; split <;> linarith [h.1, h.2]
  · norm_num [prior, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

theorem relay_law {w : ℝ} (h : w ∈ Set.Icc (0 : ℝ) 1) (l r : Bits) :
    IsProbDist (relay w l r) := by
  constructor
  · intro b
    unfold relay bit s
    split_ifs <;> push_cast <;> linarith [h.1, h.2]
  · by_cases he : l.1 = r.1
    · have e : ∑ b, bit r.1 b = 0 := by
        unfold bit
        split <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, s]
      simp only [relay, he, ite_true, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, e]
      norm_num [Bits, Port]
    · norm_num [relay, he, Bits, Port]

/-- A single common variable consists of two possibly correlated labels.
Each output depends only on the locally available label(s) and setting. -/
def linked (q w : ℝ) : Table := fun x z o =>
  ∑ p, prior q p * (outer p.1 x o.1 * relay w p.1 p.2 o.2.1 * outer p.2 z o.2.2)

theorem linked_eq (q w : ℝ) : linked q w = family (q*w/2) := by
  funext x z ⟨a,b,c⟩
  have sign (i j : Port) : (s (i+j) : ℝ) = s i * (s j : ℝ) := by
    fin_cases i <;> fin_cases j <;> norm_num [s, Fin.reduceAdd]
  have drop (u i : Port) (f : Bits → ℝ) : (∑ l, outer l u i * f l) =
      ∑ j : Port, f (j,i+u*j) := by
    rw [Fintype.sum_prod_type]
    simp [outer, ite_mul]
  have e (l r : Bits) :
      prior q (l,r) * (outer l x a * relay w l r b * outer r z c) =
      outer l x a * (outer r z c * (prior q (l,r) * relay w l r b)) := by ring
  rw [linked, Fintype.sum_prod_type]
  simp only [e, ← Finset.mul_sum, drop]
  simp only [Fin.sum_univ_two, prior, relay, bit, family, mul_zero, mul_one,
    sign, show s 0 = 1 from rfl]
  norm_num
  ring

theorem common : read = linked 1 (18/25) := by
  rw [linked_eq, table]
  norm_num

theorem fair : IsProbDist (fun _ : Bits => (1:ℝ)/4) := by
  constructor
  · intro; norm_num
  · norm_num [Bits, Port]

theorem independent (w : ℝ) :
    linked (1/2) w = network (fun _ : Bits => 1/4) (fun _ => 1/4) outer (relay w) outer := by
  funext x z o
  have e (p : Bits × Bits) : prior (1/2) p = (1/4)*(1/4) := by
    unfold prior; split <;> norm_num
  simp only [linked, network, Fintype.sum_prod_type (α₁ := Bits) (α₂ := Bits), e]

/-- Finite bilocal simulation of the full table, including all central outcomes. -/
def Bilocal (P : Table) : Prop :=
  ∃ L R : Type, ∃ _ : Fintype L, ∃ _ : Fintype R,
    ∃ (μ : L → ℝ) (ν : R → ℝ) (A : L → Port → Port → ℝ)
      (B : L → R → Bits → ℝ) (C : R → Port → Port → ℝ),
      IsProbDist μ ∧ IsProbDist ν ∧ (∀ l x, IsProbDist (A l x)) ∧
      (∀ l r, IsProbDist (B l r)) ∧ (∀ r z, IsProbDist (C r z)) ∧
      P = network μ ν A B C

theorem bilocal_iff {v : ℝ} (hv : 0 ≤ v) : Bilocal (family v) ↔ v ≤ 1/4 := by
  constructor
  · rintro ⟨L,R,_,_,μ,ν,A,B,C,hμ,hν,hA,hB,hC,e⟩
    have h := bilocal_bound μ ν A B C hμ hν hA hB hC
    rw [← e, scores, scores, abs_of_nonneg hv] at h
    nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v]
  · intro h
    refine ⟨Bits, Bits, inferInstance, inferInstance, _, _, outer, relay (4*v), outer,
      fair, fair, outer_law, relay_law ⟨by linarith, by linarith⟩, outer_law, ?_⟩
    rw [← independent, linked_eq, show 1/2 * (4*v) / 2 = v by ring]

theorem not_bilocal : ¬ Bilocal read := by
  rw [table, bilocal_iff (by norm_num)]
  norm_num

/-- Replace the two central bits together by fresh fair bits with
probability r, keeping both outside records in every trial. -/
def randomize (P : Table) (r : ℝ) : Table := fun x z o =>
  (1-r) * P x z o + r * (∑ b, P x z (o.1,b,o.2.2)) / 4

theorem noise_threshold {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Bilocal (randomize read r) ↔ 11/36 ≤ r := by
  have e : randomize read r = family ((1-r)*(9/25)) := by
    funext x z o
    rw [randomize, table, endpoints]
    unfold family
    ring
  rw [e, bilocal_iff (by linarith [hr.2])]
  constructor <;> intro h <;> linarith

/-- Phase reversal on one incoming central wire. -/
def flip (m : Pair) : Pair := fun i j => s i * m i j

theorem same_weights (m : Pair) (i j : Port) : (flip m i j)^2 = (m i j)^2 := by
  unfold flip s
  split <;> ring

theorem swap (m : Pair) (b : Bits) : center (flip m) b = center m (b.1,b.2+1) := by
  obtain ⟨i,j⟩ := b
  fin_cases j <;> norm_num [center, flip, s, Fin.reduceAdd]

/-- Changing signs alone distinguishes the two experiments even with all
labels, central ports and outside settings resolved in the input weights. -/
theorem memory : read 0 0 (0,(0,0),0) = 43/400 ∧
    (↑(∑ l, ∑ r, (center (flip (joint 0 0 0 0 l r)) (0,0))^2) : ℝ) / 800 = 1/16 := by
  constructor
  · rw [table]
    norm_num [family, s]
  · simp_rw [swap]
    have h := congrFun (congrFun (congrFun table 0) 0) (0,(0,1),0)
    norm_num [read, family, counts, s] at h
    simpa using h

/-- Total mass of the central transformation. -/
theorem central_mass (m : Pair) :
    ∑ b, center m b ^ 2 = 2 * ∑ i, ∑ j, m i j ^ 2 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, center, s, Fin.reduceAdd]
  ring

/-- Probability of each of the five source labels before the settings. -/
def weight (l : Fin 5) : ℝ := (↑(∑ i, ∑ j, seed l i j ^ 2) : ℝ) / 20

theorem weight_law : IsProbDist weight := by
  constructor
  · intro l; unfold weight; positivity
  · unfold weight
    rw [← Finset.sum_div, ← Int.cast_sum,
      show ∑ l, ∑ i, ∑ j, seed l i j ^ 2 = 20 by decide]
    norm_num

theorem row_total (x : Port) (l : Fin 5) :
    ∑ a, ∑ i, (row x a l i)^2 = 2^x.val * ∑ a, ∑ i, seed l a i ^ 2 := by
  fin_cases x <;> norm_num [Fin.sum_univ_two, row, left, mix]
  ring

/-- The normalized source label law factors for every choice of settings. -/
theorem independent_labels (x z : Port) (l r : Fin 5) :
    (↑(∑ a, ∑ c, ∑ b, center (joint x z a c l r) b ^ 2) : ℝ) /
      (800 * 2^x.val * 2^z.val) = weight l * weight r := by
  simp only [central_mass, joint, mul_pow]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, row_total, weight]
  push_cast
  field_simp
  ring

end
end ISM.BellNetwork
