/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.WalkSource

/-!
# Opposite shifts and a reversible port record

Two aligned periodic tracks share one spatial coordinate. A block of the
WalkSource preparation leaves the origin with one extra record bit on Bob's
side. Opposite shifts move each wing by one site without mixing its ports.
The transport law is an input. Causal locality remains a separate question.
For the measurement model see ch. 10 and Zurek (2003), Rev. Mod. Phys. 75, 715.
-/

@[expose] public section

namespace ISM.BellFlight
open IntegerBell

variable {L : ℕ}

/-- One signed array per pair of sites and value of Bob's record bit. -/
abbrev Packet (L : ℕ) := ZMod L × ZMod L → Port → Pair

/-- A single source block is emitted at the common origin with a clean bit. -/
def launch (L : ℕ) (m : Pair) : Packet L :=
  fun z r => if z = 0 ∧ r = 0 then m else 0

/-- The two inverse lookups for a simultaneous step. -/
def tick (u : Packet L) : Packet L := fun z => u (z.1 + 1, z.2 - 1)

theorem flight (u : Packet L) (k : ℕ) (z : ZMod L × ZMod L) :
    tick^[k] u z = u (z.1 + k, z.2 - k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', tick, ih]
    push_cast
    congr 2 <;> ring

theorem location (m : Pair) (k : ℕ) (z : ZMod L × ZMod L) (r : Port) :
    tick^[k] (launch L m) z r =
      if z = (-(k : ZMod L), (k : ZMod L)) ∧ r = 0 then m else 0 := by
  rw [flight, launch]
  simp [Prod.ext_iff, add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- A controlled flip of the bit, targeting only Bob's record. -/
def mark (u : Packet L) : Packet L := fun z r i j => u z (r+j) i j

theorem undo (u : Packet L) : mark (mark u) = u := by
  funext z r i j
  have h : r+j+j = r := by revert r j; decide
  simp [mark, h]

theorem mark_flight (u : Packet L) (k : ℕ) : mark (tick^[k] u) = tick^[k] (mark u) := by
  funext z r i j
  simp only [mark, flight]

/-- Unobserved positions and bit remain distinct until after squaring. -/
def ports [NeZero L] (u : Packet L) (x y : Port) (ij : Port × Port) : ℤ :=
  ∑ z, ∑ r, (right y (left x (u z r)) ij.1 ij.2)^2

theorem order_independent [NeZero L] (u : Packet L) (x y : Port) (ij : Port × Port) :
    ports u x y ij = ∑ z, ∑ r, (left x (right y (u z r)) ij.1 ij.2)^2 := by
  simp only [ports, commute]

theorem ports_tick [NeZero L] (u : Packet L) (x y : Port) (ij : Port × Port) :
    ports (tick u) x y ij = ports u x y ij := by
  let e := Equiv.prodCongr (Equiv.addRight (1 : ZMod L)) (Equiv.subRight (1 : ZMod L))
  exact Equiv.sum_comp e (fun z => ∑ r, (right y (left x (u z r)) ij.1 ij.2)^2)

theorem ports_flight [NeZero L] (u : Packet L) (k : ℕ) (x y : Port) (ij : Port × Port) :
    ports (tick^[k] u) x y ij = ports u x y ij := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ports_tick, ih]

theorem clean (L : ℕ) [NeZero L] (m : Pair) (x y : Port) (ij : Port × Port) :
    ports (launch L m) x y ij = (right y (left x m) ij.1 ij.2)^2 := by
  unfold ports
  rw [Finset.sum_eq_single 0]
  · rw [Fin.sum_univ_two]
    simp [launch, right, left, mix]
  · intro z _ hz
    simp [launch, hz, right, left, mix]
  · simp

theorem marked (L : ℕ) [NeZero L] (m : Pair) (x y : Port) (ij : Port × Port) :
    ports (mark (launch L m)) x y ij =
      if y = 0 then (left x m ij.1 ij.2)^2
      else (left x m ij.1 0)^2 + (left x m ij.1 1)^2 := by
  unfold ports
  rw [Finset.sum_eq_single 0]
  · rw [Fin.sum_univ_two]
    obtain ⟨i,j⟩ := ij
    fin_cases y <;> fin_cases j <;>
      simp [mark, launch, right, left, mix, Fin.reduceAdd]
  · intro z _ hz
    simp [mark, launch, hz, right, left, mix]
  · simp

/-- Shorter arc between the aligned detector coordinates after k steps. -/
def separation (L k : ℕ) [NeZero L] : ℕ :=
  let d := ((k : ZMod L) - (-(k : ZMod L))).val
  min d (L-d)

theorem distance (k : ℕ) [NeZero L] (h : 4*k ≤ L) : separation L k = 2*k := by
  have hl := NeZero.ne L
  unfold separation
  rw [show (k : ZMod L) - (-(k : ZMod L)) = ↑(2*k : ℕ) by push_cast; ring,
    ZMod.val_natCast_of_lt (by omega)]
  dsimp
  omega

/-- Both ports of either wing follow the same path. The optional copy into
the bit is performed after preparation, before the settings are selected. -/
def route (L k : ℕ) (record : Bool) (m : Pair) : Packet L :=
  tick^[k] (if record then mark (launch L m) else launch L m)

theorem reverse_record (L k : ℕ) (m : Pair) :
    mark (route L k true m) = route L k false m := by
  simp only [route, ite_true, Bool.false_eq_true, ite_false, mark_flight, undo]

noncomputable section

/-- The auxiliary source site is kept separate from the two flight coordinates.
Every output position, record and source label contributes. -/
def observe [NeZero L] (N t : ℕ) [NeZero N] (f : Pair → Packet L)
    (x y : Port) (ij : Port × Port) : ℝ :=
  ∑ z, (ports (f (WalkSource.block (WalkSource.walk N t z))) x y ij : ℝ) /
    (gain y * (gain x * (2 * 2^t)))

variable (N t L k : ℕ) [NeZero N] [NeZero L]

/-- All port probabilities agree with the source at every flight time. -/
theorem preserve : observe N t (route L k false) = WalkSource.read N t := by
  funext x y ij
  simp only [observe, route, Bool.false_eq_true, ite_false, ports_flight, clean,
    WalkSource.read, WalkSource.joint, WalkSource.count]

/-- Undo the bit flip before readout, without any selection of records. -/
theorem recover :
    observe N t (fun m => mark (route L k true m)) = WalkSource.read N t := by
  simp_rw [reverse_record]
  exact preserve N t L k

theorem recorded_direct (x : Port) (ij : Port × Port) :
    observe N t (route L k true) x 0 ij = WalkSource.read N t x 0 ij := by
  simp [observe, route, ports_flight, marked, WalkSource.read, WalkSource.joint,
    WalkSource.count, right, mix]

theorem recorded_mixed (x : Port) (i j : Port) :
    observe N t (route L k true) x 1 (i,j) = 1/4 := by
  have h := (WalkSource.uniform N t x 0 i).1
  have e : observe N t (route L k true) x 1 (i,j) =
      (∑ b, WalkSource.read N t x 0 (i,b)) / 2 := by
    unfold observe WalkSource.read
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b z => WalkSource.joint N t x 0 z (i,b)), Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    fin_cases x <;> simp [route, ports_flight, marked, Fin.sum_univ_two, WalkSource.joint,
      WalkSource.count, right, mix, gain, div_mul_eq_div_div]
    all_goals ring
  rw [e, h]
  norm_num

theorem recorded_table (x y : Port) (ij : Port × Port) :
    observe N t (route L k true) x y ij =
      if y = 0 then WalkSource.read N t x 0 ij else 1/4 := by
  fin_cases y
  · exact recorded_direct N t L k x ij
  · exact recorded_mixed N t L k x ij.1 ij.2

/-- A fair choice of outputs locally for every flight time, with or without
the record. This also allows the local record choice to vary on Bob's side. -/
theorem uniform (b : Bool) (x y i : Port) :
    (∑ j, observe N t (route L k b) x y (i,j)) = 1/2 ∧
    (∑ j, observe N t (route L k b) x y (j,i)) = 1/2 := by
  cases b
  · rw [preserve]
    exact WalkSource.uniform N t x y i
  · simp_rw [recorded_table]
    by_cases h : y = 0
    · simpa only [h, ite_true] using WalkSource.uniform N t x 0 i
    · norm_num [h, Fin.sum_univ_two]

theorem law (b : Bool) (x y : Port) : IsProbDist (observe N t (route L k b) x y) := by
  constructor
  · intro ij
    cases b
    · rw [preserve]
      exact (WalkSource.law N t x y).nonneg ij
    · rw [recorded_table]
      split
      · exact (WalkSource.law N t x 0).nonneg ij
      · norm_num
  · rw [Fintype.sum_prod_type]
    simp_rw [fun i => (uniform N t L k b x y i).1]
    norm_num

/-- One future joint test separates histories indistinguishable in every
direct readout on Bob's side and in either wing's marginal. -/
theorem memory :
    (∀ x ij, observe 3 3 (route L k false) x 0 ij =
      observe 3 3 (route L k true) x 0 ij) ∧
    observe 3 3 (route L k false) 0 1 (0,0) = 7/16 ∧
    observe 3 3 (route L k true) 0 1 (0,0) = 1/4 := by
  rw [preserve]
  refine ⟨fun x ij => (recorded_direct 3 3 L k x ij).symm, ?_, recorded_mixed 3 3 L k 0 0 0⟩
  norm_num [WalkSource.tables]

theorem same_score : chsh (corr (observe 3 3 (route L k false))) = 5/2 := by
  rw [preserve]
  exact WalkSource.evolution.2.2.2

theorem lower_score : chsh (corr (observe 3 3 (route L k true))) = 5/4 := by
  norm_num [chsh, corr, recorded_table, WalkSource.tables]

theorem far_apart (d : ℕ) :
    ∃ R : ℕ, ∃ _ : NeZero R, d ≤ separation R d ∧
      chsh (corr (observe 3 3 (route R d false))) = 5/2 := by
  let R := 4*d+1
  have : NeZero R := ⟨by unfold R; omega⟩
  exact ⟨R, inferInstance, by rw [distance d (by unfold R; omega)]; omega, same_score R d⟩

/-- No finite hidden-variable response model reproduces the unmarked flight. -/
theorem no_local {Λ : Type*} [Fintype Λ] (H : LHVModel Λ) :
    H.corr ≠ corr (observe 3 3 (route L k false)) := by
  rw [preserve]
  exact WalkSource.no_local H

/-- The ignored copy gives a full Bell factorization. The shared fair bit
is Bob's direct outcome. For his other setting he returns a fresh fair bit. -/
theorem local_record :
    ∃ (μ : Port → ℝ) (A B : Port → Port → Port → ℝ), IsProbDist μ ∧
      (∀ x l, IsProbDist (A x l)) ∧ (∀ y l, IsProbDist (B y l)) ∧
      ∀ x y i j, observe N t (route L k true) x y (i,j) =
        ∑ l, μ l * (A x l i * B y l j) := by
  let μ := fun _ : Port => (1 : ℝ)/2
  let A := fun x l i => 2 * WalkSource.read N t x 0 (i,l)
  let B := fun y l j : Port => if y = 0 then (if j = l then (1 : ℝ) else 0) else 1/2
  refine ⟨μ,A,B,?_,?_,?_,?_⟩
  · constructor
    · intro; norm_num [μ]
    · norm_num [μ, Fin.sum_univ_two]
  · intro x l
    constructor
    · exact fun i => mul_nonneg (by norm_num) ((WalkSource.law N t x 0).nonneg (i,l))
    · unfold A
      rw [← Finset.mul_sum, (WalkSource.uniform N t x 0 l).2]
      norm_num
  · intro y l
    constructor
    · intro j
      unfold B
      split_ifs <;> norm_num
    · fin_cases y <;> fin_cases l <;> norm_num [B, Fin.sum_univ_two]
  · intro x y i j
    rw [recorded_table]
    by_cases hy : y = 0
    · fin_cases j <;> simp [μ, A, B, hy]
    · have h := (WalkSource.uniform N t x 0 i).1
      rw [Fin.sum_univ_two] at h
      simp [μ, A, B, hy, Fin.sum_univ_two]
      linarith

theorem record_bound : |chsh (corr (observe N t (route L k true)))| ≤ 2 := by
  obtain ⟨μ,A,B,hm,ha,hb,hf⟩ := local_record N t L k
  exact classical_bound μ hm A B ha hb _ hf

/-- The record switch is randomized independently of the settings and source.
The parameter r is the probability of making the copy and leaving it in place. -/
def randomRecord (L k : ℕ) [NeZero L] (r : ℝ) (x y : Port) (ij : Port × Port) : ℝ :=
  (1-r) * observe 3 3 (route L k false) x y ij +
    r * observe 3 3 (route L k true) x y ij

theorem random_law {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x y : Port) :
    IsProbDist (randomRecord L k r x y) := by
  constructor
  · intro ij
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) ((law 3 3 L k false x y).nonneg ij))
      (mul_nonneg hr.1 ((law 3 3 L k true x y).nonneg ij))
  · simp only [randomRecord, Finset.sum_add_distrib, ← Finset.mul_sum,
      (law 3 3 L k false x y).sum_eq_one, (law 3 3 L k true x y).sum_eq_one]
    ring

theorem random_uniform (r : ℝ) (x y i : Port) :
    (∑ j, randomRecord L k r x y (i,j)) = 1/2 ∧
    (∑ j, randomRecord L k r x y (j,i)) = 1/2 := by
  simp only [randomRecord, Finset.sum_add_distrib, ← Finset.mul_sum,
    (uniform 3 3 L k false x y i).1, (uniform 3 3 L k false x y i).2,
    (uniform 3 3 L k true x y i).1, (uniform 3 3 L k true x y i).2]
  constructor <;> ring

theorem random_score (r : ℝ) :
    chsh (corr (randomRecord L k r)) = 5/2 - 5*r/4 := by
  calc
    _ = (1-r) * chsh (corr (observe 3 3 (route L k false))) +
        r * chsh (corr (observe 3 3 (route L k true))) := by
      unfold chsh corr randomRecord
      ring
    _ = _ := by rw [same_score, lower_score]; ring

theorem threshold {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    2 < |chsh (corr (randomRecord L k r))| ↔ r < 2/5 := by
  rw [random_score, abs_of_nonneg (by linarith [hr.2] : 0 ≤ 5/2 - 5*r/4)]
  constructor <;> intro h <;> linarith

/-- For partial recording the following independent hidden distribution
chooses a parity between Alice's two possible answers and a fair bit. -/
def shared (l : Port × Port) : ℝ := if l.1 = 0 then 5/16 else 3/16

def answerA (x : Port) (l : Port × Port) (i : Port) : ℝ :=
  if i = l.2 + x*l.1 then 1 else 0

/-- Conditional mean of Bob's agreement sign with the fair bit. -/
def bias (r : ℝ) (y s : Port) : ℝ :=
  if y = 0 then (if s = 0 then 1 else -1/3)
  else (if s = 0 then (1-r)/5 else 5*(1-r)/3)

def answerB (r : ℝ) (y : Port) (l : Port × Port) (j : Port) : ℝ :=
  if j = l.2 then (1 + bias r y l.1)/2 else (1 - bias r y l.1)/2

theorem shared_law : IsProbDist shared := by
  constructor
  · intro l; unfold shared; split <;> norm_num
  · norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, shared]

theorem a_law (x : Port) (l : Port × Port) : IsProbDist (answerA x l) := by
  constructor
  · intro i; unfold answerA; split <;> norm_num
  · simp [answerA]

theorem b_law {r : ℝ} (hr : r ∈ Set.Icc (2/5 : ℝ) 1)
    (y : Port) (l : Port × Port) : IsProbDist (answerB r y l) := by
  constructor
  · intro j
    unfold answerB bias
    split_ifs <;> linarith [hr.1, hr.2]
  · obtain ⟨s,b⟩ := l
    fin_cases b <;> simp [answerB, Fin.sum_univ_two] <;> ring

theorem local_formula (r : ℝ) (x y i j : Port) :
    randomRecord L k r x y (i,j) =
      ∑ l, shared l * (answerA x l i * answerB r y l j) := by
  simp only [randomRecord, preserve, recorded_table, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> fin_cases i <;> fin_cases j <;>
    norm_num [shared, answerA, answerB, bias, WalkSource.tables, Fin.reduceAdd] <;> ring

/-- The threshold is exact for finite Bell locality, including the boundary.
Four hidden values suffice throughout the local interval. -/
theorem local_iff {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∃ Λ : Type, ∃ _ : Fintype Λ, ∃ (μ : Λ → ℝ)
      (A B : Port → Λ → Port → ℝ), IsProbDist μ ∧
      (∀ x l, IsProbDist (A x l)) ∧ (∀ y l, IsProbDist (B y l)) ∧
      ∀ x y i j, randomRecord L k r x y (i,j) =
        ∑ l, μ l * (A x l i * B y l j)) ↔ 2/5 ≤ r := by
  constructor
  · rintro ⟨Λ,_,μ,A,B,hμ,hA,hB,e⟩
    exact le_of_not_gt fun h =>
      (not_lt.mpr (classical_bound μ hμ A B hA hB _ e)) ((threshold L k hr).mpr h)
  · intro h
    exact ⟨Port × Port, inferInstance, shared, answerA, answerB r, shared_law, a_law,
      b_law ⟨h,hr.2⟩,
      local_formula L k r⟩

end
end ISM.BellFlight
