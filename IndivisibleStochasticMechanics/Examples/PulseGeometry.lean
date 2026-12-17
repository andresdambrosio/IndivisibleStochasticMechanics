/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.IntegerWalk

/-!
# Which geometry can be inferred from timed pulses?

Two port permutations replace the translations in IntegerWalk. We compare a
fresh path record at every step with coherent propagation. See Brun, Carteret
and Ambainis (quant-ph/0208195) on coin records. For distance queries see
Kannan, Mathieu and Zhou (arXiv:1402.4037). For the ambiguity of delays and
offsets see Freris, Graham and Kumar (2011). Our clock result requires unit
links, equal rates, a return path and full access to the vertices.
-/

@[expose] public section

namespace ISM.PulseGeometry

/-- Inverse routing maps of the two ports, in receiver order. -/
structure Wiring (V : Type*) where
  p : Equiv.Perm V
  q : Equiv.Perm V

variable {V : Type*} (G : Wiring V)

/-- Direct influence in one tick. Coincident ports count as a single adjacency. -/
def edge (x y : V) : Prop := G.p y = x ∨ G.q y = x

/-- A directed walk with an exact number of steps. -/
inductive Route (x : V) : V → ℕ → Prop
  | start : Route x x 0
  | step {y z : V} {n : ℕ} : Route x y n → edge G y z → Route x z (n+1)

theorem append {x y z : V} {n m : ℕ} (h : Route G x y n) (k : Route G y z m) :
    Route G x z (n+m) := by
  induction k with
  | start => exact h
  | step _ e ih => exact .step ih e

/-- A fresh branch label distinguishes the histories at each tick. -/
def splitStep (u : V → ℕ) (y : V) : ℕ := u (G.p y) + u (G.q y)

/-- Coherent version with the same two routes and the chapter 19 mixer. -/
def mixStep (u : V → ℤ × ℤ) (y : V) : ℤ × ℤ :=
  ((u (G.p y)).1 + (u (G.p y)).2, (u (G.q y)).1 - (u (G.q y)).2)

def mass (u : V → ℤ × ℤ) (y : V) : ℤ := (u y).1^2 + (u y).2^2

theorem mix_total [Fintype V] (u : V → ℤ × ℤ) :
    ∑ y, mass (mixStep G u) y = 2 * ∑ y, mass u y := by
  simp only [mass, mixStep, Finset.sum_add_distrib]
  erw [Equiv.sum_comp G.p (fun x => ((u x).1 + (u x).2)^2),
    Equiv.sum_comp G.q (fun x => ((u x).1 - (u x).2)^2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The original walk when the two permutations are ring translations. -/
theorem ring_step {N : ℕ} (u : IntegerWalk.RingState N) :
    mixStep ⟨Equiv.subRight 1, Equiv.addRight 1⟩ u = IntegerWalk.step u := rfl

/-- Give the two incoming ports distinguishable labels. Adding their
outgoing weights, instead of mixing amplitudes across labels, implements
the count update for the weights. -/
theorem recorded_step (u : V → ℤ × ℤ) (y : V) :
    mass (mixStep G (fun x => ((u x).1, 0))) y +
      mass (mixStep G (fun x => (0, (u x).2))) y =
      mass u (G.p y) + mass u (G.q y) := by
  simp only [mass, mixStep]
  ring

section
variable [DecidableEq V]

def count (x : V) (t : ℕ) : V → ℕ :=
  (splitStep G)^[t] (fun y => if y = x then 1 else 0)

def wave (x : V) (t : ℕ) : V → ℤ × ℤ :=
  (mixStep G)^[t] (fun y => if y = x then (1,0) else (0,0))

theorem count_succ (x y : V) (n : ℕ) :
    count G x (n+1) y = count G x n (G.p y) + count G x n (G.q y) := by
  rw [count, Function.iterate_succ_apply']
  rfl

theorem count_total [Fintype V] (x : V) (n : ℕ) : ∑ y, count G x n y = 2^n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count_succ, Finset.sum_add_distrib]
    rw [Equiv.sum_comp G.p (count G x n), Equiv.sum_comp G.q (count G x n), ih]
    ring

theorem wave_total [Fintype V] (x : V) (n : ℕ) : ∑ y, mass (wave G x n) y = 2^n := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single x]
    · norm_num [wave, mass]
    · intro y _ h; simp [wave, mass, h]
    · simp
  | succ n ih =>
    rw [show wave G x (n+1) = mixStep G (wave G x n) by
          rw [wave, Function.iterate_succ_apply']; rfl, mix_total, ih, pow_succ']

noncomputable def detector (x : V) (t : ℕ) (y : V) : ℝ := count G x t y / (2:ℝ)^t

theorem law [Fintype V] (x : V) (t : ℕ) : IsProbDist (detector G x t) := by
  constructor
  · intro y; unfold detector; positivity
  · unfold detector
    rw [← Finset.sum_div, ← Nat.cast_sum, count_total]
    push_cast
    exact div_self (by positivity)

noncomputable def intensity (x : V) (t : ℕ) (y : V) : ℝ :=
  (mass (wave G x t) y : ℝ) / 2^t

theorem coherent_law [Fintype V] (x : V) (t : ℕ) : IsProbDist (intensity G x t) := by
  constructor
  · intro y; unfold intensity mass; positivity
  · unfold intensity
    rw [← Finset.sum_div, ← Int.cast_sum, wave_total]
    push_cast
    exact div_self (by positivity)

theorem support (x y : V) (n : ℕ) : 0 < count G x n y ↔ Route G x y n := by
  constructor
  · induction n generalizing y with
    | zero =>
      intro h
      have e : y = x := by by_contra ne; simp [count, ne] at h
      subst y
      exact .start
    | succ n ih =>
      rw [count_succ]
      intro h
      by_cases hp : 0 < count G x n (G.p y)
      · exact .step (ih _ hp) (.inl rfl)
      · exact .step (ih (G.q y) (by omega)) (.inr rfl)
  · intro h
    induction h with
    | start => simp [count]
    | step _ e ih =>
      rw [count_succ]
      rcases e with h|h <;> rw [h] <;> omega

/-- Interference can remove a response, but cannot send it outside the cone. -/
theorem cone (x y : V) (t : ℕ) (h : ¬ Route G x y t) : wave G x t y = (0,0) := by
  induction t generalizing y with
  | zero =>
    have e : y ≠ x := by rintro rfl; exact h .start
    simp [wave, e]
  | succ t ih =>
    have hp := ih (G.p y) (fun a => h (.step a (.inl rfl)))
    have hq := ih (G.q y) (fun a => h (.step a (.inr rfl)))
    rw [show wave G x (t+1) = mixStep G (wave G x t) by
          rw [wave, Function.iterate_succ_apply']; rfl]
    simp [mixStep, hp, hq]

end

/-- Every ordered pair is joined by a finite directed walk. -/
def Connected : Prop := ∀ x y, ∃ t, Route G x y t

variable (h : Connected G)

open scoped Classical in
/-- Directed hop distance for a strongly connected wiring. -/
noncomputable def delay (x y : V) : ℕ := Nat.find (h x y)

theorem arrives (x y : V) : Route G x y (delay G h x y) := by
  classical
  exact Nat.find_spec (h x y)

theorem minimal {x y : V} {n : ℕ} (r : Route G x y n) : delay G h x y ≤ n := by
  classical
  exact Nat.find_min' (h x y) r

theorem first [DecidableEq V] (x y : V) :
    IsLeast {n | 0 < detector G x n y} (delay G h x y) := by
  have e (n : ℕ) : 0 < detector G x n y ↔ Route G x y n := by
    rw [detector, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos, support]
  exact ⟨(e _).mpr (arrives G h x y), fun n hn => minimal G h ((e n).mp hn)⟩

theorem first_bound [DecidableEq V] (x y : V) :
    1 / (2:ℝ)^(delay G h x y) ≤ detector G x (delay G h x y) y := by
  have e : 1 ≤ count G x (delay G h x y) y := (support _ _ _ _).mpr (arrives G h x y)
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)

theorem zero (x y : V) : delay G h x y = 0 ↔ x = y := by
  constructor
  · intro e
    have r := arrives G h x y
    rw [e] at r
    cases r
    rfl
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (minimal G h .start)

theorem triangle (x y z : V) :
    delay G h x z ≤ delay G h x y + delay G h y z :=
  minimal G h (append G (arrives G h x y) (arrives G h y z))

theorem neighbor {x y : V} (hne : x ≠ y) : delay G h x y = 1 ↔ edge G x y := by
  constructor
  · intro e
    have r := arrives G h x y
    rw [e] at r
    cases r with
    | step r a => cases r; exact a
  · intro e
    have le : delay G h x y ≤ 1 := minimal G h (.step .start e)
    have nz := (zero G h x y).not.mpr hne
    omega

/-- Event order when a laboratory may retain a signal until a later tick. -/
def causal (a b : V × ℤ) : Prop :=
  (delay G h a.1 b.1 : ℤ) ≤ b.2 - a.2

theorem causal_refl (a : V × ℤ) : causal G h a a := by
  simp [causal, (zero G h _ _).mpr rfl]

theorem causal_trans {a b c : V × ℤ} (u : causal G h a b) (v : causal G h b c) :
    causal G h a c := by
  have := triangle G h a.1 b.1 c.1
  unfold causal at *
  omega

theorem causal_antisymm {a b : V × ℤ} (u : causal G h a b) (v : causal G h b a) :
    a = b := by
  unfold causal at *
  exact Prod.ext ((zero G h _ _).mp (by omega)) (by omega)

/-- Receiver timestamp minus sender timestamp for the first possible arrival.
The local clocks have a common tick rate and unknown integer offsets. -/
noncomputable def stamp (o : V → ℤ) (x y : V) : ℤ := delay G h x y + o y - o x

theorem echo (o : V → ℤ) (x y : V) :
    stamp G h o x y + stamp G h o y x = (delay G h x y : ℤ) + delay G h y x := by
  unfold stamp
  ring

/-- A candidate calibration requires at least one tick between distinct stations. -/
def Feasible (T : V → V → ℤ) (f : V → ℤ) : Prop :=
  ∀ x y, x ≠ y → f y - f x ≤ T x y - 1

theorem feasible (o : V → ℤ) : Feasible (stamp G h o) o := by
  intro x y hne
  have := (zero G h x y).not.mpr hne
  unfold stamp
  omega

/-- The true offset difference is the largest one allowed by the observations.
Every link saturates its bound, so the same holds along an entire route. -/
theorem calibrate (o : V → ℤ) (x y : V) :
    IsGreatest {d | ∃ f, Feasible (stamp G h o) f ∧ d = f y - f x} (o y - o x) := by
  refine ⟨⟨o, feasible G h o, rfl⟩, ?_⟩
  rintro d ⟨f,hf,rfl⟩
  obtain ⟨n,r⟩ := h x y
  induction r with
  | start => simp
  | @step y z n _ e ih =>
    by_cases he : y = z
    · subst z; exact ih
    have bound := hf y z he
    rw [stamp, (neighbor G h he).mpr e] at bound
    omega

theorem unique_offset (o f : V → ℤ) (hf : Feasible (stamp G h o) f) (x y : V) :
    f y - f x = o y - o x := by
  have le := (calibrate G h o x y).2 ⟨f,hf,rfl⟩
  have ge := (calibrate G h o y x).2 ⟨f,hf,rfl⟩
  omega

/-- Identical directed timestamp tables imply identical delays. -/
theorem recover (H : Wiring V) (k : Connected H) (o f : V → ℤ)
    (eq : stamp G h o = stamp H k f) (x y : V) :
    delay G h x y = delay H k x y := by
  have hf := feasible H k f
  rw [← eq] at hf
  have bound := unique_offset G h o f hf x y
  have e := congrFun (congrFun eq x) y
  unfold stamp at e
  omega

theorem recover_edge (H : Wiring V) (k : Connected H) (o f : V → ℤ)
    (eq : stamp G h o = stamp H k f) {x y : V} (hne : x ≠ y) :
    edge G x y ↔ edge H x y := by
  rw [← neighbor G h hne, ← neighbor H k hne, recover G h H k o f eq]

/-- Local timestamp comparison decides the event order without first
solving for the offsets. The events occur at underlying ticks s and t. -/
theorem local_order (o : V → ℤ) (x y : V) (s t : ℤ) :
    causal G h (x,s) (y,t) ↔ stamp G h o x y ≤ (t + o y) - (s + o x) := by
  simp only [causal, stamp]
  omega

/-- A six-site example. The first permutation exchanges three pairs. -/
def pairs : Equiv.Perm (Fin 6) :=
  ⟨![1,0,3,2,5,4], ![1,0,3,2,5,4], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

/-- The two wirings differ only in the destinations of the second port
from sites 4 and 5. The arrays in each permutation list predecessors first. -/
def netA : Wiring (Fin 6) :=
  ⟨pairs, ⟨![3,4,0,5,1,2], ![2,4,5,0,1,3], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩⟩

def netB : Wiring (Fin 6) :=
  ⟨pairs, ⟨![3,5,0,4,1,2], ![2,4,5,0,3,1], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩⟩

/-- Site 1 has all its outgoing links reciprocated in A. No site does in B. -/
theorem different :
    ¬ ∃ e : Equiv.Perm (Fin 6), ∀ i j, edge netA i j ↔ edge netB (e i) (e j) := by
  rintro ⟨e,he⟩
  have ha : ∀ i, edge netA 1 i → edge netA i 1 := by unfold edge; decide
  have hb : ¬ ∃ j, ∀ i, edge netB j i → edge netB i j := by unfold edge; decide
  apply hb
  refine ⟨e 1, ?_⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  exact fun a => (he i 1).mp (ha i ((he 1 i).mpr a))

theorem connectedA : Connected netA := by
  have e : ∀ x y, ∃ t : Fin 4, 0 < count netA x t.val y := by decide
  intro x y
  obtain ⟨t,ht⟩ := e x y
  exact ⟨t.val, (support _ _ _ _).mp ht⟩

theorem connectedB : Connected netB := by
  have e : ∀ x y, ∃ t : Fin 4, 0 < count netB x t.val y := by decide
  intro x y
  obtain ⟨t,ht⟩ := e x y
  exact ⟨t.val, (support _ _ _ _).mp ht⟩

/-- The equalities in this invariant survive both updates. -/
theorem invariant (t : ℕ) :
    count netA 0 t = count netB 0 t ∧
    count netA 0 t 1 = count netA 0 t 2 ∧
    count netA 0 t 3 = count netA 0 t 4 ∧
    count netA 0 t 4 = count netA 0 t 5 := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨e,a,b,c⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · funext i
      rw [count_succ, count_succ, ← e]
      fin_cases i <;> first | rfl | exact congrArg (_ + ·) c | exact congrArg (_ + ·) c.symm
    · rw [count_succ, count_succ]
      change count netA 0 t 0 + count netA 0 t 4 = count netA 0 t 3 + count netA 0 t 0
      omega
    · rw [count_succ, count_succ]
      change count netA 0 t 2 + count netA 0 t 5 = count netA 0 t 5 + count netA 0 t 1
      omega
    · rw [count_succ, count_succ]
      change count netA 0 t 5 + count netA 0 t 1 = count netA 0 t 4 + count netA 0 t 2
      omega

theorem blind (t : ℕ) : detector netA 0 t = detector netB 0 t := by
  funext y
  rw [detector, detector, (invariant t).1]

theorem move_source : detector netA 4 1 1 = 1/2 ∧ detector netB 4 1 1 = 0 := by
  rw [detector, detector, show count netA 4 1 1 = 1 from rfl, show count netB 4 1 1 = 0 from rfl]
  norm_num

/-- From the same source and without intermediate records the first
difference in site weights appears at tick four. -/
theorem coherent :
    (∀ t : Fin 4, ∀ y, mass (wave netA 0 t.val) y = mass (wave netB 0 t.val) y) ∧
    mass (wave netA 0 4) 0 = 1 ∧ mass (wave netB 0 4) 0 = 5 := by decide

theorem return_probabilities :
    intensity netA 0 4 0 = 1/16 ∧ intensity netB 0 4 0 = 5/16 := by
  norm_num [intensity, coherent.2.1, coherent.2.2]

/-- Compare only the first-arrival stamps at the two accessible terminals.
The other four stations are hidden. -/
theorem hidden :
    delay netA connectedA 0 2 = 1 ∧ delay netB connectedB 0 3 = 2 ∧
    stamp netA connectedA (fun _ => 0) 0 2 =
      stamp netB connectedB (fun i => if i = 3 then -1 else 0) 0 3 ∧
    stamp netA connectedA (fun _ => 0) 2 0 =
      stamp netB connectedB (fun i => if i = 3 then -1 else 0) 3 0 := by
  have a : delay netA connectedA 0 2 = 1 :=
    (neighbor _ _ (by decide : (0 : Fin 6) ≠ 2)).mpr (.inr rfl)
  have b : delay netB connectedB 3 0 = 1 :=
    (neighbor _ _ (by decide : (3 : Fin 6) ≠ 0)).mpr (.inr rfl)
  have c : delay netA connectedA 2 0 = 2 := by
    have l : delay netA connectedA 2 0 ≤ 2 :=
      minimal _ _ ((support _ _ _ _).mp (by decide))
    have n := (neighbor netA connectedA (by decide : (2 : Fin 6) ≠ 0)).not.mpr
      (by unfold edge; decide)
    have m := (zero netA connectedA 2 0).not.mpr (by decide)
    omega
  have d : delay netB connectedB 0 3 = 2 := by
    have l : delay netB connectedB 0 3 ≤ 2 :=
      minimal _ _ ((support _ _ _ _).mp (by decide))
    have n := (neighbor netB connectedB (by decide : (0 : Fin 6) ≠ 3)).not.mpr
      (by unfold edge; decide)
    have m := (zero netB connectedB 0 3).not.mpr (by decide)
    omega
  norm_num [stamp, a, b, c, d]

/-- A third wiring exhibits destructive interference on the shortest routes. -/
def netC : Wiring (Fin 6) :=
  ⟨⟨![1,0,3,4,5,2], ![1,0,5,2,3,4], by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,4,0,5,3,1], ![2,5,0,4,1,3], by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩⟩

theorem cancellation :
    (∀ t : Fin 3, count netC 0 t.val 3 = 0) ∧ count netC 0 3 3 = 2 ∧
    (∀ t : Fin 4, mass (wave netC 0 t.val) 3 = 0) ∧ mass (wave netC 0 4) 3 = 4 := by
  decide

end ISM.PulseGeometry
