/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.ClockMemory

/-!
# Exact classical memory at an even boundary

Chapter 20. A finite prepare-and-measure problem for the four-site Hadamard walk.
Compare nested polygons (Fawzi and Parrilo, arXiv:1404.3240, `2.7.2).
Four half-open edges give disjoint witnesses even for randomized encodings.
-/

@[expose] public section
namespace ISM.ClockAlphabet
open IntegerWalk WalkClock
noncomputable section

inductive Ray
  | z0 | plus | z1 | minus
  deriving DecidableEq, Fintype

open Ray

abbrev Label := Bool × Ray

/-- Probability of channel zero. -/
def channel : Ray → ℝ
  | z0 => 1
  | z1 => 0
  | _ => 1/2

/-- Probability of the right neighbor after one step. -/
def right : Ray → ℝ
  | plus => 1
  | minus => 0
  | _ => 1/2

/-- One encoding before the query. The two next-site tests ask for site 1 or 3. -/
structure Model (S : Type) [Fintype S] where
  enc : Label → S → ℝ
  prob : ∀ l, IsProbDist (enc l)
  site : S → ℝ
  z : S → ℝ
  x : Bool → S → ℝ
  bounds : ∀ s, site s ∈ Set.Icc (0:ℝ) 1 ∧ z s ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ j, x j s ∈ Set.Icc (0:ℝ) 1
  loc : ∀ j a, ∑ s, enc (j,a) s * site s = if j then 1 else 0
  first : ∀ j a, ∑ s, enc (j,a) s * z s = channel a
  next : ∀ j a, ∑ s, enc (j,a) s * x j s = right a

variable {S : Type} [Fintype S]

private theorem edge (p f g : S → ℝ) (hp : IsProbDist p)
    (hf : ∀ s, 0 ≤ f s) (hz : ∑ s, p s * f s = 0)
    (hg : ∑ s, p s * g s = 1/2) : ∃ s, f s = 0 ∧ 0 < g s := by
  have h : ∃ s, 0 < p s * g s := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  obtain ⟨s, hs⟩ := h
  have hn := hp.nonneg s
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp.nonneg i) (hf i))).mp hz s (Finset.mem_univ _)
  exact ⟨s, (mul_eq_zero.mp he).resolve_left (by intro e; simp [e] at hs),
    pos_of_mul_pos_right hs hn⟩

/-- Clockwise half-open edges: adjacent witnesses cannot share a corner. -/
def Side (a : Ray) (z x : ℝ) : Prop :=
  match a with
  | z0 => z = 1 ∧ x < 1
  | plus => x = 1 ∧ 0 < z
  | z1 => z = 0 ∧ 0 < x
  | minus => x = 0 ∧ z < 1

theorem unique_side {a b : Ray} {z x : ℝ} (ha : Side a z x) (hb : Side b z x) :
    a = b := by
  cases a <;> cases b <;> simp [Side] at * <;> linarith

theorem witness (M : Model S) (j : Bool) (a : Ray) :
    ∃ s, M.site s = (if j then 1 else 0) ∧ Side a (M.z s) (M.x j s) := by
  let d := fun s => if j then 1 - M.site s else M.site s
  have hd : ∀ s, 0 ≤ d s := by
    intro s
    have h := (M.bounds s).1
    cases j <;> simp [d, h.1, h.2]
  have hzero : ∑ s, M.enc (j,a) s * d s = 0 := by
    cases j <;> simp [d, mul_sub, Finset.sum_sub_distrib, M.loc, (M.prob _).sum_eq_one]
  have aux (f g : S → ℝ) (hf : ∀ s, 0 ≤ f s)
      (hz : ∑ s, M.enc (j,a) s * f s = 0)
      (hg : ∑ s, M.enc (j,a) s * g s = 1/2) :
      ∃ s, M.site s = (if j then 1 else 0) ∧ f s = 0 ∧ 0 < g s := by
    obtain ⟨s, he, h⟩ := edge _ (fun s => d s + f s) g (M.prob (j,a))
      (fun s => add_nonneg (hd s) (hf s))
      (by simp only [mul_add, Finset.sum_add_distrib, hzero, hz, add_zero]) hg
    have h₁ := hd s
    have h₂ := hf s
    refine ⟨s, ?_, by linarith, h⟩
    have : d s = 0 := by linarith
    cases j <;> simp [d] at this ⊢ <;> linarith
  cases a
  · obtain ⟨s, h, e, t⟩ := aux (fun s => 1-M.z s) (fun s => 1-M.x j s)
      (fun s => sub_nonneg.mpr (M.bounds s).2.1.2)
      (by simp [mul_sub, Finset.sum_sub_distrib, (M.prob _).sum_eq_one, M.first, channel])
      (by norm_num [mul_sub, Finset.sum_sub_distrib, (M.prob _).sum_eq_one, M.next, right])
    exact ⟨s, h, sub_eq_zero.mp e |>.symm, sub_pos.mp t⟩
  · obtain ⟨s, h, e, t⟩ := aux (fun s => 1-M.x j s) M.z
      (fun s => sub_nonneg.mpr ((M.bounds s).2.2 j).2)
      (by simp [mul_sub, Finset.sum_sub_distrib, (M.prob _).sum_eq_one, M.next, right])
      (M.first _ _)
    exact ⟨s, h, (sub_eq_zero.mp e).symm, t⟩
  · obtain ⟨s, h, e, t⟩ := aux M.z (M.x j) (fun s => (M.bounds s).2.1.1)
      (M.first _ _) (M.next _ _)
    exact ⟨s, h, e, t⟩
  · obtain ⟨s, h, e, t⟩ := aux (M.x j) (fun s => 1-M.z s)
      (fun s => ((M.bounds s).2.2 j).1) (M.next _ _)
      (by norm_num [mul_sub, Finset.sum_sub_distrib, (M.prob _).sum_eq_one, M.first, channel])
    exact ⟨s, h, e, sub_pos.mp t⟩

theorem lower (M : Model S) : 8 ≤ Fintype.card S := by
  choose f hf using witness M
  have hi : Function.Injective (fun l : Label => f l.1 l.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ (h : f i a = f j b)
    have e := hf i a
    rw [h] at e
    have hij : i = j := by
      have := e.1.symm.trans (hf j b).1
      cases i <;> cases j <;> norm_num at *
    subst j
    rw [unique_side e.2 (hf i b).2]
  have hc : Fintype.card Label = 8 := by decide
  rw [← hc]
  exact Fintype.card_le_of_injective _ hi


/-- Deterministic encoder and stochastic terminal readouts. -/
def direct : Model Label where
  enc l s := if s = l then 1 else 0
  prob l := ⟨fun s => by split <;> norm_num, by simp⟩
  site l := if l.1 then 1 else 0
  z l := channel l.2
  x j l := if j = l.1 then right l.2 else 1 - right l.2
  bounds := by
    rintro ⟨j,a⟩
    cases j <;> cases a <;> norm_num [Set.mem_Icc, channel, right]
  loc j a := by
    rw [Finset.sum_eq_single (j,a)] <;> simp_all
  first _ _ := by simp
  next j a := by
    rw [Finset.sum_eq_single (j,a)] <;> simp_all

theorem minimum : IsLeast {n : ℕ | ∃ (T : Type) (_ : Fintype T), Fintype.card T = n ∧
    Nonempty (Model T)} 8 := by
  refine ⟨⟨Label, inferInstance, by decide, ⟨direct⟩⟩, ?_⟩
  rintro n ⟨T, inst, rfl, ⟨M⟩⟩
  exact lower M

/-- Arbitrary nonzero integer scale encodes the same ray. -/
def pair (a : Ray) (k : ℤ) : ℤ × ℤ :=
  match a with
  | z0 => (k,0)
  | plus => (k,k)
  | z1 => (0,k)
  | minus => (k,-k)

def pos (j : Bool) : ZMod 4 := if j then 2 else 0

def state (j : Bool) (a : Ray) (k : ℤ) :=
  packet (pos j) (pair a k).1 (pair a k).2

theorem ready (j : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) : Ready (state j a k) := by
  refine ⟨pos j, (pair a k).1, (pair a k).2, by cases j <;> decide, ?_, rfl⟩
  cases a <;> simp [pair] <;> positivity

def ratio (v : ℤ × ℤ) : ℝ := (v.1 : ℝ)^2 / ((v.1 : ℝ)^2 + (v.2 : ℝ)^2)

theorem first_test (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    ratio (pair a k) = channel a := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  cases a <;> simp [ratio, pair, channel, h] <;> field_simp <;> ring

theorem site_test (j : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    detector (state j a k) 2 = if j then 1 else 0 := by
  have hp : (↑(∑ x, weight (state j a k) x) : ℝ) ≠ 0 := by
    exact_mod_cast (positive (ready j a hk)).ne'
  cases j
  · simp +decide [detector, state, pos, weight, packet]
  · rw [detector, div_eq_iff hp, state, mass]
    simp [pos, weight, packet]

theorem next_test (j i : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    detector (step (state j a k)) (pos i + 1) =
      if i = j then right a else 1 - right a := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [detector, double, state, mass]
  cases j <;> cases i <;> cases a <;>
    simp +decide [right, weight, step, packet, pair] <;> field_simp <;> ring

/-- The two-step branch is indexed by whether the measured site changed. -/
def update (same : Bool) (a : Ray) : Ray :=
  match same, a with
  | true, z0 | false, z1 => plus
  | true, z1 | false, z0 => minus
  | true, plus | false, minus => z1
  | true, minus | false, plus => z0

theorem transition (j i : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ project (pos i) (state j a k) =
      state i (update (i == j) a) m := by
  cases j <;> cases i <;> cases a <;>
    simp +decide [project, state, pos, step, packet, pair, update] <;>
    solve
    | exact ⟨k, hk, rfl⟩
    | refine ⟨-k, neg_ne_zero.mpr hk, ?_⟩; ring_nf
    | refine ⟨k+k, by omega, ?_⟩; ring_nf
    | refine ⟨-(k+k), by omega, ?_⟩; ring_nf

theorem fair_site (j i : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    detector (step (step (state j a k))) (pos i) = 1/2 := by
  have h := ready j a hk
  have hp : (0 : ℝ) < ↑(∑ x, weight (state j a k) x) := by exact_mod_cast positive h
  rw [detector, (WalkClock.split h).2 (pos i) (by cases i <;> decide), double, double]
  push_cast at hp ⊢
  field_simp

/-- A specified site, with an optional channel result if channel is measured.
The control is fixed on each path, not sampled as part of the outcome. -/
abbrev Event := Bool × Option Bool

def keep (c : Option Bool) (p : ℝ) : ℝ :=
  match c with
  | none => 1
  | some false => p
  | some true => 1-p

def collapse (c : Option Bool) (a : Ray) : Ray :=
  match c with
  | none => a
  | some false => z0
  | some true => z1

def filterPair (c : Option Bool) (v : ℤ × ℤ) : ℤ × ℤ :=
  match c with
  | none => v
  | some false => (v.1,0)
  | some true => (0,v.2)

theorem refine_channel (a : Ray) (c : Option Bool) {k : ℤ} (hk : k ≠ 0)
    (h : keep c (channel a) ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ filterPair c (pair a k) = pair (collapse c a) m := by
  rcases c with _ | (_ | _) <;> cases a <;>
    norm_num [keep, channel] at h <;>
    first | exact ⟨k, hk, rfl⟩ | exact ⟨-k, neg_ne_zero.mpr hk, rfl⟩

/-- Physical weight and unnormalized packet, retaining the projected components. -/
def physical (u : RingState 4) (e : Event) : ℝ × RingState 4 :=
  let i := pos e.1
  let v := step (step u) i
  let w := filterPair e.2 v
  (detector (step (step u)) i * keep e.2 (ratio v), packet i w.1 w.2)

/-- Classical branch weight and next label, with no amplitude or step counter. -/
def simulate (l : Label) (e : Event) : ℝ × Label :=
  let a := update (e.1 == l.1) l.2
  (1/2 * keep e.2 (channel a), e.1, collapse e.2 a)

/-- Each resolution separately normalizes at a given destination site. -/
theorem normalized (l : Label) (i : Bool) :
    (simulate l (i,none)).1 = 1/2 ∧
    (simulate l (i,some false)).1 + (simulate l (i,some true)).1 = 1/2 := by
  simp [simulate, keep]
  ring

/-- Every label can be prepared by conditioning one block from an antipodal start. -/
theorem reachable (i : Bool) (a : Ray) :
    ∃ j c, 0 < (simulate (j,z0) (i,c)).1 ∧ (simulate (j,z0) (i,c)).2 = (i,a) := by
  cases a
  · exact ⟨i, some false, by norm_num [simulate, update, keep, channel, collapse]⟩
  · exact ⟨i, none, by norm_num [simulate, keep, update, collapse]⟩
  · exact ⟨i, some true, by norm_num [simulate, update, keep, channel, collapse]⟩
  · exact ⟨!i, none, by cases i <;> norm_num [simulate, update, keep, collapse]⟩

/-- Joint weight of an outcome path and a terminal test. -/
def run {T : Type} (move : T → Event → ℝ × T) (test : T → ℝ) (s : T) : List Event → ℝ
  | [] => test s
  | e :: w => (move s e).1 * run move test (move s e).2 w

theorem exact_paths (f : RingState 4 → ℝ) (g : Label → ℝ)
    (agree : ∀ j a k, k ≠ 0 → f (state j a k) = g (j,a))
    (w : List Event) (j : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    run physical f (state j a k) w = run simulate g (j,a) w := by
  induction w generalizing j a k with
  | nil => exact agree j a k hk
  | cons e w ih =>
    obtain ⟨m, hm, he⟩ := transition j e.1 a hk
    have hv : step (step (state j a k)) (pos e.1) = pair (update (e.1 == j) a) m := by
      have h := congrFun he (pos e.1)
      simpa only [project, state, packet, ite_true, Prod.mk.eta] using h
    rw [run, run]
    simp only [physical, simulate, hv, fair_site j e.1 a hk, first_test _ hm]
    by_cases h : keep e.2 (channel (update (e.1 == j) a)) = 0
    · simp [h]
    obtain ⟨n, hn, hn'⟩ := refine_channel _ _ hm h
    rw [hn']
    exact congrArg (_ * ·) (ih e.1 _ hn)

/-- Terminal queries on an even boundary. -/
inductive Query
  | site | first | nextSite (i : Bool)

/-- On a localized even packet exactly one of u 0 and u 2 is nonzero. -/
def readPacket (q : Query) (u : RingState 4) : ℝ :=
  match q with
  | .site => detector u 2
  | .first => ratio (u 0 + u 2)
  | .nextSite i => detector (step u) (pos i + 1)

def readLabel (q : Query) (l : Label) : ℝ :=
  match q with
  | .site => direct.site l
  | .first => direct.z l
  | .nextSite i => direct.x i l

/-- Exact joint probabilities of any finite path and any allowed terminal test. -/
theorem path_law (q : Query) (w : List Event) (j : Bool) (a : Ray) {k : ℤ} (hk : k ≠ 0) :
    run physical (readPacket q) (state j a k) w =
      run simulate (readLabel q) (j,a) w := by
  apply exact_paths _ _ _ w j a hk
  intro i b m hm
  cases q with
  | site => exact site_test i b hm
  | nextSite z => exact next_test i z b hm
  | first =>
    have e : state i b m 0 + state i b m 2 = pair b m := by
      cases i <;> simp +decide [state, packet]
    rw [readPacket, e]
    exact first_test b hm

/-- Number of internal labels when the site is provided separately. -/
theorem public_site (M : Model (Bool × S)) : 4 ≤ Fintype.card S := by
  have h := lower M
  rw [Fintype.card_prod, Fintype.card_bool] at h
  omega

end
end ISM.ClockAlphabet
