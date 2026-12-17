/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.PulseGeometry

/-!
# Which connections survive unknown clock rates and offsets?

Affine synchronization follows Freris, Graham and Kumar (IEEE TAC 56, 2011).
For the minimal directed realization see Goldman (J. Res. NBS 70B, 1966).
We combine these ideas for exact first responses on the observed stations.
Delays are fixed integer minima. Readings and event times are rational.
-/

@[expose] public section

namespace ISM.AffineTiming

/-- Stationary propagation and affine clocks. Offsets are in underlying time units. -/
structure Model (V : Type*) where
  rate : V → ℚ
  pos : ∀ x, 0 < rate x
  offset : V → ℚ
  d : V → V → ℕ
  zero : ∀ x y, d x y = 0 ↔ x = y
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {V : Type*} (M N : Model V)

open PulseGeometry in
/-- Specialization to the previous two-port network. -/
noncomputable def unitModel (G : Wiring V) (h : Connected G) (o : V → ℤ) : Model V :=
  ⟨fun _ => 1, fun _ => by norm_num, fun x => o x, delay G h, zero G h, triangle G h⟩

def clock (x : V) (t : ℚ) : ℚ := M.rate x * (t + M.offset x)

def shift (x y : V) : ℚ := M.d x y + M.offset y - M.offset x

/-- Arrival reading for a pulse sent at local reading s. -/
def response (x y : V) (s : ℚ) : ℚ := M.rate y * (s / M.rate x + shift M x y)

theorem send (x y : V) (t : ℚ) :
    response M x y (clock M x t) = clock M y (t + M.d x y) := by
  unfold response clock shift
  rw [mul_div_cancel_left₀ _ (M.pos x).ne']
  ring

open PulseGeometry in
theorem unit_response (G : Wiring V) (h : Connected G) (o : V → ℤ) (x y : V) (s : ℚ) :
    response (unitModel G h o) x y s = s + stamp G h o x y := by
  simp [response, shift, unitModel, stamp]

theorem slope (x y : V) (s t : ℚ) (hne : t ≠ s) :
    (response M x y t - response M x y s) / (t-s) = M.rate y / M.rate x := by
  have hx := (M.pos x).ne'
  have hts := sub_ne_zero.mpr hne
  unfold response
  field_simp
  ring

/-- Unit-spaced samples are a convenient reference choice for affine interpolation. -/
theorem interpolate (x y : V) (s : ℚ) :
    response M x y s = response M x y 0 +
      s * (response M x y 1 - response M x y 0) := by
  unfold response
  ring

theorem two_samples :
    response M = response N ↔
      ∀ x y, response M x y 0 = response N x y 0 ∧
        response M x y 1 = response N x y 1 := by
  constructor
  · intro e; rw [e]; simp
  · intro e
    funext x y s
    rw [interpolate M x y s, interpolate N x y s, (e x y).1, (e x y).2]

/-- Test causal accessibility directly in the two local clocks, allowing waiting. -/
theorem local_order (x y : V) (s t : ℚ) :
    response M x y (clock M x s) ≤ clock M y t ↔ s + M.d x y ≤ t := by
  rw [send, clock, clock, mul_le_mul_iff_right₀ (M.pos y), add_le_add_iff_right]

/-- The reference clock fixes the unit of the observed times. -/
def measured (r x y : V) : ℚ :=
  response M x y 0 / (response M r y 1 - response M r y 0)

theorem measured_eq (r x y : V) : measured M r x y = M.rate r * shift M x y := by
  have e := slope M r y 0 1 (by norm_num)
  norm_num at e
  rw [measured, e]
  simp only [response, zero_div, zero_add]
  have hy := (M.pos y).ne'
  have hr := (M.pos r).ne'
  field_simp

/-- Full equivalence class, including an unknown overall time unit.
After rates are aligned, one offset difference per ordered pair remains. -/
theorem same_data (r : V) :
    response M = response N ↔
    (∀ x, M.rate x / M.rate r = N.rate x / N.rate r) ∧
    (∀ x y, M.rate r * shift M x y = N.rate r * shift N x y) := by
  constructor
  · intro e
    constructor
    · intro x
      rw [← slope M r x 0 1 (by norm_num), ← slope N r x 0 1 (by norm_num), e]
    · intro x y
      rw [← measured_eq, ← measured_eq]
      unfold measured
      rw [e]
  · rintro ⟨a,b⟩
    funext x y s
    have form (P : Model V) : response P x y s =
        (P.rate y / P.rate r) * (s / (P.rate x / P.rate r) + P.rate r * shift P x y) := by
      have hr := (P.pos r).ne'
      have hx := (P.pos x).ne'
      unfold response
      field_simp
    rw [form M, form N, a x, a y, b]

theorem echo (r x y : V) :
    measured M r x y + measured M r y x =
      M.rate r * ((M.d x y : ℚ) + M.d y x) := by
  rw [measured_eq, measured_eq]
  unfold shift
  ring

theorem symmetric_delay (r x y : V) (h : M.d x y = M.d y x) :
    (measured M r x y + measured M r y x) / 2 = M.rate r * M.d x y := by
  rw [echo, h]
  ring

/-- Extra travel time through z. Its sign and vanishing survive recalibration. -/
def excess (r x y z : V) : ℚ :=
  measured M r x z + measured M r z y - measured M r x y

theorem excess_eq (r x y z : V) :
    excess M r x y z = M.rate r * ((M.d x z : ℚ) + M.d z y - M.d x y) := by
  simp only [excess, measured_eq, shift]
  ring

/-- A shortest connection that cannot be split through another observed station. -/
def essential (x y : V) : Prop :=
  x ≠ y ∧ ∀ z, x ≠ z → z ≠ y → M.d x y < M.d x z + M.d z y

theorem detect (r x y : V) :
    essential M x y ↔ x ≠ y ∧ ∀ z, x ≠ z → z ≠ y → 0 < excess M r x y z := by
  simp only [excess_eq, mul_pos_iff_of_pos_left (M.pos r), sub_pos]
  norm_cast

theorem recover (r : V) (e : response M = response N) (x y : V) :
    essential M x y ↔ essential N x y := by
  rw [detect M r, detect N r]
  unfold excess measured
  rw [e]


/-- Routes on a proposed weighted graph, with no hidden vertices. -/
inductive Trip (E : V → V → ℕ → Prop) : V → V → ℕ → Prop
  | stay (x) : Trip E x x 0
  | link {x y n} : E x y n → Trip E x y n
  | join {x z y n m} : Trip E x z n → Trip E z y m → Trip E x y (n+m)

/-- All shortest travel times on the observed vertices agree with M. -/
def Realizes (E : V → V → ℕ → Prop) : Prop :=
  (∀ x y n, Trip E x y n → M.d x y ≤ n) ∧
  (∀ x y, Trip E x y (M.d x y))

def core (x y : V) (n : ℕ) : Prop := essential M x y ∧ n = M.d x y

theorem core_lower {x y : V} {n : ℕ} (p : Trip (core M) x y n) : M.d x y ≤ n := by
  induction p with
  | stay x => exact le_of_eq ((M.zero x x).mpr rfl)
  | link e => exact e.2.symm.le
  | join _ _ a b => exact (M.triangle _ _ _).trans (Nat.add_le_add a b)

theorem core_route (x y : V) : Trip (core M) x y (M.d x y) := by
  suffices ∀ n x y, M.d x y = n → Trip (core M) x y n from this _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y e
    by_cases eq : x = y
    · subst y
      rw [← e, (M.zero x x).mpr rfl]
      exact .stay _
    by_cases he : essential M x y
    · exact .link ⟨he,e.symm⟩
    unfold essential at he
    push Not at he
    obtain ⟨z,hxz,hzy,le⟩ := he eq
    have pos := (M.zero x z).not.mpr hxz
    have pos' := (M.zero z y).not.mpr hzy
    have en : M.d x z + M.d z y = n := le_antisymm (le.trans e.le)
      (e.symm.le.trans (M.triangle x z y))
    rw [← en]
    exact .join (ih _ (by omega) x z rfl) (ih _ (by omega) z y rfl)

theorem core_realizes : Realizes M (core M) :=
  ⟨fun _ _ _ => core_lower M, core_route M⟩

/-- Every other realization must contain these very links and weights.
Goldman's irreducible realization, for positive integer travel times. -/
theorem forced {E : V → V → ℕ → Prop} (he : Realizes M E)
    {x y : V} {n : ℕ} (hc : core M x y n) : E x y n := by
  have p : Trip E x y n := hc.2.symm ▸ he.2 x y
  induction p with
  | stay x => exact (hc.1.1 rfl).elim
  | link h => exact h
  | @join x z y n m a b ha hb =>
    have la := he.1 x z n a
    have lb := he.1 z y m b
    have en := hc.2
    by_cases hx : x = z
    · subst z
      have hz : n = 0 := by omega
      subst n
      rw [zero_add] at hc ⊢
      exact hb hc
    by_cases hy : z = y
    · subst z
      have hz : m = 0 := by omega
      subst m
      exact ha hc
    have lt := hc.1.2 z hx hy
    omega

/-- Known reciprocal propagation everywhere gives the individual delays
in reference units. A one-way calibration on a link also fixes its offset. -/
theorem offset_from_delay (r x y : V) :
    measured M r x y - M.rate r * M.d x y = M.rate r * (M.offset y - M.offset x) := by
  rw [measured_eq, shift]
  ring

/-- Directed triangle circulation cancels clock offsets. -/
def circulation (r x y z : V) : ℚ :=
  measured M r x y + measured M r y z + measured M r z x -
    (measured M r x z + measured M r z y + measured M r y x)

theorem circulation_eq (r x y z : V) :
    circulation M r x y z =
      M.rate r * ((M.d x y : ℚ) + M.d y z + M.d z x -
        (M.d x z + (M.d z y : ℚ) + M.d y x)) := by
  simp only [circulation, measured_eq, shift]
  ring

/-- Zero circulation on triangles through one root is necessary and
sufficient for the observed directional imbalance to be a pure difference. -/
theorem potential_iff (r : V) :
    (∃ f : V → ℚ, ∀ x y, measured M r x y - measured M r y x = f y - f x) ↔
      ∀ x y, circulation M r r x y = 0 := by
  constructor
  · rintro ⟨f,hf⟩ x y
    unfold circulation
    linarith [hf r x, hf x y, hf y r]
  · intro h
    refine ⟨fun i => measured M r r i - measured M r i r, ?_⟩
    intro x y
    have e := h x y
    unfold circulation at e
    linarith


/-- Two sites with clock rates one and two. Every positive integer split of the
six-tick round trip can be absorbed into the second clock's offset. -/
def pair (n : ℕ) (hn : n ∈ Set.Icc 1 5) : Model Bool where
  rate x := if x then 2 else 1
  pos x := by cases x <;> norm_num
  offset x := if x then 3 - (n : ℚ) else 0
  d x y := if x = y then 0 else if x then 6-n else n
  zero x y := by
    have := hn.1
    have := hn.2
    cases x <;> cases y <;> simp <;> omega
  triangle x y z := by cases x <;> cases y <;> cases z <;> simp

theorem pair_response (n : ℕ) (hn : n ∈ Set.Icc 1 5) (x y : Bool) (s : ℚ) :
    response (pair n hn) x y s =
      if x = y then s else if x then s/2 + 3 else 2*s + 6 := by
  have hl : n ≤ 6 := le_trans hn.2 (by decide)
  cases x <;> cases y <;> norm_num [response, shift, pair, Nat.cast_sub hl] <;> ring

theorem ambiguous (n m : ℕ) (hn : n ∈ Set.Icc 1 5) (hm : m ∈ Set.Icc 1 5) (e : n ≠ m) :
    response (pair n hn) = response (pair m hm) ∧
    (pair n hn).d false true ≠ (pair m hm).d false true := by
  refine ⟨?_,e⟩
  funext x y s
  rw [pair_response, pair_response]

/-- If stationarity is dropped, even the rate ratio can be hidden.
Both clocks now run at rate one and the delay depends on departure time. -/
def varying (x y : Bool) (s : ℚ) : ℚ :=
  if x = y then 0 else if x then 3-s/2 else 6+s

theorem varying_positive {s : ℚ} (h : s ∈ Set.Icc (0:ℚ) 4) {x y : Bool} (hne : x ≠ y) :
    1 ≤ varying x y s := by
  unfold varying
  simp only [hne, ite_false]
  split <;> linarith [h.1,h.2]

theorem mimic (s : ℚ) (x y : Bool) :
    s + varying x y s = response (pair 3 (by decide)) x y s := by
  rw [pair_response]
  unfold varying
  split_ifs <;> ring


/-- A relay at z forwards immediately. Both arrivals are read by clock y,
so the comparison requires neither a reference rate nor synchronization. -/
theorem relay_gap (x y z : V) (s : ℚ) :
    response M z y (response M x z s) - response M x y s =
      M.rate y * ((M.d x z : ℚ) + M.d z y - M.d x y) := by
  unfold response shift
  rw [mul_div_cancel_left₀ _ (M.pos z).ne']
  ring

theorem relay_test (x y : V) (s : ℚ) :
    essential M x y ↔ x ≠ y ∧ ∀ z, x ≠ z → z ≠ y →
      response M x y s < response M z y (response M x z s) := by
  have e (z : V) : response M x y s < response M z y (response M x z s) ↔
      M.d x y < M.d x z + M.d z y := by
    rw [← sub_pos, relay_gap, mul_pos_iff_of_pos_left (M.pos y), sub_pos]
    norm_cast
  simp only [e, essential]

/-- Additional links may have any duration at least the corresponding minimum. -/
theorem realization_iff (E : V → V → ℕ → Prop) :
    Realizes M E ↔
      (∀ x y n, core M x y n → E x y n) ∧ (∀ x y n, E x y n → M.d x y ≤ n) := by
  constructor
  · exact fun h => ⟨fun _ _ _ => forced M h, fun x y n e => h.1 x y n (.link e)⟩
  · rintro ⟨sub,lo⟩
    constructor
    · intro x y n p
      induction p with
      | stay x => exact le_of_eq ((M.zero x x).mpr rfl)
      | link e => exact lo _ _ _ e
      | join _ _ a b => exact (M.triangle _ _ _).trans (Nat.add_le_add a b)
    · have lift (x y : V) (n : ℕ) (p : Trip (core M) x y n) : Trip E x y n := by
        induction p with
        | stay x => exact .stay x
        | link e => exact .link (sub _ _ _ e)
        | join _ _ a b => exact .join a b
      exact fun x y => lift _ _ _ (core_route M x y)

end ISM.AffineTiming
