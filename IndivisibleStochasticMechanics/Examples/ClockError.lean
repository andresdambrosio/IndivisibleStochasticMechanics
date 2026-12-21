/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Examples.ClockAlphabet

/-!
# Approximate internal clock queries with private randomness

Chapter 20. An encoder sees a ray, the decoder gets a finite label and then one
binary query. We charge worst absolute probability error. Compare nested polygons
(Fawzi and Parrilo, arXiv:1404.3240, section 2.7.2).
-/

@[expose] public section
namespace ISM.ClockError
open ClockAlphabet ClockAlphabet.Ray
noncomputable section

abbrev Point := ℝ × ℝ

def square (p : Point) := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

/-- The optimum with three internal labels. -/
def d : ℝ := (5 - Real.sqrt 17)/8

private theorem bounds : 0 < d ∧ d < 1/8 ∧ 8*d^2 - 10*d + 1 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  unfold d
  have h' := Real.sqrt_nonneg 17
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private def score (p : Point) (u v : ℝ) := (p.1-1/2)*u + (p.2-1/2)*v
private def target (r u v : ℝ) := max |u| |v| / 2 - r*(|u|+|v|)

private def beats (p : Point) (u v : ℝ) := target d u v < score p u v

private def covers (a b c : Point) :=
  ∀ u v : ℝ, 0 < |u|+|v| → beats a u v ∨ beats b u v ∨ beats c u v

private theorem positive (u v : ℝ) (h : 0 < |u|+|v|) : 0 < target d u v := by
  unfold target
  nlinarith [le_max_left |u| |v|, le_max_right |u| |v|,
    mul_lt_mul_of_pos_right bounds.2.1 h]

private def flip (p : Point) : Point := (p.1,1-p.2)
private def swap (p : Point) : Point := (p.2,p.1)

private theorem flipped {a b c : Point} (h : covers a b c) :
    covers (flip a) (flip b) (flip c) := by
  intro u v hv
  have e (p : Point) : beats (flip p) u v = beats p u (-v) := by
    simp only [beats, flip, target, score, abs_neg]
    ring_nf
  rw [e, e, e]
  exact h u (-v) (by simpa)

private theorem swapped {a b c : Point} (h : covers a b c) :
    covers (swap a) (swap b) (swap c) := by
  intro u v hv
  have e (p : Point) : beats (swap p) u v = beats p v u := by
    simp only [beats, swap, target, score, max_comm |v| |u|]
    ring_nf
  rw [e, e, e]
  exact h v u (by rwa [add_comm])

private theorem cycle {a b c : Point} (h : covers a b c) : covers b c a := by
  intro u v hv
  exact (h u v hv).elim (fun z => .inr (.inr z)) (fun z => z.imp_right Or.inl)

private theorem exchange {a b c : Point} (h : covers a b c) : covers b a c := by
  intro u v hv
  rw [or_left_comm]
  exact h u v hv

private def boundary (p : Point) := square p ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)

-- Radial extension to the square boundary preserves every strict positive witness.
private theorem extend (p : Point) (hp : square p) :
    ∃ a, boundary a ∧ ∀ u v, 0 < |u|+|v| → beats p u v → beats a u v := by
  let s := 2 * max |p.1-1/2| |p.2-1/2|
  have hx : |p.1-1/2| ≤ s/2 := by unfold s; linarith [le_max_left |p.1-1/2| |p.2-1/2|]
  have hy : |p.2-1/2| ≤ s/2 := by unfold s; linarith [le_max_right |p.1-1/2| |p.2-1/2|]
  by_cases hs : 0 < s
  · have h1 : s ≤ 1 := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
      unfold s
      rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    let a : Point := ((p.1-1/2)/s+1/2, (p.2-1/2)/s+1/2)
    have coord (x : ℝ) (h : |x-1/2| ≤ s/2) :
        0 ≤ (x-1/2)/s+1/2 ∧ (x-1/2)/s+1/2 ≤ 1 := by
      rw [abs_le] at h
      constructor <;> field_simp <;> linarith
    refine ⟨a, ⟨⟨(coord _ hx).1, (coord _ hx).2, coord _ hy⟩, ?_⟩, ?_⟩
    · have ha : |p.1-1/2| = s/2 ∨ |p.2-1/2| = s/2 := by
        unfold s
        rcases max_choice |p.1-1/2| |p.2-1/2| with h | h
        · left; linarith
        · right; linarith
      dsimp [a]
      rcases ha with h | h
      · rcases le_total 0 (p.1-1/2) with l | l
        · rw [abs_of_nonneg l] at h; right; left; field_simp; linarith
        · rw [abs_of_nonpos l] at h; left; field_simp; linarith
      · rcases le_total 0 (p.2-1/2) with l | l
        · rw [abs_of_nonneg l] at h; right; right; right; field_simp; linarith
        · rw [abs_of_nonpos l] at h; right; right; left; field_simp; linarith
    · intro u v hv hb
      have e : score a u v = score p u v / s := by dsimp [score,a]; ring
      unfold beats at *
      rw [e, lt_div_iff₀ hs]
      nlinarith [positive u v hv]
  · refine ⟨(0,0), by norm_num [boundary, square], ?_⟩
    intro u v hv hb
    have x : p.1-1/2 = 0 := abs_nonpos_iff.mp (by linarith)
    have y : p.2-1/2 = 0 := abs_nonpos_iff.mp (by linarith)
    simp only [beats, score, x, y, zero_mul, zero_add] at hb
    exact absurd hb (not_lt.mpr (positive u v hv).le)


-- The direction (b-a,-1) tests the bottom target against the line through the base.
private theorem base {a b c h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : a+(b-a)*c ≤ h) (H : covers (0,a) (1,b) (c,h)) :
    a+b < 1/2 - 2*d := by
  have he := H (b-a) (-1) (by have := abs_nonneg (b-a); norm_num; linarith)
  have hu := abs_le.mpr (show -(a+b) ≤ b-a ∧ b-a ≤ a+b from ⟨by linarith, by linarith⟩)
  have hi := mul_le_mul_of_nonneg_left hu bounds.1.le
  have hm := le_max_right |b-a| (1:ℝ)
  norm_num [beats, target, score] at he
  have hlt : (1/2-d)*(a+b) < d := by
    rcases he with he | he | he <;> linarith
  apply lt_of_mul_lt_mul_left _ (by linarith [bounds.2.1] : 0 ≤ 1/2-d)
  linarith [bounds.2.2]

-- The left edge forces a linear upper bound on the horizontal coordinate c.
private theorem side {a b c h : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hh : h ≤ 1)
    (ha' : a < 1/2-2*d) (H : covers (0,a) (1,b) (c,h)) :
    d*c < d*(1/2-2*d) + a*(1/2-3*d) := by
  have ha1 : a < 1 := by linarith [bounds.1]
  have he := H (a-1) c (by rw [abs_of_neg (by linarith : a-1 < 0)]; linarith [abs_nonneg c])
  simp only [beats, score, target, abs_of_nonpos (sub_nonpos.mpr ha1.le),
    abs_of_nonneg hc] at he
  have hm := le_max_left (-(a-1)) c
  have hb' : a-1+c*(b-a) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr ha1.le)]
  have ht : (c-(1/2-2*d))*(1/2-d-a) < a*(1/2-3*d) := by
    rcases he with he | he | he <;> nlinarith [bounds.2.2]
  by_cases hx : c < 1/2-2*d
  · have hq : 0 < 1/2-3*d := by linarith [bounds.2.1]
    nlinarith [bounds.1]
  · nlinarith

private theorem mirror {a b c h : ℝ} (H : covers (0,a) (1,b) (c,h)) :
    covers (0,b) (1,a) (1-c,h) := by
  simpa [swap, flip] using exchange (swapped (flipped (swapped H)))

-- Combine the base inequality with both side bounds, reflecting horizontally.
private theorem above {a b c h : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) (hh : h ≤ 1)
    (hh' : a+(b-a)*c ≤ h) (H : covers (0,a) (1,b) (c,h)) : False := by
  have hi := base ha.1 hb.1 hh' H
  have he := side ha.1 hb.2 hc.1 hc.2 hh (by linarith [hb.1]) H
  have hf := side hb.1 ha.2 (sub_nonneg.mpr hc.2) (by linarith [hc.1]) hh
    (by linarith [ha.1]) (mirror H)
  have ht := mul_lt_mul_of_pos_right hi (show 0 < 1/2-3*d by linarith [bounds.2.1])
  linarith [bounds.2.2]

private theorem opposite {a b c : Point} (ha : square a) (hb : square b) (hc : square c)
    (H : covers a b c) (h₁ : a.1 = 0) (h₂ : b.1 = 1) : False := by
  obtain ⟨x,a⟩ := a
  obtain ⟨y,b⟩ := b
  obtain ⟨c,h⟩ := c
  dsimp at h₁ h₂
  subst x y
  obtain ⟨_,_,ha,ha'⟩ := ha
  obtain ⟨_,_,hb,hb'⟩ := hb
  obtain ⟨hc,hc',hh,hh'⟩ := hc
  dsimp at *
  rcases le_total (a+(b-a)*c) h with he | he
  · exact above ⟨ha,ha'⟩ ⟨hb,hb'⟩ ⟨hc,hc'⟩ hh' he H
  · exact above (a := 1-a) (b := 1-b) (h := 1-h) ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩ ⟨hc,hc'⟩ (by linarith) (by linarith) (flipped H)


-- Two points on the same vertical side can be replaced by its endpoints.
private theorem vertical {a b c : Point} (ha : square a) (hb : square b) (hc : square c)
    (H : covers a b c) (hx : a.1 = 0 ∨ a.1 = 1) (hy : b.1 = 0 ∨ b.1 = 1) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · apply opposite (a := swap (0,0)) (b := swap (0,1)) (c := swap c)
      (by norm_num [square, swap]) (by norm_num [square, swap])
      ⟨hc.2.2.1,hc.2.2.2,hc.1,hc.2.1⟩ _ rfl rfl
    apply swapped
    intro u v hv
    have h := H u v hv
    rcases h with h | h | h
    · simp only [beats, score, hx] at h ⊢
      rcases le_total v 0 with h' | h'
      · left; nlinarith [ha.2.2.1]
      · right; left; nlinarith [ha.2.2.2]
    · simp only [beats, score, hy] at h ⊢
      rcases le_total v 0 with h' | h'
      · left; nlinarith [hb.2.2.1]
      · right; left; nlinarith [hb.2.2.2]
    · exact Or.inr (Or.inr h)
  · exact opposite ha hb hc H hx hy
  · exact opposite hb ha hc (exchange H) hy hx
  · apply opposite (a := (0,1)) (b := (1,1)) (c := swap c)
      (by norm_num [square]) (by norm_num [square])
      ⟨hc.2.2.1,hc.2.2.2,hc.1,hc.2.1⟩ _ rfl rfl
    intro u v hv
    have h := swapped H u v hv
    rcases h with h | h | h
    · simp only [beats, score, swap, hx] at h ⊢
      rcases le_total u 0 with h' | h'
      · left; nlinarith [ha.2.2.1]
      · right; left; nlinarith [ha.2.2.2]
    · simp only [beats, score, swap, hy] at h ⊢
      rcases le_total u 0 with h' | h'
      · left; nlinarith [hb.2.2.1]
      · right; left; nlinarith [hb.2.2.2]
    · exact Or.inr (Or.inr h)

-- Of three boundary points two are on vertical sides or two on horizontal ones.
private theorem triangle {a b c : Point} (ha : square a) (hb : square b) (hc : square c)
    (H : covers a b c) : False := by
  obtain ⟨p,⟨hp,hp'⟩,fp⟩ := extend a ha
  obtain ⟨q,⟨hq,hq'⟩,fq⟩ := extend b hb
  obtain ⟨r,⟨hr,hr'⟩,fr⟩ := extend c hc
  have h : covers p q r := fun u v hv =>
    (H u v hv).imp (fp u v hv) (Or.imp (fq u v hv) (fr u v hv))
  have hs (x : Point) (hx : square x) : square (swap x) :=
    ⟨hx.2.2.1,hx.2.2.2,hx.1,hx.2.1⟩
  have either (x : Point) (hx : boundary x) :
      (x.1 = 0 ∨ x.1 = 1) ∨ ((swap x).1 = 0 ∨ (swap x).1 = 1) := by
    rw [or_assoc]; exact hx.2
  have h₁ := vertical hp hq hr h
  have h₂ := vertical hq hr hp (cycle h)
  have h₃ := vertical hr hp hq (cycle (cycle h))
  have h₄ := vertical (hs _ hp) (hs _ hq) (hs _ hr) (swapped h)
  have h₅ := vertical (hs _ hq) (hs _ hr) (hs _ hp) (cycle (swapped h))
  have h₆ := vertical (hs _ hr) (hs _ hp) (hs _ hq) (cycle (cycle (swapped h)))
  rcases either p ⟨hp,hp'⟩ with a | a <;> rcases either q ⟨hq,hq'⟩ with b | b <;>
    rcases either r ⟨hr,hr'⟩ with c | c <;> solve_by_elim


/-- One decoder point per label. Each ray has a single encoding distribution
shared by both possible queries. The site is supplied separately. -/
def Achieves (n : ℕ) (e : ℝ) : Prop :=
  ∃ (p : Fin n → Point) (w : Ray → Fin n → ℝ),
    (∀ i, square (p i)) ∧ ∀ a, IsProbDist (w a) ∧
    |(∑ i, w a i * (p i).1) - channel a| ≤ e ∧
    |(∑ i, w a i * (p i).2) - right a| ≤ e

private theorem extreme (u v : ℝ) :
    ∃ a, score (channel a,right a) u v = max |u| |v| / 2 := by
  rcases le_total |v| |u| with h | h
  · rw [max_eq_left h]
    rcases le_total 0 u with hu | hu
    · exact ⟨z0, by simp [score, channel, right, abs_of_nonneg hu]; ring⟩
    · exact ⟨z1, by simp [score, channel, right, abs_of_nonpos hu]; ring⟩
  · rw [max_eq_right h]
    rcases le_total 0 v with hv | hv
    · exact ⟨plus, by simp [score, channel, right, abs_of_nonneg hv]; ring⟩
    · exact ⟨minus, by simp [score, channel, right, abs_of_nonpos hv]; ring⟩

-- An error below r forces a strict support witness in every nonzero direction.
private theorem support {n : ℕ} {e r : ℝ} (M : Achieves n e) (he : e < r) :
    ∃ p : Fin n → Point, (∀ i, square (p i)) ∧
    ∀ u v, 0 < |u|+|v| → ∃ i, target r u v < score (p i) u v := by
  obtain ⟨p,w,hp,hw⟩ := M
  refine ⟨p,hp,?_⟩
  intro u v hv
  obtain ⟨a,ha⟩ := extreme u v
  obtain ⟨h,h₁,h₂⟩ := hw a
  by_contra! hf
  have high := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hf i) (h.nonneg i))
  have eq : ∑ i, w a i * score (p i) u v =
      ((∑ i, w a i * (p i).1)-1/2)*u + ((∑ i, w a i * (p i).2)-1/2)*v := by
    simp only [score, mul_add, ← mul_assoc, mul_sub, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, h.sum_eq_one, one_mul]
  rw [eq, ← Finset.sum_mul, h.sum_eq_one, one_mul] at high
  have err {x : ℝ} (hx : |x| ≤ e) (y : ℝ) : -(e*|y|) ≤ x*y := by
    have ht := mul_le_mul_of_nonneg_right hx (abs_nonneg y)
    rw [← abs_mul] at ht
    exact (abs_le.mp ht).1
  unfold target at high
  dsimp [score] at ha
  linarith [err h₁ u, err h₂ v, mul_lt_mul_of_pos_right he hv]

theorem three_lower {e : ℝ} (h : Achieves 3 e) : d ≤ e := by
  by_contra! he
  obtain ⟨p,hp,hc⟩ := support h he
  apply triangle (hp 0) (hp 1) (hp 2)
  intro u v hv
  obtain ⟨i,hi⟩ := hc u v hv
  fin_cases i
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr hi)

private theorem flat {r : ℝ} (hr : r ≤ 1/4) (a b : Point) (u v : ℝ)
    (hv : 0 < |u|+|v|) (eq : score a u v = score b u v)
    (h : ∀ x y, 0 < |x|+|y| → target r x y < score a x y ∨
      target r x y < score b x y) : False := by
  have hi := h u v hv
  have lo := h (-u) (-v) (by simpa)
  have hn : 0 ≤ target r u v := by
    unfold target
    linarith [le_max_left |u| |v|, le_max_right |u| |v|, mul_le_mul_of_nonneg_right hr hv.le]
  have neg (p : Point) : score p (-u) (-v) = -score p u v := by unfold score; ring
  rw [neg, neg, eq] at lo
  rw [eq] at hi
  simp only [or_self] at hi lo
  unfold target at lo
  rw [abs_neg, abs_neg] at lo
  unfold target at hi hn
  linarith

theorem two_lower {e : ℝ} (h : Achieves 2 e) : 1/4 ≤ e := by
  by_contra! he
  obtain ⟨p,hp,hc⟩ := support h he
  have hh (x y : ℝ) (hx : 0 < |x|+|y|) :
      target (1/4) x y < score (p 0) x y ∨ target (1/4) x y < score (p 1) x y := by
    obtain ⟨i,hi⟩ := hc x y hx
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  by_cases hx : (p 0).1 = (p 1).1
  · exact flat le_rfl _ _ 1 0 (by norm_num) (by simp [score,hx]) hh
  · apply flat le_rfl _ _ ((p 0).2-(p 1).2) ((p 1).1-(p 0).1) _ _ hh
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx)))
    · unfold score; ring

theorem one_lower {e : ℝ} (h : Achieves 1 e) : 1/2 ≤ e := by
  obtain ⟨p,w,_,hw⟩ := h
  have h₀ := (hw z0).2.1
  have h₁ := (hw z1).2.1
  have he (a : Ray) : w a 0 = 1 := by simpa using (hw a).1.sum_eq_one
  simp [he, channel, abs_le] at h₀ h₁
  linarith


/-- Two diagonal corners suffice for quarter error. -/
def diagonal : Ray → Fin 2 → ℝ
  | z0 | plus => ![1/4,3/4]
  | z1 | minus => ![3/4,1/4]

/-- (0,0), (1,q), (q,1) where q = 1/2 - 2d. -/
def trianglePoints : Fin 3 → Point := ![(0,0),(1,1/2-2*d),(1/2-2*d,1)]

def triangleMix : Ray → Fin 3 → ℝ
  | z0 => ![0,7/8-d/4,1/8+d/4]
  | plus => ![0,1/8+d/4,7/8-d/4]
  | z1 => ![1/2+d,0,1/2-d]
  | minus => ![1/2+d,1/2-d,0]

theorem one : IsLeast {e | Achieves 1 e} (1/2) := by
  refine ⟨⟨fun _ => (1/2,1/2), fun _ _ => 1, fun _ => by norm_num [square], ?_⟩,
    fun _ h => one_lower h⟩
  intro a
  refine ⟨⟨fun _ => by norm_num, by simp⟩, ?_⟩
  cases a <;> norm_num [channel, right, abs_le]

theorem two : IsLeast {e | Achieves 2 e} (1/4) := by
  refine ⟨⟨![(0,0),(1,1)], diagonal, ?_, ?_⟩, fun _ h => two_lower h⟩
  · intro i; fin_cases i <;> norm_num [square]
  · intro a
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> cases a <;> norm_num [diagonal]
    · cases a <;> norm_num [diagonal, Fin.sum_univ_two]
    · cases a <;> norm_num [diagonal, Fin.sum_univ_two, channel, right, abs_le]

theorem three : IsLeast {e | Achieves 3 e} d := by
  have hd := bounds
  refine ⟨⟨trianglePoints, triangleMix, ?_, ?_⟩, fun _ h => three_lower h⟩
  · intro i
    fin_cases i <;> norm_num [trianglePoints,square] <;> constructor <;> linarith
  · intro a
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> cases a <;> norm_num [triangleMix] <;> linarith
    · cases a <;> simp [triangleMix, Fin.sum_univ_three] <;> ring
    · cases a <;> norm_num [triangleMix, trianglePoints, Fin.sum_univ_three,
        channel, right, abs_le, abs_of_pos (show 0 < 1/2-d by linarith),
        abs_of_pos (show 0 < 1/2-2*d by linarith)] <;> repeat' constructor
      all_goals linarith

theorem four : IsLeast {e | Achieves 4 e} 0 := by
  constructor
  · let idx : Ray → Fin 4 := fun a => match a with
      | z0 => 0 | plus => 1 | z1 => 2 | minus => 3
    refine ⟨![(1,1/2),(1/2,1),(0,1/2),(1/2,0)], fun a i => if i = idx a then 1 else 0, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [square]
    · intro a
      refine ⟨⟨fun i => by by_cases hi : i = idx a <;> simp [hi], by simp⟩, ?_⟩
      cases a <;> simp [idx, channel, right]
  · rintro e ⟨_,_,_,hw⟩
    exact le_trans (abs_nonneg _) (hw z0).2.1

end
end ISM.ClockError
