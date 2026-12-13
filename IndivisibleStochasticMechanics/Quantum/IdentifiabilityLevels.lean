/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Identifiability

/-!
# The transition probabilities fix a generic Hamiltonian, levels included

`Quantum/Identifiability` shows that `Γ(t)ᵢⱼ = |U(t)ᵢⱼ|²` at every time fixes a generic `H` up to
gauge, energy shift and `H ↦ -H̄`, *provided the levels of `H'` are known* to be those of `H` up to
a shift or a reflection. Here we remove that hypothesis for levels in general position.

The argument has two steps.

* **The frequencies are read off `Γ(t)`** (`ISM.exists_sub_eq_sub_of_normSq_eq`). In the Bohr
  expansion of `Γ(t)ᵢᵢ`, the coefficient of `λₐ - λ_b` is `|Vᵢₐ|² |Vᵢ_b|²`, which is not zero when
  the eigenvectors have no zero entry. So every Bohr frequency of `H` is one of `H'`. Counting
  ordered pairs, `H'` has no other nonzero frequency, and its levels are distinct.
* **The frequencies fix the levels** (`ISM.exists_equiv_levels_of_frequencies`). This is the
  *turnpike problem*: recover a set of points from its differences. Two sets can share all their
  differences (they are *homometric*); for Golomb rulers (all differences distinct) S. Piccard
  claimed in 1939 that this forces congruence, G. S. Bloom found the counterexample
  `{0, 1, 4, 10, 12, 17}`, `{0, 1, 8, 11, 13, 17}` (J. Combin. Theory A 22, 378 (1977)), and
  A. Bekir and S. W. Golomb showed that it is the only one (IEEE Trans. Inf. Theory 53, 2864
  (2007)). We prove an elementary special case: if all differences are distinct and three of them
  add up to zero only around a triangle `a → b → c → a`, then the differences fix the levels up to
  a shift and a reflection. Both conditions hold when the levels form a `B₃` set (all sums of three
  levels are distinct up to order), so they fail only on finitely many hyperplanes. The proof
  fixes a level `a₀` and shows that the pairs matching the frequencies `λ'_b - λ'_{a₀}` all share
  their first level or all share their second.

Then `forall_normSq_hamiltonianEvolution_eq_iff` or its reflected version applies:
`ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels`.

That `Γ(t)` contains the Bohr frequencies is standard; the turnpike and homometry results are
cited above. As far as we know, the statement for the transition probabilities of an indivisible
process and its proof are ours.

## Main results

* `ISM.exists_equiv_levels_of_frequencies`: differences in general position fix the levels up to
  a shift and a reflection.
* `ISM.exists_sub_eq_sub_of_normSq_eq`: the nonzero Bohr frequencies of `H'` are those of `H`.
* `ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels`: for `H` generic, same
  `Γ(t)` at every time iff `H' = D H D† + c` or `H' = c - D H̄ D†`, with no hypothesis on `H'`
  beyond being Hermitian.
-/

@[expose] public section

open Matrix Complex

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Differences in general position fix the levels.** Let the differences `λₐ - λ_b` (`a ≠ b`)
be distinct, and let three of them add up to zero only around a triangle `a → b → c → a`. If every
difference of `λ'` is a difference of `λ`, on at least three indices, then `λ'` is `λ` relabeled
and shifted, or relabeled and reflected. An elementary case of Piccard's theorem on Golomb rulers
(Bekir and Golomb, IEEE Trans. Inf. Theory 53, 2864 (2007)). -/
theorem exists_equiv_levels_of_frequencies {l l' : n → ℝ}
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (htri : ∀ a b c d e f, a ≠ b → c ≠ d → e ≠ f →
      l a - l b + (l c - l d) + (l e - l f) = 0 →
        (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a))
    (hfreq : ∀ a' b', a' ≠ b' → ∃ a b, a ≠ b ∧ l' a' - l' b' = l a - l b)
    {a₀ b₀ c₀ : n} (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀) :
    ∃ (s : n ≃ n) (c : ℝ), (∀ a, l' (s a) = l a + c) ∨ (∀ a, l' (s a) = c - l a) := by
  -- The levels of `l'` are distinct.
  have hinj : Function.Injective l' := by
    intro x y hxy
    by_contra hne
    obtain ⟨a, b, hab, he⟩ := hfreq x y hne
    rw [hxy, sub_self] at he
    exact hab (hgap a b a a hab (by rw [← he, sub_self])).2.symm
  -- A pair of levels of `l` for every pair of levels of `l'`.
  have h2 : ∀ a' b', ∃ a b, a' ≠ b' → a ≠ b ∧ l' a' - l' b' = l a - l b := by
    intro a' b'
    by_cases h : a' = b'
    · exact ⟨a₀, a₀, fun h' => absurd h h'⟩
    · obtain ⟨a, b, hne, he⟩ := hfreq a' b' h
      exact ⟨a, b, fun _ => ⟨hne, he⟩⟩
  choose A B hAB using h2
  -- Two pairs `(b, a₀)`, `(c, a₀)` give pairs of `l` with a common tail or a common head.
  have hshare : ∀ b c, b ≠ a₀ → c ≠ a₀ → b ≠ c →
      A b a₀ = A c a₀ ∨ B b a₀ = B c a₀ := by
    intro b c hb hc hbc'
    obtain ⟨n1, e1⟩ := hAB b a₀ hb
    obtain ⟨n2, e2⟩ := hAB c a₀ hc
    obtain ⟨n3, e3⟩ := hAB c b hbc'.symm
    have hsum : l (A b a₀) - l (B b a₀) + (l (B c a₀) - l (A c a₀)) +
        (l (A c b) - l (B c b)) = 0 := by
      rw [← e1, ← e3]; linarith
    rcases htri _ _ _ _ _ _ n1 n2.symm n3 hsum with ⟨h, -, -⟩ | ⟨-, -, h⟩
    · exact Or.inr h
    · exact Or.inl h.symm
  -- Different pairs `(b, a₀)` give different pairs of `l`.
  have hdist : ∀ b c, b ≠ a₀ → c ≠ a₀ → A b a₀ = A c a₀ → B b a₀ = B c a₀ → b = c := by
    intro b c hb hc h1 h2
    obtain ⟨-, e1⟩ := hAB b a₀ hb
    obtain ⟨-, e2⟩ := hAB c a₀ hc
    apply hinj
    have := e1.trans (by rw [h1, h2] : l (A b a₀) - l (B b a₀) = l (A c a₀) - l (B c a₀))
    linarith [this.trans e2.symm]
  have hb₀ : b₀ ≠ a₀ := hab.symm
  have hc₀ : c₀ ≠ a₀ := hac.symm
  -- The bijection from an injective map.
  have hbij : ∀ t : n → n, Function.Injective t → Function.Bijective t := fun t ht =>
    ⟨ht, Finite.injective_iff_surjective.1 ht⟩
  rcases hshare b₀ c₀ hb₀ hc₀ hbc with htail | hhead
  · -- Common tail `x₀`: reflected levels.
    have hall : ∀ b, b ≠ a₀ → A b a₀ = A b₀ a₀ := by
      intro b hb
      by_cases e₁ : b = b₀
      · rw [e₁]
      by_cases e₂ : b = c₀
      · rw [e₂, htail]
      rcases hshare b c₀ hb hc₀ e₂ with h | h
      · rw [h, htail]
      rcases hshare b b₀ hb hb₀ e₁ with h' | h'
      · exact h'
      exact absurd (hdist b₀ c₀ hb₀ hc₀ htail (h'.symm.trans h)) hbc
    set t : n → n := fun b => if b = a₀ then A b₀ a₀ else B b a₀ with ht
    have hl : ∀ b, l' b = (l' a₀ + l (A b₀ a₀)) - l (t b) := by
      intro b
      by_cases hb : b = a₀
      · simp [ht, hb]
      · have e := (hAB b a₀ hb).2
        rw [hall b hb] at e
        simp only [ht, hb, ite_false]
        linarith
    have htinj : Function.Injective t := fun x y hxy => hinj (by rw [hl x, hl y, hxy])
    let e := Equiv.ofBijective t (hbij t htinj)
    refine ⟨e.symm, l' a₀ + l (A b₀ a₀), Or.inr fun a => ?_⟩
    rw [hl]
    have : t (e.symm a) = a := e.apply_symm_apply a
    rw [this]
  · -- Common head `y₀`: shifted levels.
    have hall : ∀ b, b ≠ a₀ → B b a₀ = B b₀ a₀ := by
      intro b hb
      by_cases e₁ : b = b₀
      · rw [e₁]
      by_cases e₂ : b = c₀
      · rw [e₂, hhead]
      rcases hshare b c₀ hb hc₀ e₂ with h | h
      · rcases hshare b b₀ hb hb₀ e₁ with h' | h'
        · exact absurd (hdist b₀ c₀ hb₀ hc₀ (h'.symm.trans h) hhead) hbc
        · exact h'
      · rw [h, hhead]
    set t : n → n := fun b => if b = a₀ then B b₀ a₀ else A b a₀ with ht
    have hl : ∀ b, l' b = l (t b) + (l' a₀ - l (B b₀ a₀)) := by
      intro b
      by_cases hb : b = a₀
      · simp [ht, hb]
      · have e := (hAB b a₀ hb).2
        rw [hall b hb] at e
        simp only [ht, hb, ite_false]
        linarith
    have htinj : Function.Injective t := fun x y hxy => hinj (by rw [hl x, hl y, hxy])
    let e := Equiv.ofBijective t (hbij t htinj)
    refine ⟨e.symm, l' a₀ - l (B b₀ a₀), Or.inl fun a => ?_⟩
    rw [hl]
    have : t (e.symm a) = a := e.apply_symm_apply a
    rw [this]

/-- **The Bohr frequencies are read off `Γ(t)`.** If `H` has nondegenerate Bohr frequencies and
eigenvectors with no zero entry, and `H'` has the same transition probabilities at every time,
then every difference of levels of `H'` is a difference of levels of `H`. -/
theorem exists_sub_eq_sub_of_normSq_eq {H H' V V' : Matrix n n ℂ} {l l' : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hV' : V' ∈ unitaryGroup n ℂ) (hH' : H' = V' * diagonal (fun a => (l' a : ℂ)) * star V')
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (hsupp : ∀ i a, V i a ≠ 0)
    (hΓ : ∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) :
    ∀ a' b', a' ≠ b' → ∃ a b, a ≠ b ∧ l' a' - l' b' = l a - l b := by
  -- Every frequency of `H` is a frequency of `H'`.
  have hcover : ∀ a b, a ≠ b → ∃ p : n × n, l' p.1 - l' p.2 = l a - l b := by
    intro a b hne
    by_contra hno
    push Not at hno
    obtain ⟨i⟩ : Nonempty n := ⟨a⟩
    have hdiff : ∀ t : ℝ, ∑ p : (n × n) ⊕ (n × n),
        Sum.elim (fun p => V i p.1 * star (V i p.1) * V i p.2 * star (V i p.2))
          (fun p => -(V' i p.1 * star (V' i p.1) * V' i p.2 * star (V' i p.2))) p *
        bohrChar (Sum.elim (fun p : n × n => l p.1 - l p.2)
          (fun p : n × n => l' p.1 - l' p.2) p) (Multiplicative.ofAdd t) = 0 := by
      intro t
      have e1 := normSq_hamiltonianEvolution_apply hV hH t i i
      have e2 := normSq_hamiltonianEvolution_apply hV' hH' t i i
      rw [hΓ t i i, e2] at e1
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
        Fintype.sum_prod_type]
      rw [← e1, add_neg_cancel]
    have h0 := sum_ite_eq_zero_of_forall_sum_bohrChar _ _ hdiff (l a - l b)
    rw [Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr] at h0
    rw [Finset.sum_eq_single (a, b), Finset.sum_eq_zero] at h0
    · simp only [ite_true, add_zero] at h0
      have h1 : star (V i a) * V i a ≠ 0 := mul_ne_zero (star_ne_zero.2 (hsupp i a)) (hsupp i a)
      have h2 : star (V i b) * V i b ≠ 0 := mul_ne_zero (star_ne_zero.2 (hsupp i b)) (hsupp i b)
      exact mul_ne_zero h1 h2 (by linear_combination h0)
    · intro p _
      simp [hno p]
    · intro p _ hp
      refine ite_eq_right_iff.mpr fun hg => absurd ?_ hp
      obtain ⟨h1, h2⟩ := hgap a b p.1 p.2 hne hg.symm
      exact Prod.ext h1.symm h2.symm
    · simp
  -- So the off-diagonal pairs of `H` inject into those of `H'`, hence biject.
  have hne0 : ∀ a b, a ≠ b → l a - l b ≠ 0 := fun a b hne h0 =>
    hne (hgap a b a a hne (by rw [h0, sub_self])).2.symm
  let P := {p : n × n // p.1 ≠ p.2}
  have hF : ∀ p : P, ∃ q : P, l' q.1.1 - l' q.1.2 = l p.1.1 - l p.1.2 := by
    rintro ⟨⟨a, b⟩, hne⟩
    obtain ⟨q, hq⟩ := hcover a b hne
    refine ⟨⟨q, fun h => hne0 a b hne ?_⟩, hq⟩
    rw [← hq, h, sub_self]
  choose F hF using hF
  have hFinj : Function.Injective F := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
    have e := (hF ⟨(a, b), hab⟩).symm.trans ((congrArg (fun q : P => l' q.1.1 - l' q.1.2) h).trans
      (hF ⟨(c, d), hcd⟩))
    obtain ⟨h1, h2⟩ := hgap a b c d hab e
    subst h1; subst h2; rfl
  intro a' b' hne
  obtain ⟨⟨⟨a, b⟩, hab⟩, hp⟩ := Finite.injective_iff_surjective.1 hFinj ⟨(a', b'), hne⟩
  refine ⟨a, b, hab, ?_⟩
  have := hF ⟨(a, b), hab⟩
  rw [hp] at this
  exact this

/-- Reversing time and energy, with a gauge and a shift, keeps `Γ(t)`. -/
theorem normSq_hamiltonianEvolution_sub_diagonal_conj {H V : Matrix n n ℂ} {l : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) (c : ℝ) (t : ℝ) (i j : n) :
    ‖hamiltonianEvolution ((c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d))
        t i j‖ ^ 2 = ‖hamiltonianEvolution H t i j‖ ^ 2 := by
  set d' : n → ℂ := fun i => starRingEnd ℂ (d i)
  have hd' : ∀ i, star (d' i) * d' i = 1 := fun i =>
    star_mul_self_of_norm_eq_one (by simpa [d'] using hd i)
  have hmapD : (diagonal d' * H * star (diagonal d')).map (starRingEnd ℂ) =
      diagonal d * H.map (starRingEnd ℂ) * star (diagonal d) := by
    ext i j
    rw [map_apply, diagonal_mul_mul_star_diagonal_apply, diagonal_mul_mul_star_diagonal_apply]
    simp [d']
  have e : (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d) =
      -(diagonal d' * H * star (diagonal d') + ((-c : ℝ) : ℂ) • 1).map (starRingEnd ℂ) := by
    rw [Matrix.map_add (starRingEnd ℂ) (map_add _), hmapD]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sub_eq_add_neg, add_comm]
    · simp [one_apply_ne hij]
  rw [e]
  have hX : diagonal d' * H * star (diagonal d') + ((-c : ℝ) : ℂ) • 1 =
      (diagonal d' * V) * diagonal (fun a => ((l a + -c : ℝ) : ℂ)) *
        star (diagonal d' * V) := diagonal_conj_add_eq_of_spectral hV hH hd' (-c)
  rw [normSq_hamiltonianEvolution_neg_map_conj (mul_mem (diagonal_mem_unitaryGroup hd') hV)
    hX, normSq_hamiltonianEvolution_diagonal_conj_add hV hH hd']

/-- **The transition probabilities fix a generic Hamiltonian, levels included.** Let
`H = V diag(λ) V†` have eigenvectors with no zero entry, on at least three configurations, and
levels whose differences are distinct and add up to zero in threes only around a triangle (true
when the levels form a `B₃` set). Then any Hermitian `H'` has the same `Γ(t)` as `H` at every
time if and only if `H' = D H D† + c` or `H' = c - D H̄ D†`, with `D` a diagonal matrix of
phases and `c` real. -/
theorem forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels {H H' V : Matrix n n ℂ}
    {l : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hH' : H'.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (htri : ∀ a b c d e f, a ≠ b → c ≠ d → e ≠ f →
      l a - l b + (l c - l d) + (l e - l f) = 0 →
        (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a))
    (hsupp : ∀ i a, V i a ≠ 0) {a₀ b₀ c₀ : n} (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hbc : b₀ ≠ c₀) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∃ c : ℝ,
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1 ∨
        H' = (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d) := by
  have hV' := (hH'.eigenvectorUnitary).2
  have hH'' := eq_eigenvectorUnitary_mul_diagonal_mul_star hH'
  constructor
  · intro hΓ
    obtain ⟨s, c, hs | hs⟩ := exists_equiv_levels_of_frequencies hgap htri
      (exists_sub_eq_sub_of_normSq_eq hV hH hV' hH'' hgap hsupp hΓ) hab hac hbc
    · obtain ⟨d, hd, e⟩ := (forall_normSq_hamiltonianEvolution_eq_iff hV hH hV' hH'' hgap hsupp
        hab hac hbc hs).1 hΓ
      exact ⟨d, hd, c, Or.inl e⟩
    · obtain ⟨d, hd, e⟩ := (forall_normSq_hamiltonianEvolution_eq_iff_of_reflect hV hH hV' hH''
        hgap hsupp hab hac hbc hs).1 hΓ
      exact ⟨d, hd, c, Or.inr e⟩
  · rintro ⟨d, hd, c, rfl | rfl⟩ t i j
    · exact (normSq_hamiltonianEvolution_diagonal_conj_add hV hH
        (fun i => star_mul_self_of_norm_eq_one (hd i)) c t i j).symm
    · exact (normSq_hamiltonianEvolution_sub_diagonal_conj hV hH hd c t i j).symm

end ISM
