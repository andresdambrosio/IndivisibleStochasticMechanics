/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.GenericMemory

/-!
# What the transition probabilities say about the Hamiltonian

An indivisible process built from a Hamiltonian is observed through its transition probabilities
`Γ(t)ᵢⱼ = |U(t)ᵢⱼ|²`, `U(t) = e^{-itH}`. Which Hamiltonians give the same `Γ(t)` at every time?
Three operations never change it:

* a **gauge** `H ↦ D H D†` with `D` a diagonal matrix of phases (`|D M D'|² = |M|²`),
* an **energy shift** `H ↦ H + c` (a global phase of `U(t)`), and
* **reversing time and energy** `H ↦ -H̄` (`e^{itH̄}` is the entrywise conjugate of `e^{-itH}`).

We show that, for a generic `H`, these are the only ones, provided the energy levels are known
up to a shift and a reflection: if `H` has nondegenerate Bohr frequencies and eigenvectors with no
zero entry, on at least three configurations, and `H'` has the levels of `H` up to a shift `c`,
then `H'` has the same `Γ(t)` at every time iff `H' = D H D† + c`
(`ISM.forall_normSq_hamiltonianEvolution_eq_iff`); if the levels of `H'` are those of `H`
reflected, iff `H' = c - D H̄ D†` (`ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_reflect`).

The proof expands `|U(t)ᵢⱼ|²` in Bohr frequencies (`ISM.normSq_hamiltonianEvolution_apply`): the
coefficient of `λₐ - λ_b` is `wᵢ w̄ⱼ` with `wᵢ = Vᵢₐ V̄ᵢ_b`. Dedekind's lemma separates the
frequencies, and a nondegenerate frequency isolates one pair, so `Γ(t)` fixes each `w` up to a
phase. With three or more configurations, these products fix `V` up to phases on its rows and on
its columns (`ISM.exists_eq_mul_mul_of_forall_ne`): the row phases are the gauge, the column
phases cancel in `H`.

The levels are needed to tell which pair of eigenvectors each frequency belongs to. The
frequencies themselves are read off `Γ(t)`, and for three levels they fix the levels up to a shift
and a reflection; but from six levels on, two different sets of levels can have the same
differences (homometric sets, such as the Golomb rulers `{0, 1, 4, 10, 12, 17}` and
`{0, 1, 8, 11, 13, 17}`), so the hypothesis is not automatic.

That gauge phases drop out of transition probabilities is standard in the theory of chiral
quantum walks (Zimborás et al., arXiv:1208.4049), and identifying a Hamiltonian from measured
dynamics is a classic inverse problem (Le Bris, Mirrahimi, Rabitz and Turinici, ESAIM: COCV 13,
378 (2007); Burgarth and Yuasa, Phys. Rev. Lett. 108, 080502 (2012), arXiv:1104.0583). As far
as we know, the statement for the transition probabilities of an indivisible process, its
conditions and the proof are ours.

## Main results

* `ISM.normSq_hamiltonianEvolution_apply`: the Bohr expansion of `|U(t)ᵢⱼ|²`.
* `ISM.forall_normSq_hamiltonianEvolution_eq_iff`: same `Γ(t)` iff gauge and shift.
* `ISM.forall_normSq_hamiltonianEvolution_eq_iff_of_reflect`: the mirrored case.
* `ISM.normSq_hamiltonianEvolution_neg_map_conj`: `-H̄` has the same `Γ(t)` as `H`.
-/

@[expose] public section

open Matrix Complex

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The entries of `V diag(f) V†`. -/
theorem mul_diagonal_mul_star_apply (V : Matrix n n ℂ) (f : n → ℂ) (i j : n) :
    (V * diagonal f * star V) i j = ∑ a, V i a * f a * star (V j a) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_diagonal, star_apply]

/-- Mathlib's eigendecomposition `H = V diag(λ) V†` of a Hermitian matrix, in the form used
here. -/
theorem eq_eigenvectorUnitary_mul_diagonal_mul_star {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun a => (hH.eigenvalues a : ℂ)) * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hH.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply]
  rfl

/-- `U(t) = V e^{-itΛ} V†` for any decomposition `H = V diag(λ) V†` with `V` unitary. -/
theorem hamiltonianEvolution_eq_of_spectral {H V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    {l : n → ℝ} (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V) (t : ℝ) :
    hamiltonianEvolution H t = V * diagonal (fun a => cexp (-(t : ℂ) * I * l a)) * star V := by
  have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem hV
  have h2 : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  let u : (Matrix n n ℂ)ˣ := ⟨V, star V, h1, h2⟩
  have hH' : (-(t : ℂ) * I) • H = (u : Matrix n n ℂ) *
      diagonal (fun a => -(t : ℂ) * I * (l a : ℂ)) * (↑u⁻¹ : Matrix n n ℂ) := by
    rw [hH]
    simp only [u, Units.inv_mk]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    simp [diagonal_apply]
  rw [hamiltonianEvolution, hH', Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
  simp [u, ← Complex.exp_eq_exp_ℂ]

/-- **The Bohr expansion of the transition probabilities.**
`|U(t)ᵢⱼ|² = ∑ₐ_b Vᵢₐ V̄ⱼₐ Vⱼ_b V̄ᵢ_b e^{-it(λₐ - λ_b)}`. -/
theorem normSq_hamiltonianEvolution_apply {H V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    {l : n → ℝ} (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V) (t : ℝ) (i j : n) :
    ((‖hamiltonianEvolution H t i j‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, V i a * star (V j a) * V j b * star (V i b) *
        bohrChar (l a - l b) (Multiplicative.ofAdd t) := by
  rw [hamiltonianEvolution_eq_of_spectral hV hH t, mul_diagonal_mul_star_apply, Complex.sq_norm,
    ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc : cexp (-(t : ℂ) * I * (l a : ℂ)) * star (cexp (-(t : ℂ) * I * (l b : ℂ))) =
      bohrChar (l a - l b) (Multiplicative.ofAdd t) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [bohrChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    congr 1
    simp [Complex.conj_ofReal]
    ring
  rw [← hc]
  simp only [star_mul', star_star]
  generalize cexp (-(t : ℂ) * I * (l a : ℂ)) = x
  generalize star (cexp (-(t : ℂ) * I * (l b : ℂ))) = y
  ring

/-- Dedekind's lemma, fiber by fiber. -/
theorem sum_ite_eq_zero_of_forall_sum_bohrChar {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (f : ι → ℂ) (h : ∀ t : ℝ, ∑ p, f p * bohrChar (g p) (Multiplicative.ofAdd t) = 0)
    (ω : ℝ) : ∑ p, (if g p = ω then f p else 0) = 0 := by
  classical
  set F := Finset.univ.image g
  have key : ∀ t : ℝ, ∑ p, f p * bohrChar (g p) (Multiplicative.ofAdd t) =
      ∑ ω ∈ F, (∑ p, if g p = ω then f p else 0) * bohrChar ω (Multiplicative.ofAdd t) := by
    intro t
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := F)
        (fun p _ => Finset.mem_image_of_mem g (Finset.mem_univ p))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [hp]
    · simp
  by_cases hω : ω ∈ F
  · refine linearIndependent_iff'.1 bohrChar_linearIndependent F
      (fun ω => ∑ p, if g p = ω then f p else 0) ?_ ω hω
    funext t
    have h' := h (Multiplicative.toAdd t)
    rw [key, ofAdd_toAdd] at h'
    simpa [Finset.sum_apply] using h'
  · refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp
    · exact absurd (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩) hω
    · rfl

omit [Fintype n] in
/-- For a matrix `V` with no zero entry and at least three indices, the products
`Vᵢₐ V̄ⱼₐ Vⱼ_b V̄ᵢ_b` over pairs `a ≠ b` fix `V` up to phases on rows and on columns. -/
theorem exists_eq_mul_mul_of_forall_ne {V W : Matrix n n ℂ} (hV : ∀ i a, V i a ≠ 0)
    {a₀ b₀ c₀ : n} (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀)
    (h : ∀ a b, a ≠ b → ∀ i j, W i a * star (W j a) * W j b * star (W i b) =
      V i a * star (V j a) * V j b * star (V i b)) :
    ∃ d e : n → ℂ, (∀ i, star (d i) * d i = 1) ∧ (∀ a, star (e a) * e a = 1) ∧
      ∀ i a, W i a = d i * V i a * e a := by
  -- Moduli.
  have hsv : ∀ i a, star (V i a) * V i a ≠ 0 := fun i a =>
    mul_ne_zero (star_ne_zero.2 (hV i a)) (hV i a)
  have hm : ∀ i a, star (W i a) * W i a = star (V i a) * V i a := by
    intro i a
    obtain ⟨b, c, hab', hac', hbc'⟩ : ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      by_cases h1 : a = a₀
      · exact ⟨b₀, c₀, h1 ▸ hab, h1 ▸ hac, hbc⟩
      · by_cases h2 : a = b₀
        · exact ⟨a₀, c₀, h1, h2 ▸ hbc, hac⟩
        · exact ⟨a₀, b₀, h1, h2, hab⟩
    set x : n → ℂ := fun a => star (W i a) * W i a
    set y : n → ℂ := fun a => star (V i a) * V i a
    have e : ∀ a b, a ≠ b → x a * x b = y a * y b := by
      intro a b hne
      have := h a b hne i i
      simp only [x, y]
      linear_combination this
    have hx : ∀ a, x a = ((Complex.normSq (W i a) : ℝ) : ℂ) := fun a => by
      simp only [x, Complex.star_def, mul_comm, Complex.mul_conj]
    have hy : ∀ a, y a = ((Complex.normSq (V i a) : ℝ) : ℂ) := fun a => by
      simp only [y, Complex.star_def, mul_comm, Complex.mul_conj]
    have hyne : y b * y c ≠ 0 := mul_ne_zero (hsv i b) (hsv i c)
    have hsq : x a ^ 2 = y a ^ 2 := by
      have h1 : x a ^ 2 * (x b * x c) = y a ^ 2 * (y b * y c) := by
        linear_combination (x a * x c) * e a b hab' + (y a * y b) * e a c hac'
      rw [e b c hbc'] at h1
      exact mul_right_cancel₀ hyne h1
    rw [hx, hy] at hsq
    have hsq' : Complex.normSq (W i a) ^ 2 = Complex.normSq (V i a) ^ 2 := by
      exact_mod_cast hsq
    have := (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      two_ne_zero).1 hsq'
    change x a = y a
    rw [hx, hy, this]
  have hW : ∀ i a, W i a ≠ 0 := fun i a hw => hsv i a (by rw [← hm, hw]; simp)
  -- Phases.
  let d : n → ℂ := fun i => W i a₀ / V i a₀
  let e : n → ℂ := fun a => W a₀ a / (d a₀ * V a₀ a)
  have hd : ∀ i, star (d i) * d i = 1 := by
    intro i
    simp only [d, star_div₀]
    rw [div_mul_div_comm, hm, div_self (hsv i a₀)]
  have hdne : ∀ i, d i ≠ 0 := fun i hd0 => by simpa [hd0] using hd i
  have hda : d a₀ * V a₀ a₀ = W a₀ a₀ := div_mul_cancel₀ _ (hV _ _)
  refine ⟨d, e, hd, fun a => ?_, fun i a => ?_⟩
  · simp only [e, star_div₀, star_mul']
    rw [div_mul_div_comm, hm, show star (d a₀) * star (V a₀ a) * (d a₀ * V a₀ a) =
      (star (d a₀) * d a₀) * (star (V a₀ a) * V a₀ a) by ring, hd, one_mul,
      div_self (hsv a₀ a)]
  · by_cases ha : a = a₀
    · rw [ha]
      have he0 : e a₀ = 1 := by
        simp only [e]
        rw [hda, div_self (hW a₀ a₀)]
      rw [he0, mul_one]
      exact (div_mul_cancel₀ _ (hV i a₀)).symm
    · have key := h a a₀ ha i a₀
      have T : star (V a₀ a) * star (V i a₀) *
          (W i a * W a₀ a₀ * V a₀ a * V i a₀ - V i a * V a₀ a₀ * W a₀ a * W i a₀) = 0 := by
        linear_combination (W a₀ a * W i a₀) * key -
          W i a * W a₀ a₀ * (star (W i a₀) * W i a₀) * hm a₀ a -
          W i a * W a₀ a₀ * (star (V a₀ a) * V a₀ a) * hm i a₀
      have T' := (mul_eq_zero.1 T).resolve_left
        (mul_ne_zero (star_ne_zero.2 (hV a₀ a)) (star_ne_zero.2 (hV i a₀)))
      have h1 := hV i a₀
      have h2 := hV a₀ a
      have h3 := hW a₀ a₀
      have h4 := hV a₀ a₀
      simp only [e, d]
      field_simp
      linear_combination T'

/-- **The transition probabilities of a generic Hamiltonian fix it, given its levels.** Let
`H = V diag(λ) V†` have nondegenerate Bohr frequencies and eigenvectors with no zero entry, on at
least three configurations. If `H' = V' diag(λ') V'†` has the same levels up to a shift `c`
(`λ'(s a) = λ a + c` for a relabeling `s`) and the same transition probabilities
`|U(t)ᵢⱼ|²` at every time, then `H' = D H D† + c` for a diagonal unitary `D`. -/
theorem exists_eq_diagonal_mul_mul_star_add_of_normSq_eq {H H' V V' : Matrix n n ℂ}
    {l l' : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hV' : V' ∈ unitaryGroup n ℂ) (hH' : H' = V' * diagonal (fun a => (l' a : ℂ)) * star V')
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (hsupp : ∀ i a, V i a ≠ 0) {a₀ b₀ c₀ : n} (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hbc : b₀ ≠ c₀) {c : ℝ} {s : n ≃ n} (hs : ∀ a, l' (s a) = l a + c)
    (hΓ : ∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧
      H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1 := by
  set W : Matrix n n ℂ := Matrix.of fun i a => V' i (s a) with hWdef
  have hdiff : ∀ i j t, ∑ p : n × n,
      (V i p.1 * star (V j p.1) * V j p.2 * star (V i p.2) -
        W i p.1 * star (W j p.1) * W j p.2 * star (W i p.2)) *
        bohrChar (l p.1 - l p.2) (Multiplicative.ofAdd t) = 0 := by
    intro i j t
    have e1 := normSq_hamiltonianEvolution_apply hV hH t i j
    have e2 := normSq_hamiltonianEvolution_apply hV' hH' t i j
    have r : ∑ a, ∑ b, V' i a * star (V' j a) * V' j b * star (V' i b) *
          bohrChar (l' a - l' b) (Multiplicative.ofAdd t) =
        ∑ a, ∑ b, W i a * star (W j a) * W j b * star (W i b) *
          bohrChar (l a - l b) (Multiplicative.ofAdd t) := by
      rw [← Equiv.sum_comp s]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp s]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : l' (s a) - l' (s b) = l a - l b := by rw [hs, hs]; ring
      rw [this]
      rfl
    rw [hΓ t i j, e2, r] at e1
    simp only [sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
    rw [← e1, sub_self]
  have hK : ∀ a b, a ≠ b → ∀ i j, W i a * star (W j a) * W j b * star (W i b) =
      V i a * star (V j a) * V j b * star (V i b) := by
    intro a b hne i j
    have h0 := sum_ite_eq_zero_of_forall_sum_bohrChar (fun p : n × n => l p.1 - l p.2) _
      (hdiff i j) (l a - l b)
    rw [Finset.sum_eq_single (a, b)] at h0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h0
      exact (sub_eq_zero.1 h0).symm
    · intro p _ hp
      refine ite_eq_right_iff.mpr fun hg => ?_
      obtain ⟨h1, h2⟩ := hgap a b p.1 p.2 hne hg.symm
      exact absurd (Prod.ext h1.symm h2.symm) hp
    · simp
  obtain ⟨d, e, hd, he, hWe⟩ := exists_eq_mul_mul_of_forall_ne hsupp hab hac hbc hK
  refine ⟨d, fun i => ?_, ?_⟩
  · have h := hd i
    rw [Complex.star_def, mul_comm, Complex.mul_conj] at h
    have h' : Complex.normSq (d i) = 1 := by exact_mod_cast h
    rw [← Complex.sq_norm] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  · have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem hV
    ext i j
    rw [hH', mul_diagonal_mul_star_apply, ← Equiv.sum_comp s]
    have hW : ∀ a, V' i (s a) = d i * V i a * e a := fun a => hWe i a
    have hW' : ∀ a, V' j (s a) = d j * V j a * e a := fun a => hWe j a
    simp only [hW, hW', hs]
    have hHij : H i j = ∑ a, V i a * (l a : ℂ) * star (V j a) := by
      rw [hH, mul_diagonal_mul_star_apply]
    have hDij : (diagonal d * H * star (diagonal d)) i j = d i * H i j * star (d j) := by
      simp [star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    have hVV : ∑ a, V i a * star (V j a) = (1 : Matrix n n ℂ) i j := by
      rw [← h1, Matrix.mul_apply]
      simp [star_apply]
    have hone : (1 : Matrix n n ℂ) i j = d i * (∑ a, V i a * star (V j a)) * star (d j) := by
      rw [hVV]
      by_cases hij : i = j
      · subst hij
        rw [one_apply_eq, mul_one, mul_comm]
        exact (hd i).symm
      · simp [one_apply_ne hij]
    rw [Matrix.add_apply, Matrix.smul_apply, hDij, hHij, hone, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [star_mul']
    push_cast
    linear_combination (d i * V i a * ((l a : ℂ) + c) * star (d j) * star (V j a)) * he a

/-- The entries of `D M D†` for diagonal `D`. -/
theorem diagonal_mul_mul_star_diagonal_apply (d : n → ℂ) (M : Matrix n n ℂ) (i j : n) :
    (diagonal d * M * star (diagonal d)) i j = d i * M i j * star (d j) := by
  simp [star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]

/-- A diagonal matrix of phases is unitary. -/
theorem diagonal_mem_unitaryGroup {d : n → ℂ} (hd : ∀ i, star (d i) * d i = 1) :
    diagonal d ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  exact hd i

/-- The entrywise conjugate of a unitary matrix is unitary. -/
theorem map_conj_mem_unitaryGroup {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
    V.map (starRingEnd ℂ) ∈ unitaryGroup n ℂ := by
  have h := mem_unitaryGroup_iff'.1 hV
  rw [mem_unitaryGroup_iff']
  ext i j
  have := congrArg (fun M : Matrix n n ℂ => starRingEnd ℂ (M i j)) h
  simp only [Matrix.mul_apply, star_apply, map_sum, map_mul] at this
  simp only [Matrix.mul_apply, star_apply, map_apply]
  simp only [Complex.star_def] at this ⊢
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_apply_ne hij]

/-- `D H D† + c = (D V) diag(λ + c) (D V)†`. -/
theorem diagonal_conj_add_eq_of_spectral {H V : Matrix n n ℂ} {l : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    {d : n → ℂ} (hd : ∀ i, star (d i) * d i = 1) (c : ℝ) :
    diagonal d * H * star (diagonal d) + (c : ℂ) • 1 =
      (diagonal d * V) * diagonal (fun a => ((l a + c : ℝ) : ℂ)) * star (diagonal d * V) := by
  have hD : diagonal d * star (diagonal d) = 1 :=
    Unitary.mul_star_self_of_mem (diagonal_mem_unitaryGroup hd)
  have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem hV
  have : diagonal (fun a => ((l a + c : ℝ) : ℂ)) =
      diagonal (fun a => (l a : ℂ)) + (c : ℂ) • 1 := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 1
    funext a
    simp
  rw [this, star_mul, hH]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V (star V), h1, Matrix.one_mul, hD]

/-- **The symmetries of the transition probabilities.** Conjugating by a diagonal matrix of
phases and shifting the energy do not change `|U(t)ᵢⱼ|²`. -/
theorem normSq_hamiltonianEvolution_diagonal_conj_add {H V : Matrix n n ℂ} {l : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    {d : n → ℂ} (hd : ∀ i, star (d i) * d i = 1) (c : ℝ) (t : ℝ) (i j : n) :
    ‖hamiltonianEvolution (diagonal d * H * star (diagonal d) + (c : ℂ) • 1) t i j‖ ^ 2 =
      ‖hamiltonianEvolution H t i j‖ ^ 2 := by
  have hDV : diagonal d * V ∈ unitaryGroup n ℂ := mul_mem (diagonal_mem_unitaryGroup hd) hV
  have hH' := diagonal_conj_add_eq_of_spectral hV hH hd c
  apply Complex.ofReal_injective
  rw [normSq_hamiltonianEvolution_apply hDV hH' t i j,
    normSq_hamiltonianEvolution_apply hV hH t i j]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : l a + c - (l b + c) = l a - l b := by ring
  rw [this]
  simp only [diagonal_mul, star_mul']
  linear_combination (V i a * star (V j a) * V j b * star (V i b) *
    bohrChar (l a - l b) (Multiplicative.ofAdd t)) *
      (star (d j) * d j * hd i + hd j)

/-- Conjugating a Bohr character reverses its frequency. -/
theorem star_bohrChar (ω : ℝ) (x : Multiplicative ℝ) :
    star (bohrChar ω x) = bohrChar (-ω) x := by
  simp only [bohrChar, MonoidHom.coe_mk, OneHom.coe_mk, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- A complex number of norm one satisfies `z̄ z = 1`. -/
theorem star_mul_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  simp

/-- `-H̄ = V̄ diag(-λ) V̄†`. -/
theorem neg_map_conj_eq_of_spectral {H V : Matrix n n ℂ} {l : n → ℝ}
    (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V) :
    -H.map (starRingEnd ℂ) = V.map (starRingEnd ℂ) * diagonal (fun a => ((-l a : ℝ) : ℂ)) *
      star (V.map (starRingEnd ℂ)) := by
  ext i j
  rw [Matrix.neg_apply, map_apply, mul_diagonal_mul_star_apply, hH, mul_diagonal_mul_star_apply,
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_apply, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.ofReal_neg]
  ring

/-- **Reversing time and energy.** `-H̄` has the same transition probabilities as `H`:
`e^{it H̄} = conj(e^{-itH})`. -/
theorem normSq_hamiltonianEvolution_neg_map_conj {H V : Matrix n n ℂ} {l : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (t : ℝ) (i j : n) :
    ‖hamiltonianEvolution (-H.map (starRingEnd ℂ)) t i j‖ ^ 2 =
      ‖hamiltonianEvolution H t i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have e := normSq_hamiltonianEvolution_apply hV hH t i j
  have hc : ((‖hamiltonianEvolution H t i j‖ ^ 2 : ℝ) : ℂ) =
      star ((‖hamiltonianEvolution H t i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [normSq_hamiltonianEvolution_apply (map_conj_mem_unitaryGroup hV)
    (neg_map_conj_eq_of_spectral hH) t i j, hc, e, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_bohrChar]
  have : -l a - -l b = -(l a - l b) := by ring
  rw [this]
  simp only [map_apply, star_mul', Complex.star_def]

/-- **The transition probabilities of a generic Hamiltonian, given its levels up to a shift.**
Under the hypotheses of `exists_eq_diagonal_mul_mul_star_add_of_normSq_eq`, `H'` has the same
transition probabilities as `H` at every time if and only if `H' = D H D† + c`. -/
theorem forall_normSq_hamiltonianEvolution_eq_iff {H H' V V' : Matrix n n ℂ} {l l' : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hV' : V' ∈ unitaryGroup n ℂ) (hH' : H' = V' * diagonal (fun a => (l' a : ℂ)) * star V')
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (hsupp : ∀ i a, V i a ≠ 0) {a₀ b₀ c₀ : n} (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hbc : b₀ ≠ c₀) {c : ℝ} {s : n ≃ n} (hs : ∀ a, l' (s a) = l a + c) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1 := by
  refine ⟨exists_eq_diagonal_mul_mul_star_add_of_normSq_eq hV hH hV' hH' hgap hsupp hab hac
    hbc hs, ?_⟩
  rintro ⟨d, hd, rfl⟩ t i j
  exact (normSq_hamiltonianEvolution_diagonal_conj_add hV hH
    (fun i => star_mul_self_of_norm_eq_one (hd i)) c t i j).symm

/-- **The mirrored case.** If the levels of `H'` are those of `H` reflected (`λ'(s a) = c - λ a`),
then `H'` has the same transition probabilities as `H` at every time if and only if
`H' = c - D H̄ D†`. -/
theorem forall_normSq_hamiltonianEvolution_eq_iff_of_reflect {H H' V V' : Matrix n n ℂ}
    {l l' : n → ℝ}
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hV' : V' ∈ unitaryGroup n ℂ) (hH' : H' = V' * diagonal (fun a => (l' a : ℂ)) * star V')
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (hsupp : ∀ i a, V i a ≠ 0) {a₀ b₀ c₀ : n} (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀)
    (hbc : b₀ ≠ c₀) {c : ℝ} {s : n ≃ n} (hs : ∀ a, l' (s a) = c - l a) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧
        H' = (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d) := by
  set H'' := -H'.map (starRingEnd ℂ) with hH''def
  have hH'' := neg_map_conj_eq_of_spectral hH'
  have hs'' : ∀ a, -l' (s a) = l a + -c := fun a => by rw [hs]; ring
  have hΓ'' : ∀ t i j, ‖hamiltonianEvolution H'' t i j‖ ^ 2 =
      ‖hamiltonianEvolution H' t i j‖ ^ 2 := normSq_hamiltonianEvolution_neg_map_conj hV' hH'
  have hback : H' = -H''.map (starRingEnd ℂ) := by
    ext i j; simp [hH''def]
  have hmapD : ∀ d : n → ℂ, (diagonal d * H * star (diagonal d)).map (starRingEnd ℂ) =
      diagonal (fun i => starRingEnd ℂ (d i)) * H.map (starRingEnd ℂ) *
        star (diagonal (fun i => starRingEnd ℂ (d i))) := by
    intro d
    ext i j
    rw [map_apply, diagonal_mul_mul_star_diagonal_apply, diagonal_mul_mul_star_diagonal_apply]
    simp
  constructor
  · intro hΓ
    obtain ⟨d, hd, hd'⟩ := exists_eq_diagonal_mul_mul_star_add_of_normSq_eq hV hH
      (map_conj_mem_unitaryGroup hV') hH'' hgap hsupp hab hac hbc hs''
      (fun t i j => (hΓ t i j).trans (hΓ'' t i j).symm)
    refine ⟨fun i => starRingEnd ℂ (d i), fun i => by simpa using hd i, ?_⟩
    rw [hback, hH''def, hd', Matrix.map_add (starRingEnd ℂ) (map_add _), hmapD]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sub_eq_add_neg, add_comm]
    · simp [one_apply_ne hij]
  · rintro ⟨d, hd, rfl⟩ t i j
    set d' : n → ℂ := fun i => starRingEnd ℂ (d i)
    have hd' : ∀ i, star (d' i) * d' i = 1 := fun i =>
      star_mul_self_of_norm_eq_one (by simpa [d'] using hd i)
    have e : (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d) =
        -(diagonal d' * H * star (diagonal d') + ((-c : ℝ) : ℂ) • 1).map (starRingEnd ℂ) := by
      rw [Matrix.map_add (starRingEnd ℂ) (map_add _), hmapD]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [d', sub_eq_add_neg, add_comm]
      · simp [d', one_apply_ne hij]
    rw [e]
    have hX : diagonal d' * H * star (diagonal d') + ((-c : ℝ) : ℂ) • 1 =
        (diagonal d' * V) * diagonal (fun a => ((l a + -c : ℝ) : ℂ)) *
          star (diagonal d' * V) := diagonal_conj_add_eq_of_spectral hV hH hd' (-c)
    rw [normSq_hamiltonianEvolution_neg_map_conj (mul_mem (diagonal_mem_unitaryGroup hd') hV)
      hX, normSq_hamiltonianEvolution_diagonal_conj_add hV hH hd']

end ISM
