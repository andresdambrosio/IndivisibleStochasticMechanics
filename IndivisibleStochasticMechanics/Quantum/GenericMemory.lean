/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.BohrMemory

/-!
# A generic Hamiltonian future needs the full memory

`Quantum/Memory` shows that for an *arbitrary* future a process must remember the states `ρⱼ`
conditioned on each initial configuration (`n - 1` relative phases per configuration), and that a
*fixed* future can need less: what it never sees is the set of observables orthogonal to the
Heisenberg-evolved configuration projectors. `Quantum/BohrMemory` characterizes that invisible part
for a Hamiltonian through its Bohr components. For the qubit with field `σₓ` the invisible part is
`σₓ`; for the triangle it is the energy and the circulation; for a diagonal `H` it is every
coherence.

Here we show that these are exceptions: for a **generic** Hamiltonian nothing is invisible, so a
fixed future already needs the full memory. The conditions are explicit
(`eq_zero_of_forall_trace_mul_eq_zero_of_generic`): nondegenerate Bohr frequencies, eigenvectors
that overlap pairwise on some configuration, and an invertible matrix `|V|²` of squared moduli of
the eigenvectors. The proof reads them off the Bohr decomposition: each frequency `λₐ - λ_b`
with `a ≠ b` isolates one matrix element `(V† X V)ₐ_b`, which the overlap kills, and the zero
frequency gives `|V|² diag(V† X V) = 0`, which invertibility kills.

Whether the time series of a fixed set of observables under a fixed dynamics determines the state
is the classic question of observability, or stroboscopic tomography (Jamiołkowski, Int. J.
Theor. Phys. 22, 369 (1983)); for a single binary measurement, Rall and Wolf
(arXiv:2501.10118) show that unitary evolution is not enough beyond the qubit. Here the measured
observables are all the configuration projectors. The explicit conditions, the proof via Bohr
components and the reading as the memory of an indivisible process are ours.

## Main results

* `ISM.forall_trace_mul_eq_zero_iff_commute_of_generic`: with nondegenerate Bohr frequencies and
  overlapping eigenvectors, invisible iff conserved with zero diagonal.
* `ISM.eq_zero_of_forall_trace_mul_eq_zero_of_generic`: if moreover `|V|²` is invertible, only
  `0` is invisible.
* `ISM.forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic`: for a generic `H`, the same
  future under `H` is the same future under every unitary.
* `ISM.sum_mul_eigenvectorUnitary`: the eigenvector equation, entry by entry.
-/

@[expose] public section

open Matrix Complex

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]


/-- A real matrix with nonzero determinant stays invertible as a complex matrix. -/
theorem det_map_ofReal_ne_zero {m : Matrix n n ℝ} (h : m.det ≠ 0) :
    (m.map fun x => (x : ℂ)).det ≠ 0 := by
  have e := RingHom.map_det (algebraMap ℝ ℂ) m
  rw [RingHom.mapMatrix_apply] at e
  have : (m.map fun x => (x : ℂ)) = m.map (algebraMap ℝ ℂ) := rfl
  rw [this, ← e]
  exact (map_ne_zero _).2 h

/-- If no two pairs of distinct eigenvalues have the same difference, `λₐ - λ_b = 0` only for
`a = b`. -/
theorem eq_of_eigenvalues_sub_eq_zero {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    {c d : n} (h : hH.eigenvalues c - hH.eigenvalues d = 0) : c = d := by
  by_contra hcd
  exact hcd (hgap c d c c hcd (by simp [h])).2.symm

/-- **Each nonzero Bohr frequency isolates one matrix element.** If the Bohr frequencies are
nondegenerate and every two eigenvectors overlap on some configuration, an `X` whose Bohr
components all have zero diagonal is diagonal in the energy basis: `(V† X V)ₐ_b = 0` for
`a ≠ b`. -/
theorem conj_apply_eq_zero_of_bohrComponent {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    (hover : ∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix n n ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix n n ℂ) i b ≠ 0)
    {X : Matrix n n ℂ} (hX : ∀ ω i, bohrComponent hH ω X i i = 0) {a b : n} (hab : a ≠ b) :
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) * X *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) a b = 0 := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  set M : Matrix n n ℂ := star V * X * V with hMdef
  set e := hH.eigenvalues
  have hterm : ∀ i, V i a * M a b * star (V i b) = 0 := by
    intro i
    have h := hX (e a - e b) i
    rw [bohrComponent_apply_self, ← hVdef, ← hMdef] at h
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at h
    · rwa [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    · intro d _ hd
      split_ifs with hc
      · exact absurd (hgap a b a d hab hc.symm).2.symm hd
      · rfl
    · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      split_ifs with hcd
      · exact absurd (hgap a b c d hab hcd.symm).1.symm hc
      · rfl
    · simp
  obtain ⟨i, hia, hib⟩ := hover a b hab
  rcases mul_eq_zero.1 (hterm i) with h | h
  · exact (mul_eq_zero.1 h).resolve_left hia
  · exact absurd (star_eq_zero.1 h) hib

/-- **When invisible means conserved.** If the Bohr frequencies of `H` are nondegenerate and
every two eigenvectors overlap on some configuration, then `X` is invisible to the whole future of
`H` if and only if it is conserved (`Commute H X`) and has zero diagonal. This answers, for these
Hamiltonians, when the criterion of `ISM.trace_mul_eq_zero_of_commute` is also necessary. -/
theorem forall_trace_mul_eq_zero_iff_commute_of_generic {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    (hover : ∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix n n ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix n n ℂ) i b ≠ 0)
    (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      Commute H X ∧ ∀ i, X i i = 0 := by
  constructor
  · intro hX
    rw [forall_trace_mul_eq_zero_iff_bohrComponent hH] at hX
    have hoff := fun a b (hab : a ≠ b) => conj_apply_eq_zero_of_bohrComponent hH hgap hover hX hab
    set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hVdef
    set M : Matrix n n ℂ := star V * X * V with hMdef
    have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    have h2 : star V * V = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    have hXM : X = V * M * star V := by
      simp only [hMdef, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    have hMd : M = diagonal fun a => M a a := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · rw [diagonal_apply_ne _ hab, hoff a b hab]
    have hHd : H = V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star V := by
      conv_lhs => rw [hH.spectral_theorem]
      simp [Unitary.conjStarAlgAut_apply, V]
    have key : ∀ P Q : Matrix n n ℂ,
        (V * P * star V) * (V * Q * star V) = V * (P * Q) * star V := by
      intro P Q
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, h2, Matrix.one_mul]
    refine ⟨?_, fun i => ?_⟩
    · rw [Commute, SemiconjBy, hXM, hHd, key, key, hMd, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
      simp_rw [mul_comm]
    · have h := hX 0 i
      rw [bohrComponent_apply_self, ← hVdef, ← hMdef] at h
      rw [hXM, mul_mul_star_apply_self, ← h]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · rw [hoff a b hab]; simp
  · rintro ⟨hc, hd⟩
    refine trace_mul_eq_zero_of_commute ?_ ?_ hd
    · rintro _ ⟨t, rfl⟩; exact hamiltonianEvolution_mem_unitaryGroup hH t
    · rintro _ ⟨t, rfl⟩
      exact (hc.smul_left _).exp_left

/-- **The future of a generic Hamiltonian sees everything.** Suppose that

* distinct pairs of eigenvalues have distinct differences (`hgap`: nondegenerate Bohr
  frequencies, which includes a nondegenerate spectrum),
* every two eigenvectors are both nonzero on some configuration (`hover`), and
* the matrix `|V|²` of squared moduli of the eigenvectors is invertible (`hdet`).

Then the only observable invisible to the whole future of `H` is `0`. -/
theorem eq_zero_of_forall_trace_mul_eq_zero_of_generic {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    (hover : ∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix n n ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix n n ℂ) i b ≠ 0)
    (hdet : (Matrix.of fun i a => ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i a‖ ^ 2 :
      Matrix n n ℝ).det ≠ 0)
    {X : Matrix n n ℂ}
    (hX : ∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) :
    X = 0 := by
  rw [forall_trace_mul_eq_zero_iff_bohrComponent hH] at hX
  have hoff := fun a b (hab : a ≠ b) => conj_apply_eq_zero_of_bohrComponent hH hgap hover hX hab
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  set M : Matrix n n ℂ := star V * X * V with hMdef
  -- Diagonal entries of `M` vanish: the zero frequency gives `|V|² diag M = 0`.
  have hdiag : ∀ a, M a a = 0 := by
    let B : Matrix n n ℂ :=
      (Matrix.of fun i a => ‖V i a‖ ^ 2 : Matrix n n ℝ).map fun x => (x : ℂ)
    have hBdet : B.det ≠ 0 := det_map_ofReal_ne_zero hdet
    have hv : B *ᵥ (fun a => M a a) = 0 := by
      funext i
      have h := hX 0 i
      rw [bohrComponent_apply_self, ← hVdef, ← hMdef] at h
      simp only [mulVec, dotProduct, Pi.zero_apply, B, map_apply, of_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (sub_self _)), Complex.star_def]
        have hc := Complex.mul_conj' (V i a)
        push_cast
        linear_combination (-M a a) * hc
      · intro d _ hd
        split_ifs with h0
        · exact absurd (eq_of_eigenvalues_sub_eq_zero hH hgap h0).symm hd
        · rfl
      · simp
    intro a
    exact congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hBdet hv) a
  have hM : M = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · exact hoff a b hab
  have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  calc X = V * M * star V := by
        simp only [hMdef, ← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = 0 := by simp [hM]

/-- **A generic Hamiltonian future needs the full memory.** Under the conditions of
`eq_zero_of_forall_trace_mul_eq_zero_of_generic`, two Born representations have the same future
under `H` iff they have the same future under every unitary: by `forall_normSq_mul_eq_iff`, iff
they differ by column phases. So the memory beyond `Γ` is the full `n - 1` relative phases per
initial configuration, as for an arbitrary future. -/
theorem forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic {H : Matrix n n ℂ}
    (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    (hover : ∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix n n ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix n n ℂ) i b ≠ 0)
    (hdet : (Matrix.of fun i a => ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i a‖ ^ 2 :
      Matrix n n ℝ).det ≠ 0)
    {A A' : Matrix n n ℂ} (hA : A ∈ unitaryGroup n ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2 := by
  constructor
  · intro h
    rw [forall_normSq_mul_eq_iff_bornDensity hA]
    have h' := (forall_normSq_mul_eq_iff_futureObservables
      (Set.range (hamiltonianEvolution H)) A A').1 (by rintro _ ⟨t, rfl⟩; exact h t)
    intro j
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_trace_mul_eq_zero_of_generic hH hgap hover hdet fun Y hY => ?_
    rw [Matrix.mul_sub, trace_sub, h' j Y hY, sub_self]
  · intro h t i j
    exact h _ (hamiltonianEvolution_mem_unitaryGroup hH t) i j

/-- The eigenvector equation, entry by entry. -/
theorem sum_mul_eigenvectorUnitary {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (i j : n) :
    ∑ k, H i k * (hH.eigenvectorUnitary : Matrix n n ℂ) k j =
      (hH.eigenvalues j : ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) i j := by
  have h := congrFun (hH.mulVec_eigenvectorBasis j) i
  simp only [mulVec, dotProduct, Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at h
  simpa [Matrix.IsHermitian.eigenvectorUnitary_apply] using h

end ISM
