/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Memory
public import IndivisibleStochasticMechanics.Quantum.Hamiltonian

/-!
# What the future of a Hamiltonian can see: Bohr frequencies

`Quantum/Memory` reduces the memory of an indivisible process beyond `Γ`, for a fixed future,
to the observables that future can see (`ISM.futureObservables`), and shows that conserved
observables with zero diagonal are invisible (`ISM.trace_mul_eq_zero_of_commute`). Here we
find exactly which observables are invisible to the whole future of a Hamiltonian `H`.

Diagonalize `H = V Λ V†`. Then `U(t) X U(t)† = Σ_ω e^{-iωt} X_ω`, where the **Bohr component**
`X_ω` (`ISM.bohrComponent`) keeps the matrix elements of `X` between eigenvectors whose
energies differ by `ω`. Since the functions `e^{-iωt}` are linearly independent (Dedekind's
lemma on characters, `linearIndependent_monoidHom`), `X` is invisible if and only if every
`X_ω` has zero diagonal (`ISM.forall_trace_mul_eq_zero_iff_bohrComponent`).

The `ω = 0` component is the conserved part of `X`, which recovers the conserved,
zero-diagonal observables. But the other frequencies can contribute too: if `H` is diagonal
in the configurations, `Γ(t) = 1` and every coherence is invisible, conserved or not
(`ISM.trace_mul_eq_zero_of_diagonal`, `ISM.exists_invisible_not_commute`). So "invisible" and
"conserved with zero diagonal" differ in general; in the triangle
(`Examples/TriangleMemory`) they coincide.

The decomposition into Bohr frequencies is standard (it is how the Heisenberg picture is
computed in the energy basis); its use to characterize the memory of an indivisible process
is ours.

## Main results

* `ISM.forall_trace_mul_eq_zero_iff_bohrComponent`: invisible iff every Bohr component has
  zero diagonal.
* `ISM.trace_mul_eq_zero_of_diagonal`, `ISM.exists_invisible_not_commute`: invisible does not
  imply conserved.
-/

@[expose] public section

open Matrix Complex

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `U(t) = V e^{-itΛ} V†` in the eigenbasis `V` of `H`. -/
theorem hamiltonianEvolution_eq_eigen {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    hamiltonianEvolution H t =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun a => cexp (-(t : ℂ) * I * (hH.eigenvalues a : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have h1 : V * star V = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have h2 : star V * V = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  let u : (Matrix n n ℂ)ˣ := ⟨V, star V, h1, h2⟩
  have hH' : (-(t : ℂ) * I) • H = (u : Matrix n n ℂ) *
      diagonal (fun a => -(t : ℂ) * I * (hH.eigenvalues a : ℂ)) * (↑u⁻¹ : Matrix n n ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, u, Units.inv_mk]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    simp [diagonal_apply]
  rw [hamiltonianEvolution, hH', Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
  simp [u, ← Complex.exp_eq_exp_ℂ]


omit [DecidableEq n] in
/-- The diagonal of `V M V†`. -/
theorem mul_mul_star_apply_self (V M : Matrix n n ℂ) (i : n) :
    (V * M * star V) i i = ∑ a, ∑ b, V i a * M a b * star (V i b) := by
  simp only [Matrix.mul_apply, star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The Bohr component of `X` at frequency `ω`.** In the eigenbasis `V` of `H` (eigenvalues
`λ`), keep the entries `(V† X V)ₐ_b` with `λₐ - λ_b = ω` and set the others to zero. Under the
evolution, this part of `X` oscillates as `e^{-iωt}`; for `ω = 0` it is the part of `X` that
commutes with `H`. -/
noncomputable def bohrComponent {H : Matrix n n ℂ} (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.of (fun a b => if hH.eigenvalues a - hH.eigenvalues b = ω then
      (star (hH.eigenvectorUnitary : Matrix n n ℂ) * X *
        (hH.eigenvectorUnitary : Matrix n n ℂ)) a b else 0) *
    star (hH.eigenvectorUnitary : Matrix n n ℂ)

/-- The character `t ↦ e^{-iωt}`. -/
noncomputable def bohrChar (ω : ℝ) : Multiplicative ℝ →* ℂ where
  toFun t := cexp (-((Multiplicative.toAdd t : ℝ) : ℂ) * I * ω)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Complex.ofReal_add, ← Complex.exp_add]
    ring_nf

/-- Distinct frequencies give distinct characters. -/
theorem bohrChar_injective : Function.Injective bohrChar := by
  intro ω ω' h
  by_contra hne
  have hd : ω' - ω ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set t : ℝ := Real.pi / (ω' - ω)
  have ht := DFunLike.congr_fun h (Multiplicative.ofAdd t)
  simp only [bohrChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at ht
  have e : -(t : ℂ) * I * ω = -(t : ℂ) * I * ω' + Real.pi * I := by
    have : t * (ω' - ω) = Real.pi := div_mul_cancel₀ _ hd
    have : (t : ℂ) * (ω' - ω) = Real.pi := by exact_mod_cast this
    linear_combination I * this
  rw [e, Complex.exp_add, exp_pi_mul_I] at ht
  have h0 := Complex.exp_ne_zero (-(t : ℂ) * I * ω')
  apply h0
  linear_combination -ht / 2

/-- The functions `t ↦ e^{-iωt}` are linearly independent (Dedekind's lemma). -/
theorem bohrChar_linearIndependent :
    LinearIndependent ℂ (fun ω => (bohrChar ω : Multiplicative ℝ → ℂ)) :=
  (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp _ bohrChar_injective

/-- `(U(t) X U(t)†)ᵢᵢ` as a sum over pairs of eigenvectors, each oscillating at its Bohr
frequency `λₐ - λ_b`. -/
theorem hamiltonianEvolution_mul_mul_apply_self {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ)
    (X : Matrix n n ℂ) (i : n) :
    (hamiltonianEvolution H t * X * (hamiltonianEvolution H t)ᴴ) i i =
      ∑ a, ∑ b, (hH.eigenvectorUnitary : Matrix n n ℂ) i a *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * X *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) a b *
        star ((hH.eigenvectorUnitary : Matrix n n ℂ) i b) *
        bohrChar (hH.eigenvalues a - hH.eigenvalues b) (Multiplicative.ofAdd t) := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hV : star V * V = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  set D := diagonal (fun a => cexp (-(t : ℂ) * I * (hH.eigenvalues a : ℂ)))
  have e : hamiltonianEvolution H t * X * (hamiltonianEvolution H t)ᴴ =
      V * (D * (star V * X * V) * star D) * star V := by
    rw [hamiltonianEvolution_eq_eigen hH, ← star_eq_conjTranspose]
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rfl
  rw [e, mul_mul_star_apply_self]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hD : (D * (star V * X * V) * star D) a b =
      cexp (-(t : ℂ) * I * (hH.eigenvalues a : ℂ)) * (star V * X * V) a b *
        star (cexp (-(t : ℂ) * I * (hH.eigenvalues b : ℂ))) := by
    simp [D, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  have hc : cexp (-(t : ℂ) * I * (hH.eigenvalues a : ℂ)) *
      star (cexp (-(t : ℂ) * I * (hH.eigenvalues b : ℂ))) =
      bohrChar (hH.eigenvalues a - hH.eigenvalues b) (Multiplicative.ofAdd t) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [bohrChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    congr 1
    simp [Complex.conj_ofReal]
    ring
  rw [hD, ← hc]
  ring

/-- The diagonal of a Bohr component. -/
theorem bohrComponent_apply_self {H : Matrix n n ℂ} (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix n n ℂ) (i : n) :
    bohrComponent hH ω X i i = ∑ a, ∑ b, if hH.eigenvalues a - hH.eigenvalues b = ω then
      (hH.eigenvectorUnitary : Matrix n n ℂ) i a *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * X *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) a b *
        star ((hH.eigenvectorUnitary : Matrix n n ℂ) i b) else 0 := by
  rw [bohrComponent, mul_mul_star_apply_self]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [of_apply]
  split_ifs <;> simp

/-- **What the future of a Hamiltonian can see.** `X` is invisible to the whole future of
`H` (orthogonal to every `U(t)† Pᵢ U(t)`) if and only if every Bohr component of `X` has zero
diagonal. -/
theorem forall_trace_mul_eq_zero_iff_bohrComponent {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∀ ω i, bohrComponent hH ω X i i = 0 := by
  rw [forall_trace_mul_eq_zero_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  set g : n × n → ℝ := fun p => hH.eigenvalues p.1 - hH.eigenvalues p.2
  set F : Finset ℝ := Finset.univ.image g
  have key : ∀ t i, (hamiltonianEvolution H t * X * (hamiltonianEvolution H t)ᴴ) i i =
      ∑ ω ∈ F, bohrComponent hH ω X i i * bohrChar ω (Multiplicative.ofAdd t) := by
    intro t i
    rw [hamiltonianEvolution_mul_mul_apply_self hH, ← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to (g := g) (t := F)
        (fun p _ => Finset.mem_image_of_mem g (Finset.mem_univ p))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [bohrComponent_apply_self]
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [g]
    split_ifs with h
    · rw [h]
    · simp
  constructor
  · intro h ω i
    by_cases hω : ω ∈ F
    · refine linearIndependent_iff'.1 bohrChar_linearIndependent F
        (fun ω => bohrComponent hH ω X i i) ?_ ω hω
      funext t
      rw [Finset.sum_apply, Pi.zero_apply, ← ofAdd_toAdd t, ← h (Multiplicative.toAdd t) i,
        key]
      simp
    · rw [bohrComponent_apply_self]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · exact absurd (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, hab⟩) hω
      · rfl
  · intro h t i
    rw [key]
    simp [h]

/-- The evolution of a diagonal Hamiltonian is diagonal. -/
theorem hamiltonianEvolution_diagonal (d : n → ℝ) (t : ℝ) :
    hamiltonianEvolution (diagonal fun a => (d a : ℂ)) t =
      diagonal fun a => cexp (-(t : ℂ) * I * d a) := by
  rw [hamiltonianEvolution, ← diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  simp [← Complex.exp_eq_exp_ℂ]

/-- If `H` is diagonal in the configurations, every `X` with zero diagonal is invisible:
the future of `H` never sees any coherence. -/
theorem trace_mul_eq_zero_of_diagonal (d : n → ℝ) {X : Matrix n n ℂ} (hX : ∀ i, X i i = 0) :
    ∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution (diagonal fun a => (d a : ℂ)))),
      (Y * X).trace = 0 := by
  rw [forall_trace_mul_eq_zero_iff]
  rintro _ ⟨t, rfl⟩ i
  rw [hamiltonianEvolution_diagonal]
  simp [diagonal_conjTranspose, mul_diagonal, diagonal_mul, hX]

/-- **Invisible is not the same as conserved.** For `H = diag(0, 1)`, the coherence `σₓ` is
invisible to the whole future, yet it does not commute with `H`. -/
theorem exists_invisible_not_commute :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ Y ∈ futureObservables
          (Set.range (hamiltonianEvolution (diagonal fun a => ((![0, 1] a : ℝ) : ℂ)))),
        (Y * X).trace = 0) ∧
      ¬ Commute (diagonal fun a => ((![0, 1] a : ℝ) : ℂ)) X := by
  refine ⟨!![0, 1; 1, 0], trace_mul_eq_zero_of_diagonal _ ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro h
    have := congr_fun (congr_fun h.eq 0) 1
    simp [diagonal_mul, mul_diagonal] at this

end ISM
