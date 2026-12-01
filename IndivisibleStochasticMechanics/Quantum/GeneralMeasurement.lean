/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Collapse
public import IndivisibleStochasticMechanics.Quantum.Channel
public import IndivisibleStochasticMechanics.ForMathlib.Matrix.PosSemidef

/-!
# General measurements: degenerate observables, POVMs, repeated measurements

Chapter 9 modelled an *ideal* measurement of a *non-degenerate* observable. Here the
apparatus is any unitary interaction `M` between the system and a pointer with
configurations `κ`, the pointer starting in `e₀`. Its **Kraus operators** are
`K b i j = M (i, b) (j, e₀)`, and everything follows from them:

* the pointer reads `b` with probability `⟨ψ, E_b ψ⟩`, `E_b = K_bᴴ K_b` (`pointer_prob_eq`),
  and the `E_b` form a POVM (`IsKrausFamily.isPOVM`);
* conversely, **every POVM is realized** by the configurations of some pointer
  (`exists_measurement_of_isPOVM`; Naimark's dilation theorem in Stinespring's form);
* **degenerate observables**: the spectral projectors `P_b` form a Kraus family
  (`projector_isKrausFamily`), with Born rule `‖P_b ψ‖² = ∑_{a : f a = b} |⟨v_a, ψ⟩|²`
  (`sum_norm_sq_projector_mulVec`); measuring with them is the Lüders measurement;
* **repeated measurements**: two apparatuses in sequence give the amplitude
  `(K₂_c W K₁_b U)ᵢⱼ` (`twoMeasurements_apply`, Wigner's formula); a Lüders measurement
  repeated at once gives the same outcome (`twoMeasurements_projector_eq_zero`);
* **division events from measurements in any basis**: if the Kraus operators have rank one,
  as for an ideal measurement of any non-degenerate observable, the measurement time
  divides the transitions of system ⊗ pointer (`isDivisionTime_of_rankOne`,
  `IsIdealMeasurement.isDivisionTime`). For degenerate observables this can fail: a Lüders
  measurement keeps coherence within each eigenspace.

## References

* J. von Neumann, *Mathematische Grundlagen der Quantenmechanik* (Springer, 1932).
* G. Lüders, Ann. Phys. (Leipzig) 8, 322 (1951).
* M. A. Naimark, Izv. Akad. Nauk SSSR Ser. Mat. 4, 277 (1940).
* E. P. Wigner, Am. J. Phys. 31, 6 (1963).
* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
-/

@[expose] public section

open Matrix Kronecker
open scoped ComplexOrder

namespace ISM

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- A measurement interaction with pointer space `κ`, pointer ready in `e₀`: its Kraus
operators `K b i j = M (i, b) (j, e₀)`. -/
def measKraus (M : Matrix (n × κ) (n × κ) ℂ) (e₀ : κ) (b : κ) : Matrix n n ℂ :=
  Matrix.of fun i j => M (i, b) (j, e₀)

theorem measKraus_isKrausFamily {M : Matrix (n × κ) (n × κ) ℂ}
    (hM : M ∈ unitaryGroup (n × κ) ℂ) (e₀ : κ) : IsKrausFamily (measKraus M e₀) := by
  have h := mem_unitaryGroup_iff'.mp hM
  rw [IsKrausFamily]
  ext j k
  have := congr_fun (congr_fun h (j, e₀)) (k, e₀)
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, and_true] at this
  rw [Finset.sum_comm] at this
  rw [Matrix.sum_apply, Matrix.one_apply, ← this]
  simp [Matrix.mul_apply, measKraus, conjTranspose_apply]

/-- A POVM: positive semidefinite effects summing to `1`. -/
def IsPOVM (E : κ → Matrix n n ℂ) : Prop := (∀ b, (E b).PosSemidef) ∧ ∑ b, E b = 1

omit [DecidableEq κ] in
theorem IsKrausFamily.isPOVM {K : κ → Matrix n n ℂ} (hK : IsKrausFamily K) :
    IsPOVM fun b => (K b)ᴴ * K b :=
  ⟨fun b => posSemidef_conjTranspose_mul_self (K b), hK⟩

/-- The composite state "system in `ψ`, pointer in `e₀`". -/
def prepState (ψ : n → ℂ) (e₀ : κ) (x : n × κ) : ℂ := if x.2 = e₀ then ψ x.1 else 0

omit [DecidableEq n] in
theorem mulVec_prepState (M : Matrix (n × κ) (n × κ) ℂ) (ψ : n → ℂ) (e₀ : κ) (i : n) (b : κ) :
    (M *ᵥ prepState ψ e₀) (i, b) = (measKraus M e₀ b *ᵥ ψ) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, prepState, measKraus]

omit [DecidableEq n] in
theorem sum_norm_sq_mulVec (K : Matrix n n ℂ) (ψ : n → ℂ) :
    ((∑ i, ‖(K *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) = star ψ ⬝ᵥ ((Kᴴ * K) *ᵥ ψ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_conjTranspose K, ← star_mulVec,
    conjTranspose_conjTranspose]
  push_cast
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul', Complex.star_def]

omit [DecidableEq n] in
/-- **Born rule for any measurement.** The pointer reads `b` with probability
`⟨ψ, E_b ψ⟩`, where `E_b = K_bᴴ K_b`. -/
theorem pointer_prob_eq (M : Matrix (n × κ) (n × κ) ℂ) (ψ : n → ℂ) (e₀ b : κ) :
    ((∑ i, ‖(M *ᵥ prepState ψ e₀) (i, b)‖ ^ 2 : ℝ) : ℂ) =
      star ψ ⬝ᵥ (((measKraus M e₀ b)ᴴ * measKraus M e₀ b) *ᵥ ψ) := by
  simp_rw [mulVec_prepState]
  exact sum_norm_sq_mulVec _ ψ

/-- The columns `∑ (i, b), K b i j |i, b⟩` of a measurement unitary with Kraus operators `K`. -/
noncomputable def krausVec (K : κ → Matrix n n ℂ) (c : n × κ) : EuclideanSpace ℂ (n × κ) :=
  WithLp.toLp 2 fun x => K x.2 x.1 c.1

theorem krausVec_orthonormal {K : κ → Matrix n n ℂ} (hK : IsKrausFamily K) (e₀ : κ) :
    Orthonormal ℂ ({c : n × κ | c.2 = e₀}.domRestrict (krausVec K)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨j, _⟩, hj⟩ ⟨⟨k, _⟩, hk⟩
  simp only [Set.mem_ofPred_eq] at hj hk
  subst hj hk
  have h := congr_fun (congr_fun hK j) k
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  simp only [Set.domRestrict_apply, PiLp.inner_apply, krausVec, Fintype.sum_prod_type,
    Subtype.mk.injEq, Prod.mk.injEq, and_true]
  rw [Finset.sum_comm, ← h]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- **Every Kraus family is realized by a measurement interaction**: a unitary on
system ⊗ pointer whose Kraus operators, pointer ready in `e₀`, are the given ones. -/
theorem exists_measKraus_eq {K : κ → Matrix n n ℂ} (hK : IsKrausFamily K) (e₀ : κ) :
    ∃ M ∈ unitaryGroup (n × κ) ℂ, measKraus M e₀ = K := by
  obtain ⟨M, hM, hMv⟩ := exists_mem_unitaryGroup_of_orthonormal (krausVec_orthonormal hK e₀)
  refine ⟨M, hM, funext fun b => ?_⟩
  ext i j
  simp [measKraus, hMv (j, e₀) rfl, krausVec]

/-- **Every POVM is realized by pointer configurations** (Naimark–Stinespring): some unitary
interaction with a pointer of `κ` configurations has `E` as its effects. -/
theorem exists_measurement_of_isPOVM {E : κ → Matrix n n ℂ} (hE : IsPOVM E) (e₀ : κ) :
    ∃ M ∈ unitaryGroup (n × κ) ℂ, ∀ b, (measKraus M e₀ b)ᴴ * measKraus M e₀ b = E b := by
  choose X hX using fun b => (hE.1 b).exists_eq_conjTranspose_mul_self
  have hK : IsKrausFamily X := by
    rw [IsKrausFamily, ← hE.2]
    exact Finset.sum_congr rfl fun b _ => (hX b).symm
  obtain ⟨M, hM, hMK⟩ := exists_measKraus_eq hK e₀
  exact ⟨M, hM, fun b => by rw [hMK, hX]⟩

/-! ### Degenerate observables -/

/-- The spectral projector onto the eigenvectors `v a` (columns of `V`) with `f a = b`. -/
noncomputable def projector (V : Matrix n n ℂ) (f : n → κ) (b : κ) : Matrix n n ℂ :=
  V * diagonal (fun a => if f a = b then 1 else 0) * Vᴴ

omit [Fintype κ] in
theorem projector_mul_projector {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (f : n → κ)
    (b c : κ) : projector V f c * projector V f b = if b = c then projector V f b else 0 := by
  have h : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  simp only [projector]
  rw [show V * diagonal (fun a => if f a = c then (1 : ℂ) else 0) * Vᴴ *
      (V * diagonal (fun a => if f a = b then 1 else 0) * Vᴴ) =
      V * (diagonal (fun a => if f a = c then (1 : ℂ) else 0) * (Vᴴ * V) *
        diagonal (fun a => if f a = b then 1 else 0)) * Vᴴ by simp only [Matrix.mul_assoc],
    h, Matrix.mul_one, diagonal_mul_diagonal]
  split_ifs with hbc
  · subst hbc; congr 2; ext x y; simp only [diagonal_apply]; split_ifs <;> simp_all
  · rw [show (fun a => (if f a = c then (1 : ℂ) else 0) * if f a = b then 1 else 0) = 0 by
      ext a; split_ifs <;> simp_all]
    simp

omit [Fintype κ] in
theorem projector_isHermitian (V : Matrix n n ℂ) (f : n → κ) (b : κ) :
    (projector V f b).IsHermitian := by
  rw [IsHermitian, projector, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  ext a; split_ifs with h <;> simp [h]

theorem sum_projector {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (f : n → κ) :
    ∑ b, projector V f b = 1 := by
  simp only [projector, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [show ∑ b, diagonal (fun a => if f a = b then (1 : ℂ) else 0) = 1 by
    ext a a'; simp [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]]
  rw [Matrix.mul_one, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hV]

/-- The spectral projectors of a (possibly degenerate) observable form a Kraus family. -/
theorem projector_isKrausFamily {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (f : n → κ) :
    IsKrausFamily (projector V f) := by
  rw [IsKrausFamily]
  simp_rw [(projector_isHermitian V f _).eq, projector_mul_projector hV, ite_true]
  exact sum_projector hV f

omit [Fintype κ] in
/-- **Born rule for degenerate observables.** `‖P_b ψ‖² = ∑_{a : f a = b} |⟨v a, ψ⟩|²`. -/
theorem sum_norm_sq_projector_mulVec {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (f : n → κ) (b : κ) (ψ : n → ℂ) :
    ∑ i, ‖(projector V f b *ᵥ ψ) i‖ ^ 2 = ∑ a with f a = b, ‖(Vᴴ *ᵥ ψ) a‖ ^ 2 := by
  have h1 : projector V f b *ᵥ ψ =
      V *ᵥ (fun a => if f a = b then (Vᴴ *ᵥ ψ) a else 0) := by
    rw [projector, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1; ext a; rw [mulVec_diagonal]; split_ifs <;> simp
  rw [h1, sum_norm_sq_mulVec_of_mem_unitaryGroup hV, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp


section Sequential

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The first apparatus acts on the system and the first pointer. -/
def liftFst (M : Matrix (n × κ₁) (n × κ₁) ℂ) : Matrix (n × κ₁ × κ₂) (n × κ₁ × κ₂) ℂ :=
  (M ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ)).submatrix (Equiv.prodAssoc n κ₁ κ₂).symm
    (Equiv.prodAssoc n κ₁ κ₂).symm

/-- Reordering `n × κ₁ × κ₂ ≃ (n × κ₂) × κ₁`. -/
def swapEquiv : n × κ₁ × κ₂ ≃ (n × κ₂) × κ₁ :=
  (Equiv.prodCongr (Equiv.refl n) (Equiv.prodComm κ₁ κ₂)).trans (Equiv.prodAssoc n κ₂ κ₁).symm

/-- The second apparatus acts on the system and the second pointer. -/
def liftSnd (M : Matrix (n × κ₂) (n × κ₂) ℂ) : Matrix (n × κ₁ × κ₂) (n × κ₁ × κ₂) ℂ :=
  (M ⊗ₖ (1 : Matrix κ₁ κ₁ ℂ)).submatrix swapEquiv swapEquiv

/-- Evolve by `U`, measure with `M₁`, evolve by `W`, measure with `M₂`. -/
def twoMeasurements (U : Matrix n n ℂ) (M₁ : Matrix (n × κ₁) (n × κ₁) ℂ) (W : Matrix n n ℂ)
    (M₂ : Matrix (n × κ₂) (n × κ₂) ℂ) : Matrix (n × κ₁ × κ₂) (n × κ₁ × κ₂) ℂ :=
  liftSnd M₂ * (W ⊗ₖ (1 : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ)) * liftFst M₁ *
    (U ⊗ₖ (1 : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ))

theorem twoMeasurements_mem_unitaryGroup {U W : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hW : W ∈ unitaryGroup n ℂ) {M₁ : Matrix (n × κ₁) (n × κ₁) ℂ}
    (hM₁ : M₁ ∈ unitaryGroup (n × κ₁) ℂ) {M₂ : Matrix (n × κ₂) (n × κ₂) ℂ}
    (hM₂ : M₂ ∈ unitaryGroup (n × κ₂) ℂ) :
    twoMeasurements U M₁ W M₂ ∈ unitaryGroup (n × κ₁ × κ₂) ℂ := by
  refine mul_mem (mul_mem (mul_mem ?_ (kronecker_mem_unitary hW (one_mem _))) ?_)
    (kronecker_mem_unitary hU (one_mem _))
  · exact Matrix.submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary hM₂ (one_mem _))
  · exact Matrix.submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary hM₁ (one_mem _))

omit [DecidableEq n] in
/-- **Sequential measurements.** With both pointers ready, the amplitude for "system in `i`,
first pointer `b`, second pointer `c`" is `(K₂ c · W · K₁ b · U)ᵢⱼ`. -/
theorem twoMeasurements_apply (U : Matrix n n ℂ) (M₁ : Matrix (n × κ₁) (n × κ₁) ℂ)
    (W : Matrix n n ℂ) (M₂ : Matrix (n × κ₂) (n × κ₂) ℂ) (e₁ : κ₁) (e₂ : κ₂) (i j : n)
    (b : κ₁) (c : κ₂) :
    twoMeasurements U M₁ W M₂ (i, b, c) (j, e₁, e₂) =
      (measKraus M₂ e₂ c * W * measKraus M₁ e₁ b * U) i j := by
  simp [twoMeasurements, liftFst, liftSnd, swapEquiv, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, measKraus, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
  simp only [ite_and]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp [Finset.sum_ite_eq', eq_comm (a := b)]


/-- **Repeatability of Lüders measurements.** Measuring the same (possibly degenerate)
observable twice in a row, the two pointers never disagree. -/
theorem twoMeasurements_projector_eq_zero {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    {f : n → κ} {M₁ : Matrix (n × κ) (n × κ) ℂ} {M₂ : Matrix (n × κ) (n × κ) ℂ} {e₁ e₂ : κ}
    (h₁ : measKraus M₁ e₁ = projector V f) (h₂ : measKraus M₂ e₂ = projector V f)
    (U : Matrix n n ℂ) {b c : κ} (hbc : b ≠ c) (i j : n) :
    twoMeasurements U M₁ 1 M₂ (i, b, c) (j, e₁, e₂) = 0 := by
  rw [twoMeasurements_apply, h₁, h₂, Matrix.mul_one, projector_mul_projector hV]
  simp [hbc]

end Sequential

/-! ### Division events from measurements -/

/-- Transition probabilities of system ⊗ pointer, pointer initially ready in `e₀`. -/
noncomputable def readyProb (Θ : Matrix (n × κ) (n × κ) ℂ) (e₀ : κ) : Matrix (n × κ) n ℝ :=
  Matrix.of fun x j => ‖Θ x (j, e₀)‖ ^ 2

omit [DecidableEq n] in
theorem evolve_measure_evolve_apply (W : Matrix n n ℂ) (M : Matrix (n × κ) (n × κ) ℂ)
    (U : Matrix n n ℂ) (e₀ : κ) (i j : n) (b : κ) :
    ((W ⊗ₖ (1 : Matrix κ κ ℂ)) * M * (U ⊗ₖ (1 : Matrix κ κ ℂ))) (i, b) (j, e₀) =
      (W * measKraus M e₀ b * U) i j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, measKraus, Finset.sum_mul,
    mul_assoc]

/-- **Measurements with rank-one Kraus operators create division events** for system ⊗
pointer. The system evolves by `U t`; at `t₁` it is measured by `M`, whose Kraus operators are
`K b = v_b w_bᴴ` with `v_b` a unit vector; afterwards it evolves by `U t U(t₁)ᴴ`. Then `t₁`
divides the transition probabilities of system and pointer, pointer initially ready. -/
theorem isDivisionTime_of_rankOne {U : ℝ → Matrix n n ℂ} (hU : ∀ t, U t ∈ unitaryGroup n ℂ)
    {M : Matrix (n × κ) (n × κ) ℂ} {e₀ : κ} {v w : κ → n → ℂ} (hv : ∀ b, ∑ i, ‖v b i‖ ^ 2 = 1)
    (hK : ∀ b i j, measKraus M e₀ b i j = v b i * star (w b j)) (t₁ : ℝ) :
    IsDivisionTime (fun t => readyProb (((U t * (U t₁)ᴴ) ⊗ₖ (1 : Matrix κ κ ℂ)) * M *
      (U t₁ ⊗ₖ (1 : Matrix κ κ ℂ))) e₀) t₁ := by
  set c : κ → n → ℂ := fun b j => ∑ k, star (w b k) * U t₁ k j
  have hamp : ∀ t i b j, (((U t * (U t₁)ᴴ) ⊗ₖ (1 : Matrix κ κ ℂ)) * M *
      (U t₁ ⊗ₖ (1 : Matrix κ κ ℂ))) (i, b) (j, e₀) = ((U t * (U t₁)ᴴ) *ᵥ v b) i * c b j := by
    intro t i b j
    rw [evolve_measure_evolve_apply]
    simp only [Matrix.mul_apply, hK, Matrix.mulVec, dotProduct, c, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hW1 : U t₁ * (U t₁)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (hU t₁)
  refine ⟨fun t => Matrix.of fun (x y : n × κ) =>
    if x.2 = y.2 then ‖((U t * (U t₁)ᴴ) *ᵥ v x.2) x.1‖ ^ 2 else 0, fun t _ => ⟨?_, ?_⟩⟩
  · refine mem_colStochastic_iff_sum.mpr ⟨fun x y => ?_, fun y => ?_⟩
    · simp only [of_apply]; split_ifs <;> positivity
    · have hWu : U t * (U t₁)ᴴ ∈ unitaryGroup n ℂ := mul_mem (hU t) (Unitary.star_mem (hU t₁))
      simp only [of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [sum_norm_sq_mulVec_of_mem_unitaryGroup hWu, hv]
  · ext ⟨i, b⟩ j
    simp only [readyProb, of_apply, hamp, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hW1, Matrix.one_mulVec, norm_mul, mul_pow, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hv, one_mul]


/-- **An ideal measurement in any basis creates a division event** for system ⊗ pointer.
This extends `GenStochasticProcess.measuredAt_isDivisionEvent`, where `V = 1` and the
system alone already divides. -/
theorem IsIdealMeasurement.isDivisionTime [Nonempty n] {V : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) {M : Matrix (n × Option n) (n × Option n) ℂ}
    (hM : IsIdealMeasurement V M) {U : ℝ → Matrix n n ℂ} (hU : ∀ t, U t ∈ unitaryGroup n ℂ)
    (t₁ : ℝ) :
    IsDivisionTime (fun t => readyProb (((U t * (U t₁)ᴴ) ⊗ₖ (1 : Matrix (Option n) (Option n) ℂ))
      * M * (U t₁ ⊗ₖ (1 : Matrix (Option n) (Option n) ℂ))) none) t₁ := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine isDivisionTime_of_rankOne hU
    (v := fun b => b.elim (Pi.single j₀ 1) fun a i => V i a)
    (w := fun b => b.elim 0 fun a i => V i a) (fun b => ?_) (fun b i j => ?_) t₁
  · cases b with
    | none => simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
    | some a => exact unitary_col_normSq_sum hV a
  · cases b with
    | none => simp [measKraus, (hM.2 i j).1]
    | some a => simp [measKraus, (hM.2 i j).2]

end ISM
