/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Circuit
public import IndivisibleStochasticMechanics.Quantum.Interference
public import IndivisibleStochasticMechanics.Quantum.Decoherence

/-!
# Wires, permutations and partial circuit readout

A register split is an equivalence between basis labels and a pair of labels
(selected, spectator). For a measured subsystem, sum over the discarded outputs
after computing the full amplitudes. The interference correction can cancel
in the marginal even if individual joint outputs show interference.

See Nielsen and Chuang (2010), ch. 2 and 4, and Barandes, arXiv:2302.10778.
-/

@[expose] public section

open Matrix Kronecker

namespace ISM.Circuit

variable {n m w : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype w] [DecidableEq w]

/-- Lift a gate to a register using a split into selected wires and spectators. -/
noncomputable def place (e : w ≃ n × m) (A : unitaryGroup n ℂ) : unitaryGroup w ℂ :=
  ⟨(A.val ⊗ₖ (1 : Matrix m m ℂ)).submatrix e e,
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary A.property (one_mem _))⟩

theorem place_apply (e : w ≃ n × m) (A : unitaryGroup n ℂ) (i j : w) :
    (place e A).val i j =
      if (e i).2 = (e j).2 then A.val (e i).1 (e j).1 else 0 := by
  simp [place, Matrix.one_apply]

/-- A one-qubit gate on any labelled wire. -/
noncomputable def onWire (i : w) (A : unitaryGroup (Fin 2) ℂ) :
    unitaryGroup (w → Fin 2) ℂ :=
  place (Equiv.funSplitAt i (Fin 2)) A

theorem onWire_apply (i : w) (A : unitaryGroup (Fin 2) ℂ) (x y : w → Fin 2) :
    (onWire i A).val x y =
      if (∀ k, k ≠ i → x k = y k) then A.val (x i) (y i) else 0 := by
  rw [onWire, place_apply]
  simp [Equiv.funSplitAt, Equiv.piSplitAt, funext_iff, Subtype.forall]

/-- Separate an ordered pair of distinct wires from the spectators. -/
noncomputable def pairSplit (i j : w) (h : j ≠ i) :
    (w → Fin 2) ≃ (Fin 2 × Fin 2) ×
      ({k : {k : w // k ≠ i} // k ≠ ⟨j, h⟩} → Fin 2) :=
  (Equiv.funSplitAt i (Fin 2)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt ⟨j, h⟩ (Fin 2))).trans
      (Equiv.prodAssoc _ _ _).symm)

omit [Fintype w] in
theorem pairSplit_apply (i j : w) (h : j ≠ i) (x : w → Fin 2) :
    (pairSplit i j h x).1 = (x i, x j) := rfl

/-- A classical reversible update acting on basis columns. -/
noncomputable def permutation (f : Equiv.Perm n) : unitaryGroup n ℂ :=
  ⟨(1 : Matrix n n ℂ).submatrix (Equiv.refl n) f,
    submatrix_equiv_mem_unitary.mpr (one_mem _)⟩

theorem permutation_apply (f : Equiv.Perm n) (i j : n) :
    normSqMatrix (permutation f).val i j = if i = f j then 1 else 0 := by
  by_cases h : i = f j <;> simp [permutation, normSqMatrix, Matrix.one_apply, h]

theorem permutation_mul (f g : Equiv.Perm n) :
    (permutation g).val * (permutation f).val = (permutation (f.trans g)).val := by
  ext i j
  simp [permutation, Matrix.mul_apply, Matrix.one_apply]

/-- Prepare the auxiliary register in zero, run all gates, then forget that register. -/
noncomputable def readout [Zero m] (gates : List (unitaryGroup (n × m) ℂ)) : Matrix n n ℝ :=
  envMarginal (prefixMatrix gates gates.length) 0

theorem readout_stochastic [Zero m] (gates : List (unitaryGroup (n × m) ℂ)) :
    readout gates ∈ colStochastic ℝ n := by
  apply IsUnitaryDilation.mem_colStochastic (U := prefixMatrix gates gates.length) (e₀ := 0)
  exact ⟨((gates.take gates.length).reverse.prod).property, fun _ _ => rfl⟩

theorem readout_apply [Zero m] (gates : List (unitaryGroup (n × m) ℂ)) (i j : n) :
    readout gates i j = ∑ e : m, (process gates).Γ gates.length (i, e) (j, 0) := by
  rw [process_nat]
  rfl

/-- Split the circuit into preparation and continuation before summing over hidden wires. -/
theorem readout_append [Zero m] (a b : List (unitaryGroup (n × m) ℂ)) (i j : n) :
    let U := prefixMatrix a a.length
    let W := prefixMatrix b b.length
    readout (a ++ b) i j =
      (∑ e : m, (normSqMatrix W * normSqMatrix U) (i, e) (j, 0)) +
      ∑ e : m, interference W U (i, e) (j, 0) := by
  simp only [readout, envMarginal, List.length_append, prefixMatrix_append, of_apply,
    norm_sq_mul_apply, Finset.sum_add_distrib]
  rfl

theorem readout_exact_iff [Zero m] (a b : List (unitaryGroup (n × m) ℂ)) (i j : n) :
    let U := prefixMatrix a a.length
    let W := prefixMatrix b b.length
    readout (a ++ b) i j = (∑ e : m, (normSqMatrix W * normSqMatrix U) (i, e) (j, 0)) ↔
      (∑ e : m, interference W U (i, e) (j, 0)) = 0 := by
  rw [readout_append]
  exact add_eq_left

end ISM.Circuit
