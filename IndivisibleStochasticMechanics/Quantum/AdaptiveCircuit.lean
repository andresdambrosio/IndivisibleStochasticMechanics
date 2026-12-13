/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.Channel

/-!
# Adaptive instruments (Nielsen and Chuang, chapters 2 and 8)

A transcript pairs a recorded Kraus outcome with the remaining record, whose type
can depend on that outcome. A singleton outcome implements a unitary gate.
-/

@[expose] public section

open Matrix
namespace ISM

inductive Plan (n : Type) [Fintype n] [DecidableEq n] : (R : Type) → [Fintype R] → Type 1
  | stop : Plan n Unit
  | step {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)]
      (K : A → Matrix n n ℂ) (h : IsKrausFamily K) (next : ∀ a, Plan n (B a)) :
      Plan n (Sigma B)

namespace Plan
variable {n R : Type} [Fintype n] [DecidableEq n] [Fintype R]

noncomputable def branch (p : Plan n R) : R → Matrix n n ℂ :=
  Plan.rec (motive := fun T _ _ => T → Matrix n n ℂ) (fun _ => 1)
    (fun K _ _ ih r => ih r.1 r.2 * K r.1) p

noncomputable def evolve (p : Plan n R) (r : R) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  Plan.rec (motive := fun T _ _ => T → Matrix n n ℂ → Matrix n n ℂ)
    (fun _ x => x) (fun K _ _ ih t x => ih t.1 t.2 (K t.1 * x * (K t.1)ᴴ)) p r ρ

theorem evolve_eq (p : Plan n R) (r : R) (ρ : Matrix n n ℂ) :
    p.evolve r ρ = p.branch r * ρ * (p.branch r)ᴴ := by
  induction p generalizing ρ with
  | stop => simp [branch, evolve]
  | step K _ next ih =>
    obtain ⟨a, r⟩ := r
    change (next a).evolve r (K a * ρ * (K a)ᴴ) =
      ((next a).branch r * K a) * ρ * ((next a).branch r * K a)ᴴ
    rw [ih, conjTranspose_mul]
    simp [Matrix.mul_assoc]

theorem complete (p : Plan n R) : IsKrausFamily p.branch := by
  unfold IsKrausFamily
  induction p with
  | stop => simp [branch]
  | step K h next ih =>
    rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
    change (∑ r, ((next a).branch r * K a)ᴴ * ((next a).branch r * K a)) = _
    simp only [conjTranspose_mul]
    simp only [← Matrix.mul_assoc, ← Finset.sum_mul]
    simp only [Matrix.mul_assoc, ← Finset.mul_sum, ih, Matrix.mul_one]

theorem joint (p : Plan n R) (r : R) (i j : n) :
    p.evolve r (diagonal fun k => if k = j then 1 else 0) i i =
      ((‖p.branch r i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [evolve_eq, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem discard (p : Plan n R) : krausTransition p.branch ∈ colStochastic ℝ n :=
  p.complete.krausTransition_mem_colStochastic

end Plan
end ISM
