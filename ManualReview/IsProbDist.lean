import IndivisibleStochasticMechanics.Stochastic.Basic

/-!
# Revisión manual: `ISM.IsProbDist`

Entrada de `TRUSTED.md`: "a probability distribution on a finite configuration space".
Fuente: standard. Definición en `IndivisibleStochasticMechanics/Stochastic/Basic.lean:38`.

Cómo usar este archivo:

    export PATH="$HOME/.elan/bin:$PATH"
    lake env lean ManualReview/IsProbDist.lean

Si no imprime errores, todas las pruebas pasan. Las salidas de `#print` y `#check` aparecen
como mensajes. En el editor (VS Code) podés poner el cursor sobre cada línea y mirar el
"Lean Infoview". Cambiá los números de los ejemplos para ver qué se rompe.

Este archivo no forma parte de la librería: `lake build` no lo compila.
-/

open Matrix

namespace ISM.ManualReview

/-! ## 1. Ver la definición exacta

Debería mostrar dos campos: `nonneg : ∀ i, 0 ≤ p i` y `sum_eq_one : ∑ i, p i = 1`,
y la hipótesis `[Fintype n]` (configuraciones finitas). -/

#print ISM.IsProbDist
#check @ISM.IsProbDist.mk

/-! ## 2. Comparación con la definición estándar de Mathlib

`stdSimplex ℝ n` es el símplex estándar de Mathlib: los vectores no negativos que suman 1.
Que `IsProbDist` sea *exactamente* eso es la verificación más fuerte de que la definición
dice lo que tiene que decir. (Mathlib marcó `stdSimplex` como obsoleto en favor de
`Convexity.StdSimplex`, que usa pesos `Finsupp`; por eso se silencia el aviso.) -/

set_option linter.deprecated false in
theorem isProbDist_iff_mem_stdSimplex {n : Type*} [Fintype n] (p : n → ℝ) :
    ISM.IsProbDist p ↔ p ∈ stdSimplex ℝ n :=
  ⟨fun h => ⟨h.nonneg, h.sum_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ## 3. Ejemplos que *deben* ser distribuciones -/

/-- La distribución uniforme sobre 3 configuraciones: `(1/3, 1/3, 1/3)`. -/
example : ISM.IsProbDist (fun _ : Fin 3 => (1 / 3 : ℝ)) where
  nonneg _ := by norm_num
  sum_eq_one := by simp

/-- Una distribución no uniforme: `(1/2, 1/4, 1/4)`. -/
example : ISM.IsProbDist ![(1 / 2 : ℝ), 1 / 4, 1 / 4] where
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by simp [Fin.sum_univ_succ]; norm_num

/-- La delta en una configuración `j` (el sistema está en `j` con certeza). -/
example {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    ISM.IsProbDist (fun i => if i = j then (1 : ℝ) else 0) where
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Las mezclas (combinaciones convexas) de distribuciones son distribuciones. -/
example {n : Type*} [Fintype n] {p q : n → ℝ} (hp : ISM.IsProbDist p)
    (hq : ISM.IsProbDist q) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ISM.IsProbDist (fun i => a * p i + (1 - a) * q i) where
  nonneg i := by have := hp.nonneg i; have := hq.nonneg i; positivity
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_eq_one,
      hq.sum_eq_one]
    ring

/-! ## 4. Ejemplos que *no deben* ser distribuciones -/

/-- Suma 1 pero tiene una entrada negativa: `(2, -1)`. -/
example : ¬ ISM.IsProbDist ![(2 : ℝ), -1] := by
  intro h
  have := h.nonneg 1
  norm_num at this

/-- No negativa pero no suma 1: `(1/2, 1/4)`. -/
example : ¬ ISM.IsProbDist ![(1 / 2 : ℝ), 1 / 4] := by
  intro h
  have := h.sum_eq_one
  simp [Fin.sum_univ_succ] at this
  norm_num at this

/-- Caso borde: sin configuraciones no hay ninguna distribución (la suma vacía es 0). -/
example (p : Fin 0 → ℝ) : ¬ ISM.IsProbDist p := by
  intro h
  have := h.sum_eq_one
  simp at this

/-! ## 5. Consecuencias que usa el resto del proyecto -/

/-- Cada probabilidad está entre 0 y 1. -/
example {n : Type*} [Fintype n] {p : n → ℝ} (hp : ISM.IsProbDist p) (i : n) : p i ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun j _ => hp.nonneg j) (Finset.mem_univ i)

/-- Una matriz estocástica por columnas lleva distribuciones en distribuciones
(`ISM.IsProbDist.mulVec`). Ejemplo concreto: la matriz que intercambia las dos
configuraciones lleva `(1/4, 3/4)` en `(3/4, 1/4)`. -/
example : ISM.IsProbDist (!![(0 : ℝ), 1; 1, 0] *ᵥ ![1 / 4, 3 / 4]) := by
  apply ISM.IsProbDist.mulVec
  · refine mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases j <;> simp [Fin.sum_univ_succ]
  · exact ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_succ]; norm_num⟩

example : (!![(0 : ℝ), 1; 1, 0] *ᵥ ![1 / 4, 3 / 4]) = ![3 / 4, 1 / 4] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-! ## Checklist para marcar ✅ en `TRUSTED.md`

- [ ] La sección 1 muestra exactamente `nonneg` y `sum_eq_one`, sobre un `Fintype`.
- [ ] La sección 2 compila: `IsProbDist` coincide con el símplex estándar de Mathlib.
- [ ] Las secciones 3 y 4 compilan, y los ejemplos coinciden con tu intuición física.
- [ ] Nota opcional para "Notes": solo espacios finitos; el caso continuo está en
      `Stochastic/Kernel.lean` (`ProbabilityTheory.Kernel`).
-/

end ISM.ManualReview
