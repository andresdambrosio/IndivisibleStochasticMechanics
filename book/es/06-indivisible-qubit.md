# 6. El qubit indivisible: interferencia vista desde lo estocástico

> Código: `IndivisibleStochasticMechanics/Examples/Qubit.lean`

Este es el primer resultado "con física" del proyecto: un sistema cuántico concreto cuyo
proceso estocástico **demostramos** que es indivisible.

La tesis de que la interferencia y la indivisibilidad son dos caras del mismo fenómeno es
de Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)). El ejemplo concreto, con este hamiltoniano y estos instantes,
lo armamos para este curso, y la demostración formal en Lean es nuestra.

## El sistema

Dos configuraciones, $\mathcal{C} = \{0, 1\}$, con hamiltoniano $H = \sigma_x$. La
evolución es

$$U(t) = e^{-it\sigma_x} = \cos t\,\mathbb{1} - i\sin t\,\sigma_x = \begin{pmatrix}\cos t & -i\sin t\\ -i\sin t & \cos t\end{pmatrix},$$

y la regla de Born da

$$\Gamma(t) = \begin{pmatrix}\cos^2 t & \sin^2 t\\ \sin^2 t & \cos^2 t\end{pmatrix}.$$

Es la dinámica de las **oscilaciones de Rabi** ([Rabi, 1937](https://doi.org/10.1103/PhysRev.51.652)):
el sistema pasa de $0$ a $1$ y vuelve.

## Tres instantes clave

| $t$ | $\Gamma(t)$ | Interpretación |
|---|---|---|
| $0$ | $\begin{pmatrix}1&0\\0&1\end{pmatrix}$ | no pasó nada |
| $\pi/4$ | $\begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix}$ | mezcla total: la configuración actual no dice nada de la inicial |
| $\pi/2$ | $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ | intercambio determinista: $0 \to 1$ y $1 \to 0$ con certeza |

## El argumento

**Teorema.** $t' = \pi/4$ no es un evento de división. Por tanto, el proceso es indivisible.

*Demostración.* Supongamos que lo fuera. Entonces existiría una matriz $\Delta$ con
$\Gamma(\pi/2) = \Delta\,\Gamma(\pi/4)$. Pero las dos columnas de $\Gamma(\pi/4)$ son
iguales, ambas $(1/2,1/2)^T$. Las columnas de $\Delta\,\Gamma(\pi/4)$ son $\Delta$ aplicada
a las columnas de $\Gamma(\pi/4)$, así que también son iguales entre sí. Y las columnas
de $\Gamma(\pi/2)$ son $(0,1)^T$ y $(1,0)^T$, que son distintas. Contradicción.
$\blacksquare$

Hay un detalle notable: **ni siquiera hace falta que $\Delta$ sea estocástica**. Ninguna
ley lineal puede "des-mezclar" a partir de una distribución que ya olvidó la condición
inicial.

## Qué significa físicamente

En $\pi/4$ el sistema está en $0$ o en $1$ con probabilidad $1/2$, *sea cual sea* la
configuración inicial. Si el proceso fuera markoviano, la configuración en $\pi/4$ sería
todo lo que importa para el futuro, y el sistema habría perdido para siempre la memoria
de dónde empezó. Sin embargo, en $\pi/2$ "recuerda" perfectamente: el resultado depende
con certeza de la configuración inicial.

En lenguaje cuántico, eso es **interferencia**: las amplitudes se recombinan de forma
coherente. En lenguaje estocástico, es **indivisibilidad**: las leyes condicionan respecto
del instante $0$, no respecto del instante $\pi/4$. Son dos descripciones del mismo
fenómeno, y esa es la tesis de Barandes en un caso concreto.

## En Lean

La evolución unitaria:

```lean
noncomputable def U (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), -I * Real.sin t; -I * Real.sin t, Real.cos t]
```

`!![a, b; c, d]` es la notación de Mathlib para matrices escritas explícitamente.
Probamos que es unitaria (`U_mem_unitaryGroup`) y que `U 0 = 1` (`U_zero`). También
probamos que esta matriz explícita es de verdad la exponencial del capítulo anterior,
`U t = hamiltonianEvolution σx t` (`U_eq_hamiltonianEvolution`). La prueba diagonaliza
$\sigma_x = P\,\mathrm{diag}(1,-1)\,P^{-1}$ con $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$,
así que $e^{-it\sigma_x} = P\,\mathrm{diag}(e^{-it}, e^{it})\,P^{-1}$, y después usa
$e^{\pm it} = \cos t \pm i \sin t$. Con eso,
el capítulo anterior nos da el proceso gratis:

```lean
noncomputable def process : GenStochasticProcess (Fin 2) :=
  GenStochasticProcess.ofUnitary U U_mem_unitaryGroup U_zero
```

Calculamos $\Gamma(t)$ explícitamente (`process_Γ`) y después viene el teorema central:

```lean
theorem not_isDivisionEvent_pi_div_four : ¬ process.IsDivisionEvent (Real.pi / 4) := by
  rintro ⟨-, Δ, hΔ⟩
  have h := (hΔ (Real.pi / 2) (by linarith [Real.pi_pos])).2
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [process_Γ, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  linarith
```

Línea por línea:
1. `rintro ⟨-, Δ, hΔ⟩`: "supongamos que es un evento de división, con testigo $\Delta$".
2. `have h := ...`: aplicamos la hipótesis en $t = \pi/2$, después de comprobar que
   $\pi/2 \geq \pi/4$.
3. `h00`, `h01`: miramos las entradas $(0,0)$ y $(0,1)$ de la igualdad matricial.
4. `simp`: sustituye los valores concretos. Las entradas quedan
   - $(0,0)$: $0 = \tfrac12\Delta_{00} + \tfrac12\Delta_{01}$
   - $(0,1)$: $1 = \tfrac12\Delta_{00} + \tfrac12\Delta_{01}$
5. `linarith`: de ahí sale $0 = 1$, absurdo.

Es exactamente el argumento de "columnas iguales" en papel, restringido a la primera
fila. Finalmente:

```lean
theorem process_isIndivisible : process.IsIndivisible := fun h =>
  not_isDivisionEvent_pi_div_four (h _ (by positivity))
```

"Si fuera divisible, $\pi/4$ sería un evento de división, y acabamos de ver que no lo es."

## Todos los eventos de división

El argumento para $\pi/4$ usó que las columnas de $\Gamma(\pi/4)$ son iguales. Los otros
instantes necesitan otro argumento, y ese argumento da la respuesta completa.

**Teorema.** $t' \geq 0$ es un evento de división del qubit si y solo si $t'$ es un
múltiplo de $\pi/2$: $t' \in \{0, \pi/2, \pi, 3\pi/2, \dots\}$.

*Demostración.* Si $t' = k\pi/2$, entonces $\Gamma(t')$ es la identidad ($k$ par) o el
intercambio ($k$ impar). En los dos casos $\Gamma(t')^2 = \mathbb{1}$, así que
$\Delta(t \leftarrow t') = \Gamma(t)\,\Gamma(t')$ sirve: es un producto de matrices
estocásticas, por lo tanto estocástica, y $\Delta\,\Gamma(t') = \Gamma(t)\,\Gamma(t')^2 = \Gamma(t)$.

Si $t'$ no es múltiplo de $\pi/2$, entonces $c = \cos^2 t'$ y $s = \sin^2 t'$ son los dos
estrictamente positivos. Tomemos un instante posterior $t \geq t'$ en el que el sistema
se intercambió, $\Gamma(t) = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ (cualquier
$t = m\pi + \pi/2$ con $m$ suficientemente grande). La primera fila de
$\Gamma(t) = \Delta\,\Gamma(t')$ dice

$$0 = \Delta_{00}\,c + \Delta_{01}\,s, \qquad 1 = \Delta_{00}\,s + \Delta_{01}\,c.$$

$\Delta$ es estocástica, así que sus entradas son no negativas. En la primera ecuación,
una suma de términos no negativos da $0$, y $c, s > 0$, así que $\Delta_{00} = \Delta_{01} = 0$.
Entonces la segunda ecuación dice $1 = 0$. $\blacksquare$

Acá, a diferencia de $\pi/4$, que $\Delta$ sea estocástica es esencial. Siempre que
$\cos 2t' \neq 0$, que es el determinante de $\Gamma(t')$, la inversa existe y
$\Delta = \Gamma(t)\,\Gamma(t')^{-1}$ resuelve la ecuación. Solo que tiene entradas negativas:
es una ley *lineal* válida, pero no *estocástica*.

El panorama es claro. El proceso "se reinicia" justo en los instantes en que $\Gamma$ es
una permutación, es decir, cuando la configuración en $t'$ determina la inicial. Entre
esos instantes es indivisible. La idea general de que los eventos de división son los
instantes en que el proceso se puede reiniciar es de Barandes
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)). La divisibilidad de las dinámicas
de dos configuraciones ya fue caracterizada en general, con una imagen geométrica en el
espacio de matrices estocásticas $2\times 2$, por [Pimenta, 2025](https://arxiv.org/abs/2505.08785); nuestro teorema es un caso
particular, calculado directamente para este curso. La demostración en Lean es nuestra.

En Lean:

```lean
theorem isDivisionEvent_iff_exists_nat (t' : ℝ) :
    process.IsDivisionEvent t' ↔ ∃ k : ℕ, t' = k * (Real.pi / 2)

theorem isDivisionEvent_pi_div_two : process.IsDivisionEvent (Real.pi / 2)

theorem not_isDivisionEvent_of_mem_Ioo {t' : ℝ} (ht : t' ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ process.IsDivisionEvent t'
```

El núcleo es `isDivisionEvent_iff`, que enuncia la condición como $\sin 2t' = 0$
(recordá que $\sin 2t' = 2 \sin t' \cos t'$). La prueba sigue el argumento en papel: el
instante posterior es `m * π + π / 2` con `m = ⌈t' / π⌉₊` (el techo, un número natural), y
`nonneg_of_mem_colStochastic` da las entradas no negativas de $\Delta$.

## La interferencia, cuantificada

> Código: `IndivisibleStochasticMechanics/Quantum/Interference.lean`

¿Por qué el proceso no se divide en $\pi/4$? Partí la evolución en $t'$: escribí
$U(t) = W\,U(t')$ con $W = U(t)\,U(t')^\dagger$. La regla de Born da

$$\Gamma_{ij}(t) = \Big|\sum_k W_{ik}\,U_{kj}(t')\Big|^2
= \sum_k |W_{ik}|^2\,\Gamma_{kj}(t') \;+\; I_{ij}(t,t'),$$

donde el **término de interferencia** $I_{ij}$ junta los términos cruzados $k \neq l$,
$\sum_{k\neq l} \mathrm{Re}\big(\overline{W_{ik}U_{kj}}\,W_{il}U_{lj}\big)$. El primer
término es lo que haría una cadena de Markov: ir a $k$ en $t'$ y después saltar con las
probabilidades uniestocásticas $|W|^2$. El segundo es la corrección. Si se anula para todo
$t \geq t'$, entonces $\Delta(t) = |W|^2$ sirve y $t'$ es un evento de división.

Para el qubit de $\pi/4$ a $\pi/2$, $W = U(\pi/4)$ y todos los $|W_{ik}|^2 = 1/2$. El
término "clásico" da una probabilidad de quedarse de $1/2$, pero el sistema seguro se
intercambió, $\Gamma_{00}(\pi/2) = 0$. El término de interferencia vale exactamente $-1/2$
(`ISM.Qubit.interference_pi_div_four`). La descomposición es álgebra elemental; hace
concreta, en el marco de Barandes
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)), la relación entre interferencia e
indivisibilidad.

```lean
theorem GenStochasticProcess.ofUnitary_Γ_eq_add_interference ... (t t' : ℝ) (i j : n) :
    (ofUnitary U hU h0).Γ t i j =
      ((Matrix.of fun i k => ‖(U t * (U t')ᴴ) i k‖ ^ 2) * (ofUnitary U hU h0).Γ t') i j +
        interference (U t * (U t')ᴴ) (U t') i j
```

## Cualquier hamiltoniano, no solo este

> Código: `IndivisibleStochasticMechanics/Quantum/HamiltonianDivision.lean`

El ejercicio 4 de abajo tiene una respuesta general. Para **cualquier** $H$ hermítico y el
proceso $\Gamma(t) = |e^{-itH}|^2$:

**Teorema.** $t' \geq 0$ es un evento de división si y solo si $\Gamma(t')$ es una matriz
de permutación (todas sus entradas son $0$ o $1$).

**Corolario.** Un proceso hamiltoniano es divisible solo si $\Gamma(t) = \mathbb{1}$ para
todo $t \geq 0$. Todo otro proceso hamiltoniano es indivisible.

*Idea de la demostración.* Si $\Gamma(t')$ es una permutación $X$, entonces
$\Delta(t) = \Gamma(t)X^T$ sirve. Para la vuelta, tres ingredientes:

1. **Recurrencia.** El grupo unitario es compacto, así que la sucesión $U(k)$,
   $k \in \mathbb{N}$, tiene una subsucesión convergente $U(\varphi(m))$. Entonces
   $U(\varphi(2m) - \varphi(m)) = U(\varphi(2m))U(\varphi(m))^\dagger \to \mathbb{1}$: la
   evolución vuelve arbitrariamente cerca de la identidad en tiempos $T$ arbitrariamente
   tardíos.
2. **Compacidad de las matrices estocásticas.** En esos tiempos
   $\Gamma(T) = \Delta(T)\,\Gamma(t')$ y $\Gamma(T) \to \mathbb{1}$. Una subsucesión de
   $\Delta(T)$ converge a una $\Delta^*$ estocástica con $\Delta^*\,\Gamma(t') = \mathbb{1}$.
3. **El lema de Barandes** ([Barandes, 2025](https://arxiv.org/abs/2507.21192), §2.2,
   nota 7): una matriz estocástica con inversa no negativa tiene solo entradas $0$ y $1$.
   $\blacksquare$

El corolario sale por continuidad: cada entrada de $\Gamma(t)$ es continua, empieza en $0$
o en $1$, y solo podría cambiar pasando por $1/2$, cosa que el teorema prohíbe.

Barandes argumenta que los tiempos intermedios de una evolución uniestocástica no son
eventos de división ([Barandes, 2025](https://arxiv.org/abs/2507.21192)), y
[Benatti, Chruściński y Nichele, 2024](https://arxiv.org/abs/2405.05794) muestran que la
reducción clásica de una dinámica unitaria pierde la P-divisibilidad. El enunciado preciso
de arriba, para nuestra definición de evento de división, y su demostración son, hasta
donde sabemos, originales del proyecto. Para el triángulo del capítulo 12 da enseguida los
eventos de división: los múltiplos de $2\pi/3$ (`ISM.Triangle.isDivisionEvent_iff`).

```lean
theorem GenStochasticProcess.ofHamiltonian_isDivisionEvent_iff {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (t' : ℝ) :
    (ofHamiltonian H hH).IsDivisionEvent t' ↔
      0 ≤ t' ∧ ∀ i j, (ofHamiltonian H hH).Γ t' i j = 0 ∨ (ofHamiltonian H hH).Γ t' i j = 1

theorem GenStochasticProcess.ofHamiltonian_isIndivisible_iff {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    (ofHamiltonian H hH).IsIndivisible ↔ ∃ t, 0 ≤ t ∧ (ofHamiltonian H hH).Γ t ≠ 1
```

## ¿Divisible al principio?

> Código: `IndivisibleStochasticMechanics/Stochastic/FiniteHorizon.lean`,
> `IndivisibleStochasticMechanics/Quantum/InitialDivision.lean`,
> `IndivisibleStochasticMechanics/Examples/InitialDivision.lean`

La demostración anterior espera a que el sistema vuelva cerca de su punto de partida, y eso
puede tardar muchísimo. ¿Y si miramos solo un rato? Decimos que $t'$ **divide hasta el
horizonte $T$** si el factor estocástico existe para todo $t \in [t', T]$, y que el proceso
es **divisible en $[0, T]$** si todo instante de la ventana divide hasta $T$. Un instante es
un evento de división exactamente cuando divide hasta cualquier horizonte
(`isDivisionEvent_iff_forall_until`).

**El qubit.** El contraste entre las dos columnas de $\Gamma(t)$ es $\cos 2t$, y una matriz
estocástica no puede aumentarlo. Hay un factor de $s$ a $t$ si y solo si
$|\cos 2t| \leq |\cos 2s|$ (`Qubit.exists_factor_iff`). Para $0 < t' < \pi/2$ eso da el
horizonte exacto $\max(t', \pi/2 - t')$, y entonces:

**Teorema.** El qubit es divisible en $[0, T]$ si y solo si $T \leq \pi/4$.

Hasta $\pi/4$, un proceso de Markov con tasas que dependen del tiempo da las mismas
probabilidades desde $t = 0$. La indivisibilidad aparece cuando vuelve contraste que se
había perdido. En lo esencial esto está en
[Pimenta, 2025](https://arxiv.org/abs/2505.08785) (§V.3, ecs. 59–60), que calcula el factor
y observa que el proceso es divisible mientras su matriz se mueve hacia el centro. El
enunciado con horizonte finito y la prueba en Lean son nuestros.

**Todos los enlaces abiertos.** Para tiempos chicos $\Gamma_{ij}(t) \approx |H_{ij}|^2 t^2$
si $i \neq j$, así que la tasa instantánea de $j$ a $i$ es aproximadamente
$2|H_{ij}|^2\,t > 0$. Las tasas no negativas caracterizan la divisibilidad
([Benatti, Chruściński y Nichele, 2024](https://arxiv.org/abs/2405.05794)).

**Teorema.** Si $H_{ij} \neq 0$ para todo $i \neq j$, el proceso es divisible en algún
$[0, T]$ con $T > 0$.

**Un enlace que falta.** Si $H_{ij} = 0$, el sistema solo puede ir de $j$ a $i$ pasando por
sitios intermedios, y la tasa dominante en el instante $s$ es $s^3 B_{ij}$, con

$$B_{ij} = \Big|\sum_k H_{ik}H_{kj}\Big|^2 - 2\sum_k |H_{ik}|^2\,|H_{kj}|^2.$$

El primer término es la interferencia de los caminos de dos pasos. El segundo es lo que ya
aportarían saltos de Markov sucesivos por los mismos sitios.

**Teorema.** Si $B_{ij} < 0$ para algún enlace que falta, el proceso no es divisible en
ningún $[0, T]$ con $T > 0$. Si $B_{ij} > 0$ para todos los enlaces que faltan, es divisible
en alguna de esas ventanas.

El teorema no decide el caso $B_{ij} = 0$. Con un solo sitio intermedio
$B_{ij} = -|H_{ik}H_{kj}|^2 < 0$, así que una cadena de tres o más sitios con enlaces solo
entre vecinos es indivisible desde el comienzo. Por la desigualdad de Cauchy–Schwarz, $m$
sitios intermedios dan $B_{ij} \leq (m-2)\sum_k |H_{ik}|^2|H_{kj}|^2$ (en papel, sin
formalizar): hacen falta al menos tres caminos para un balance positivo. En el grafo completo
al que le falta un enlace, con los demás iguales a $1$, $B = m^2 - 2m$ con $m = N - 2$:

| Sitios $N$ | $B$ | Al principio |
|---|---|---|
| 3 | $-1$ | indivisible (`ThreePath.not_isDivisibleUntil`, con enlaces $1/\sqrt2$) |
| 4 | $0$ | el teorema no decide |
| 5 | $3$ | divisible (`almostComplete_five`) |

Los dos teoremas para $H$ general son, hasta donde sabemos, originales del proyecto. La
búsqueda bibliográfica fue corta, así que avisanos si conocés una fuente anterior. Dependen
de la base de configuraciones y hablan solo de las probabilidades desde $t = 0$, no de lo que
pasa si alguien mide en el medio.

```lean
theorem exists_isDivisibleUntil_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hq : ∀ i j, i ≠ j → H i j = 0 → 0 < twoStepBalance H i j) :
    ∃ T, 0 < T ∧ (ofHamiltonian H hH).IsDivisibleUntil T

theorem not_isDivisibleUntil_of_balance {H : Matrix n n ℂ} (hH : H.IsHermitian) {i j : n}
    (hij : i ≠ j) (h0 : H i j = 0) (hq : twoStepBalance H i j < 0) {T : ℝ} (hT : 0 < T) :
    ¬ (ofHamiltonian H hH).IsDivisibleUntil T
```

*Idea de la demostración.* Fuera de la diagonal, las entradas de $\Gamma(t)\,\Gamma(s)^{-1}$
valen $0$ cuando $t = s$, y su derivada es $\sum_k \Gamma'_{ik}(t)\,(\Gamma(s)^{-1})_{kj}$.
Para un enlace que falta eso es $t^3\big(A + (s/t)^2 C\big)$, donde
$A \to |\sum_k H_{ik}H_{kj}|^2$ y $C \to -2\sum_k |H_{ik}|^2|H_{kj}|^2$. Como
$0 \leq (s/t)^2 \leq 1$, la suma es no negativa si $A$ y $A + C$ son positivos. En $t = s$
tiene el signo de $B_{ij}$. $\blacksquare$

En el [capítulo 18](18-quantum-computing.md) el mismo argumento de las columnas
iguales se aplica a dos compuertas que se cancelan. Allí calculamos el error
mínimo de cualquier regla estocástica sobre el registro intermedio.

## Ejercicios

1. (Papel) Da una segunda prueba de que ningún $t' \in (0, \pi/2)$ distinto de $\pi/4$ es
   un evento de división. Escribí
   $\Gamma(t) = \tfrac12\begin{pmatrix}1+\lambda & 1-\lambda\\ 1-\lambda & 1+\lambda\end{pmatrix}$
   con $\lambda = \cos 2t$, calculá $\Gamma(t)\,\Gamma(t')^{-1}$ y usá el ejercicio 2 del
   capítulo 4.
2. (Papel) Calculá explícitamente $\Delta = \Gamma(\pi/2)\,\Gamma(\pi/6)^{-1}$ y encontrá sus
   entradas negativas.
3. (Lean) Probá que $\Gamma$ tiene período $\pi$: `process.Γ (t + Real.pi) = process.Γ t`.
   Pista: `process_Γ`, `Real.cos_add_pi`, `Real.sin_add_pi`.
4. (Para pensar) En $\pi/2$ el sistema "se reinicia". ¿Es una coincidencia que sea
   justo cuando $U(\pi/2)$ es, salvo fases, una permutación? (No: mirá la sección
   "Cualquier hamiltoniano, no solo este" de arriba.)
5. (Papel) Calculá el término de interferencia $I_{01}(\pi/2, \pi/4)$ y verificá que los
   dos términos suman $\Gamma_{01}(\pi/2) = 1$.
6. (Papel) Cuatro sitios forman un anillo, con enlaces iguales solo entre vecinos. Calculá
   $B_{ij}$ para un par de sitios opuestos. ¿Qué dice el teorema? ¿Qué cambia si un enlace
   tiene el signo opuesto?
