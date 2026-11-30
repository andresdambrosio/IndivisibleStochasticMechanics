# 12. Los números complejos y un bit oculto

> Código: `IndivisibleStochasticMechanics/Quantum/RealDilation.lean` y
> `IndivisibleStochasticMechanics/Examples/Qubit.lean`

## La idea física

En todos los capítulos anteriores la representación de Born $\Theta(t)$ fue una matriz
**compleja**. Pero en la mecánica estocástica indivisible el contenido físico son las
probabilidades de transición $\Gamma_{ij}(t)$, que son números reales. ¿Hacen falta de
verdad los números complejos?

Para un único instante, no. La dilatación del capítulo 8 tiene columnas reales
$\sqrt{\Gamma_{ij}}$, así que toda matriz estocástica es el marginal de una matriz
ortogonal *real*. La pregunta es sobre familias enteras. Un proceso hamiltoniano
$\Gamma(t) = |e^{-itH}|^2$ viene de un grupo uniparamétrico, y queremos que la descripción
real conserve esa estructura.

La respuesta clásica es que se puede cambiar $\mathbb{C}$ por **un bit extra**.
Stueckelberg mostró que la teoría cuántica se puede escribir en un espacio de Hilbert
*real* del doble de dimensión, siempre que tenga un operador $J$ con $J^2 = -1$
(E. C. G. Stueckelberg, Helv. Phys. Acta 33, 727 (1960); ver también
[Myrheim, 1999](https://arxiv.org/abs/quant-ph/9905037)). Barandes usa la misma
construcción para los procesos indivisibles
([Barandes, 2025, §4.2](https://arxiv.org/abs/2507.21192)), y sostiene que ese $J$ *es*
$\mathbb{C}$ disfrazado ([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)). En este
capítulo formalizamos esa construcción para los procesos hamiltonianos. Después
demostramos que para algunos hamiltonianos, entre ellos el qubit del capítulo 6, el bit
oculto no hace falta.

## Realificación

Escribí una matriz compleja como $U = A + iB$, con $A$ y $B$ reales. Su
**realificación** es la matriz real
$$\mathrm{realify}(U) = \begin{pmatrix} A & -B \\ B & A \end{pmatrix}$$
sobre las configuraciones $n \times \{\text{re}, \text{im}\}$. En Lean la etiqueta extra es
un `Bool`: `false` para la parte real y `true` para la imaginaria. El bit extra registra si
una amplitud se guarda como parte real o como parte imaginaria.

La realificación convierte $U v$ en una multiplicación de matrices reales común sobre
$(\operatorname{Re} v, \operatorname{Im} v)$. Por eso respeta sumas y productos, y manda
$U^\dagger$ a la traspuesta:
$$\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V), \qquad
\mathrm{realify}(U^\dagger) = \mathrm{realify}(U)^{\mathsf T}.$$
Salen dos consecuencias:

- una matriz unitaria se vuelve una matriz real **ortogonal**;
- como la realificación es continua, conmuta con la exponencial:
  $\mathrm{realify}(e^{X}) = e^{\mathrm{realify}(X)}$.

Además, $|U_{ij}|^2 = A_{ij}^2 + B_{ij}^2$ es exactamente la suma, sobre el bit oculto, de
los cuadrados de las entradas de $\mathrm{realify}(U)$ en la columna $(j, b)$,
**cualquiera sea $b$**.

## Cambiar ℂ por un bit oculto

Juntemos todo para $U(t) = e^{-itH}$. El generador real
$$\mathcal{A} = \mathrm{realify}(-iH)$$
es antisimétrico ($\mathcal{A}^{\mathsf T} = -\mathcal{A}$) cuando $H$ es hermítico, y
$\mathrm{realify}(e^{-itH}) = e^{t\mathcal{A}}$.

**Teorema (bit oculto).** Para todo $H$ hermítico, las matrices $e^{t\mathcal{A}}$ forman
un grupo uniparamétrico ortogonal real sobre $n\times\mathrm{Bool}$, y
$$\Gamma_{ij}(t) = \sum_{a} \big(e^{t\mathcal{A}}\big)_{(i,a),(j,b)}^2$$
para cualquiera de los dos valores iniciales $b$ del bit.

En el lenguaje del capítulo 8, el bit es un **entorno de tamaño dos** y la matriz que
dilata es real. Hay una diferencia importante con ese capítulo: allá la unitaria $U(t)$ se
elegía por separado en cada instante, y acá $e^{t\mathcal{A}}$ es un grupo de verdad,
$e^{(s+t)\mathcal{A}} = e^{s\mathcal{A}} e^{t\mathcal{A}}$.

## El bit no es estructura gratis

Las matrices realificadas no son matrices reales cualesquiera. Todas conmutan con
$$J = \mathrm{realify}(i\cdot 1), \qquad J^2 = -1, \qquad J^{\mathsf T} = -J,$$
que en cada bloque es la rotación de un cuarto de vuelta
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. También demostramos la recíproca: **una
matriz real sobre $n\times\mathrm{Bool}$ conmuta con $J$ si y solo si es la realificación
de una matriz compleja.** O sea que la descripción real con un bit oculto es la
descripción compleja escrita en componentes. Ese es el argumento de Barandes
([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)): un operador $J$ con $J^2 = -1$
que conmuta con toda la dinámica es $\mathbb{C}$ con otro nombre.

## Cuándo no hace falta el bit oculto

A veces el bit sobra. Supongamos que $H$ es **equivalente por gauge a una matriz
puramente imaginaria**: hay fases $d_i$ ($|d_i| = 1$) y una matriz real $S$ con
$$H_{ij} = \bar d_i\,(i S_{ij})\,d_j .$$
Entonces $-itH = D^\dagger (tS) D$ con $D = \operatorname{diag}(d)$, así que
$e^{-itH} = D^\dagger e^{tS} D$, y las fases desaparecen de los módulos al cuadrado:

**Teorema (sin bit oculto).** Con esa hipótesis, $\Gamma_{ij}(t) = (e^{tS})_{ij}^2$, y
$e^{tS}$ es un grupo uniparamétrico ortogonal real sobre las propias configuraciones. La
hermiticidad obliga a que $S^{\mathsf T} = -S$.

**El qubit.** Para $H = \sigma_x$ tomá $d = (1, i)$. Entonces
$D\sigma_x D^\dagger = \sigma_y = iS$ con
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0\end{pmatrix}$, y $e^{tS}$ es la rotación del plano
$$e^{tS} = \begin{pmatrix} \cos t & -\sin t \\ \sin t & \cos t \end{pmatrix}.$$
Los cuadrados de sus entradas son los $\cos^2 t$ y $\sin^2 t$ del capítulo 6. O sea que el
qubit indivisible es la sombra de una **rotación real** común del plano, sin números
complejos y sin bit oculto. La indivisibilidad sigue ahí: una rotación de $\pi/4$ seguida
de otra de $\pi/4$ es una rotación de $\pi/2$, pero los cuadrados de las entradas no se
componen así.

**Créditos y límites.** El teorema es elemental. Que las fases en las aristas de un
hamiltoniano son en parte una libertad de gauge, y que solo son invariantes las fases
alrededor de los lazos cerrados, es estándar en la teoría de las caminatas cuánticas
quirales ([Zimborás et al., 2013](https://arxiv.org/abs/1208.4049)). Hasta donde sabemos,
la lectura "para estos hamiltonianos no hace falta bit oculto" en el marco de los procesos
indivisibles es nuestra. La condición es solo **suficiente**. Caracterizar exactamente qué
procesos hamiltonianos se realizan con un grupo ortogonal real sin dimensión extra, y si
toda realización real tiene que conmutar con algún $J$, son preguntas abiertas en
[`ROADMAP.md`](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md).

## En Lean

```lean
def realify : Matrix n n ℂ →+* Matrix (n × Bool) (n × Bool) ℝ

theorem realify_mem_orthogonalGroup (hU : U ∈ unitaryGroup n ℂ) :
    realify U ∈ orthogonalGroup (n × Bool) ℝ

theorem commute_complexStructure_iff (M : Matrix (n × Bool) (n × Bool) ℝ) :
    Commute M complexStructure ↔ ∃ U : Matrix n n ℂ, realify U = M

theorem ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator (hH : H.IsHermitian)
    (t : ℝ) (i j : n) (b : Bool) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j =
      ∑ a, exp (t • realGenerator H) (i, a) (j, b) ^ 2

theorem ofHamiltonian_Γ_eq_sq_exp_of_gauge (hH : H.IsHermitian)
    (hd : ∀ i, ‖d i‖ = 1) (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j)
    (t : ℝ) (i j : n) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j = exp (t • S) i j ^ 2

theorem Qubit.process_Γ_eq_sq_exp (t : ℝ) (i j : Fin 2) :
    process.Γ t i j = NormedSpace.exp (t • rotGen) i j ^ 2
```

El paso clave es `NormedSpace.map_exp` de Mathlib: todo homomorfismo de anillos continuo
conmuta con la exponencial. En Mathlib las matrices no tienen una norma canónica, así que
elegimos la norma de operador de forma local (`open scoped Norms.Operator`) solo para ese
paso.

## Ejercicios

1. (Papel) Verificá que $\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V)$
   para matrices de $1\times 1$, o sea, para números complejos.
2. (Papel) Calculá $\mathcal{A} = \mathrm{realify}(-i\sigma_x)$ y comprobá que es
   antisimétrica y que conmuta con $J$.
3. (Papel) Mostrá que un $H$ real y diagonal da $\Gamma(t) = 1$. ¿Qué grupo ortogonal real
   lo realiza?
4. (Para pensar) Tomá tres configuraciones y un $H$ con todas las entradas fuera de la
   diagonal iguales a $1$ (un triángulo). ¿Es equivalente por gauge a una matriz puramente
   imaginaria? Pista: mirá el producto $H_{01}H_{12}H_{20}$, que no cambia con las
   transformaciones de gauge.
