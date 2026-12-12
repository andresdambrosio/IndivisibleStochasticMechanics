# 12. Los números complejos y un bit oculto

> Código: `IndivisibleStochasticMechanics/Quantum/RealDilation.lean`,
> `IndivisibleStochasticMechanics/Examples/Qubit.lean` y
> `IndivisibleStochasticMechanics/Examples/Triangle.lean`

## La idea física

En todos los capítulos anteriores la representación de Born $\Theta(t)$ fue una matriz
**compleja**. Pero en la mecánica estocástica indivisible el contenido físico son las
probabilidades de transición $\Gamma_{ij}(t)$, que son números reales. ¿Hacen falta de
verdad los números complejos?

Para un único instante, no. La dilatación del capítulo 8 tiene columnas reales
$\sqrt{\Gamma_{ij}}$, así que toda matriz estocástica es el marginal de una matriz
ortogonal *real*. La pregunta es sobre familias enteras. Un proceso hamiltoniano
$\Gamma(t) = |e^{-itH}|^2$ viene de un **grupo uniparamétrico**: una familia $U(t)$ con
$U(0) = \mathbb 1$ y $U(s+t) = U(s)\,U(t)$ (capítulo 5). Queremos una descripción real que
conserve esa estructura.

La respuesta clásica es que se puede cambiar $\mathbb{C}$ por **un bit extra**.
Stueckelberg mostró que la teoría cuántica se puede escribir en un espacio de Hilbert
*real* del doble de dimensión, siempre que tenga un operador $J$ con $J^2 = -1$
(E. C. G. Stueckelberg, Helv. Phys. Acta 33, 727 (1960); ver también
[Myrheim, 1999](https://arxiv.org/abs/quant-ph/9905037)). Barandes usa la misma
construcción para los procesos indivisibles
([Barandes, 2025, §4.2](https://arxiv.org/abs/2507.21192)), y sostiene que ese $J$ *es*
$\mathbb{C}$ disfrazado ([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)).

El capítulo tiene cuatro pasos:

1. **La realificación**, el diccionario que escribe una matriz compleja como una real del
   doble de tamaño.
2. **El bit oculto**: todo proceso hamiltoniano es el marginal de un grupo ortogonal real,
   y la estructura extra que necesita es exactamente $\mathbb C$.
3. **Cuándo no hace falta el bit**: para algunos hamiltonianos, entre ellos el qubit del
   capítulo 6, alcanza con una rotación real de las propias configuraciones.
4. **Cuándo el bit es necesario**: para otros, incluso *reales* como un triángulo de tres
   configuraciones, no alcanza.

## Dos palabras que vamos a necesitar

El capítulo 5 llamó **unistocástica** a una matriz estocástica con $\Gamma_{ij} = |U_{ij}|^2$
para alguna unitaria $U$. La versión real es:

**Definición (ortoestocástica).** $\Gamma$ es ortoestocástica si $\Gamma_{ij} = O_{ij}^2$
para alguna matriz real **ortogonal** $O$ ($O^{\mathsf T} O = \mathbb 1$).

Toda matriz ortogonal es unitaria, así que toda matriz ortoestocástica es unistocástica. La
pregunta de este capítulo es cuándo vale la recíproca, no para una matriz sino para toda
una familia $\Gamma(t)$.

## Realificación

Escribí una matriz compleja como $U = A + iB$, con $A$ y $B$ reales. Su
**realificación** es la matriz real
$$\mathrm{realify}(U) = \begin{pmatrix} A & -B \\ B & A \end{pmatrix}$$
sobre las configuraciones $n \times \{\text{re}, \text{im}\}$. En Lean la etiqueta extra es
un `Bool`: `false` para la parte real y `true` para la imaginaria. El bit extra registra si
una amplitud se guarda como parte real o como parte imaginaria.

¿De dónde sale la fórmula? Un vector complejo $v = x + iy$ se guarda como el par $(x, y)$.
Entonces $Uv = (Ax - By) + i(Bx + Ay)$, que es la matriz de bloques de arriba actuando
sobre $(x, y)$. O sea que la realificación convierte $Uv$ en una multiplicación de
matrices reales común. Respeta sumas y productos, y manda
$U^\dagger = A^{\mathsf T} - iB^{\mathsf T}$ a la traspuesta:
$$\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V), \qquad
\mathrm{realify}(U^\dagger) = \mathrm{realify}(U)^{\mathsf T}.$$
Salen dos consecuencias:

- una matriz unitaria se vuelve una matriz real **ortogonal**;
- como la realificación es continua, conmuta con la exponencial:
  $\mathrm{realify}(e^{X}) = e^{\mathrm{realify}(X)}$.

Además, $|U_{ij}|^2 = A_{ij}^2 + B_{ij}^2$ es exactamente la suma, sobre el bit oculto, de
los cuadrados de las entradas de $\mathrm{realify}(U)$ en la columna $(j, b)$,
**cualquiera sea $b$**. Para $b = \text{re}$ esa columna es $(A_{\cdot j}, B_{\cdot j})$;
para $b = \text{im}$ es $(-B_{\cdot j}, A_{\cdot j})$.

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
$$J = \mathrm{realify}(i\cdot \mathbb 1), \qquad J^2 = -\mathbb 1, \qquad J^{\mathsf T} = -J,$$
que en cada bloque es la rotación de un cuarto de vuelta
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$: es "multiplicar por $i$" escrito en
componentes reales. También demostramos la recíproca: **una matriz real sobre
$n\times\mathrm{Bool}$ conmuta con $J$ si y solo si es la realificación de una matriz
compleja.** O sea que la descripción real con un bit oculto es la descripción compleja
escrita en componentes. Ese es el argumento de Barandes
([Barandes, 2026, §2](https://arxiv.org/abs/2602.01043)): un operador $J$ con
$J^2 = -\mathbb 1$ que conmuta con toda la dinámica es $\mathbb{C}$ con otro nombre.

## Cuándo no hace falta el bit oculto

A veces el bit sobra. Para decir cuándo, acordate de la **libertad de gauge** del
ejercicio 2 del capítulo 5: multiplicar las configuraciones por fases no cambia ningún
$|U_{ij}|^2$. Sobre un hamiltoniano, las fases $d_i$ ($|d_i| = 1$) actúan como
$H_{ij} \mapsto \bar d_i H_{ij} d_j$, y $e^{-itH}$ pasa a $D^\dagger e^{-itH} D$ con
$D = \operatorname{diag}(d)$, que tiene los mismos módulos al cuadrado.

Supongamos que $H$ es **equivalente por gauge a una matriz puramente imaginaria**: hay
fases $d_i$ y una matriz real $S$ con
$$H_{ij} = \bar d_i\,(i S_{ij})\,d_j .$$
Entonces $-itH = D^\dagger (tS) D$, así que $e^{-itH} = D^\dagger e^{tS} D$, y las fases
desaparecen de los módulos al cuadrado:

**Teorema (sin bit oculto).** Con esa hipótesis, $\Gamma_{ij}(t) = (e^{tS})_{ij}^2$, y
$e^{tS}$ es un grupo uniparamétrico ortogonal real sobre las propias configuraciones. La
hermiticidad obliga a que $S^{\mathsf T} = -S$.

En particular cada $\Gamma(t)$ es ortoestocástica, y las matrices ortogonales forman un
grupo.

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

## Cuándo el bit es necesario: el triángulo

El bit no siempre se puede sacar, ni siquiera para un hamiltoniano **real**. Tomá tres
configuraciones, cada una conectada con las otras dos:
$$H = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}.$$
Ayuda pensar a $H$ como un **grafo**: las configuraciones son vértices, y hay una arista
entre $i$ y $j$ cuando $H_{ij} \ne 0$. Acá el grafo es un triángulo. La evolución
$e^{-itH}$, con $H$ la matriz de adyacencia de un grafo, se llama *caminata cuántica en
tiempo continuo* sobre ese grafo.

$H$ tiene autovalor $2$ en $(1,1,1)$ y $-1$ en el plano ortogonal, y al diagonalizarlo
sale

**Teorema (el triángulo).**
$$\Gamma_{ii}(t) = \frac{5 + 4\cos 3t}{9}, \qquad
\Gamma_{ij}(t) = \frac{2 - 2\cos 3t}{9}\quad (i\neq j).$$

En $t = 2\pi/9$ vale $\cos 3t = -\tfrac12$, así que **todas** las entradas valen
$\tfrac13$: en ese instante el sistema se olvidó por completo de dónde empezó. Se sabe que
las caminatas cuánticas en el grafo completo $K_3$ se mezclan uniformemente así
([Ahmadi et al., 2003](https://arxiv.org/abs/quant-ph/0209106)).

Supongamos ahora que una matriz ortogonal real $O$ de $3\times 3$ tuviera
$O_{ij}^2 = \tfrac13$ para todos los $i, j$. Sus dos primeras filas son ortogonales, así
que $O_{00}O_{10} + O_{01}O_{11} + O_{02}O_{12} = 0$. Pero cada término vale $\pm\tfrac13$,
y una suma de tres números $\pm\tfrac13$ nunca da cero. Entonces la matriz uniforme **no es
ortoestocástica**. Es el ejemplo clásico de una matriz unistocástica que no es
ortoestocástica ([Bengtsson et al., 2005](https://arxiv.org/abs/math/0402325)). Equivale a
que no existe una *matriz de Hadamard* real de orden 3, es decir, ninguna matriz de
$3\times 3$ con entradas $\pm 1$ y filas ortogonales.

**Teorema (el triángulo necesita el bit).** Ninguna familia de matrices ortogonales reales
sobre las tres configuraciones, sea o no un grupo uniparamétrico, tiene a $\Gamma(t)$ como
matriz de cuadrados de sus entradas. En particular $H$, aunque es real, no es equivalente
por gauge a una matriz puramente imaginaria.

La segunda afirmación se demuestra desde el lado estocástico: un $H$ imaginario por gauge
haría ortoestocástica a cada $\Gamma(t)$. También se puede ver directamente. El producto
$H_{01}H_{12}H_{20} = 1$ alrededor del triángulo no cambia con las transformaciones de
gauge (cada $d_i$ aparece una vez conjugado y una vez sin conjugar), y para $iS$ vale
$-i\,S_{01}S_{12}S_{20}$, que es puramente imaginario. Un grafo es *bipartito* cuando sus
vértices se separan en dos grupos y toda arista va de un grupo al otro; los grafos
bipartitos, como la única arista del qubit, no tienen lazos de longitud impar, y por eso el
qubit se salva.

O sea que **un hamiltoniano real no implica una dinámica real**. Para sacar el bit no
importa si $H$ es real, sino si es equivalente por gauge a una matriz puramente
imaginaria. La construcción del bit oculto igual realiza el triángulo, sobre
$3\times\mathrm{Bool}$, que tiene dimensión 6. Si alcanzaría con dimensión 4 o 5 es una
pregunta abierta. Cada ingrediente de esta sección es conocido; hasta donde sabemos,
juntarlos como prueba de que los procesos indivisibles a veces necesitan estructura real
extra es nuestro.

El capítulo siguiente hace la pregunta complementaria: no cuánta estructura *real*
necesita un proceso, sino cuánto tiene que *recordar* además de $\Gamma$.

## En Lean

La realificación es un homomorfismo de anillos (`→+*`), que empaqueta "respeta sumas y
productos":

```lean
def realify : Matrix n n ℂ →+* Matrix (n × Bool) (n × Bool) ℝ

theorem realify_mem_orthogonalGroup (hU : U ∈ unitaryGroup n ℂ) :
    realify U ∈ orthogonalGroup (n × Bool) ℝ
```

El paso clave para la exponencial es `NormedSpace.map_exp` de Mathlib: todo homomorfismo
de anillos continuo conmuta con la exponencial. Las matrices no tienen una norma canónica en
Mathlib, así que elegimos la norma de operador localmente (`open scoped Norms.Operator`)
para ese único paso. Con eso, el teorema del bit oculto y la recíproca sobre $J$
(`complexStructure` en el código) quedan así:

```lean
theorem ofHamiltonian_Γ_eq_sum_sq_exp_realGenerator (hH : H.IsHermitian)
    (t : ℝ) (i j : n) (b : Bool) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j =
      ∑ a, exp (t • realGenerator H) (i, a) (j, b) ^ 2

theorem commute_complexStructure_iff (M : Matrix (n × Bool) (n × Bool) ℝ) :
    Commute M complexStructure ↔ ∃ U : Matrix n n ℂ, realify U = M
```

El criterio de gauge toma las fases `d` y la matriz real `S` como hipótesis, y el qubit es
su primer ejemplo (`rotGen` es la matriz $S$ de arriba):

```lean
theorem ofHamiltonian_Γ_eq_sq_exp_of_gauge (hH : H.IsHermitian)
    (hd : ∀ i, ‖d i‖ = 1) (hS : ∀ i j, H i j = star (d i) * (I * S i j) * d j)
    (t : ℝ) (i j : n) :
    (GenStochasticProcess.ofHamiltonian H hH).Γ t i j = exp (t • S) i j ^ 2

theorem Qubit.process_Γ_eq_sq_exp (t : ℝ) (i j : Fin 2) :
    process.Γ t i j = NormedSpace.exp (t • rotGen) i j ^ 2
```

Para el triángulo: la mezcla uniforme, que la matriz uniforme no es ortoestocástica, y la
conclusión. Fijate que el último enunciado cuantifica sobre *cualquier* familia `O t`, no
solo sobre grupos:

```lean
theorem Triangle.process_Γ_two_pi_div_nine :
    process.Γ (2 * Real.pi / 9) = Matrix.of fun _ _ => (1 / 3 : ℝ)

theorem not_isOrthostochastic_uniform_three :
    ¬ IsOrthostochastic (Matrix.of fun (_ _ : Fin 3) => (1 / 3 : ℝ))

theorem Triangle.not_exists_orthogonal_realization :
    ¬ ∃ O : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ t, O t ∈ orthogonalGroup (Fin 3) ℝ) ∧
      ∀ t i j, process.Γ t i j = O t i j ^ 2
```

## Ejercicios

1. (Papel) Verificá que $\mathrm{realify}(UV) = \mathrm{realify}(U)\,\mathrm{realify}(V)$
   para matrices de $1\times 1$, o sea, para números complejos.
2. (Papel) Calculá $\mathcal{A} = \mathrm{realify}(-i\sigma_x)$ y verificá que es
   antisimétrica y conmuta con $J$.
3. (Papel) Mostrá que un $H$ real diagonal da $\Gamma(t) = \mathbb 1$. ¿Qué grupo ortogonal
   real lo realiza?
4. (Papel) Verificá que la $\Gamma(t)$ del triángulo es doblemente estocástica, y que vuelve
   a la identidad en $t = 2\pi/3$.
5. (Para pensar) ¿Un cuadrado de cuatro configuraciones ($H_{ij} = 1$ para los vecinos del
   ciclo $0\to1\to2\to3\to0$) necesita el bit oculto? Pista: ¿el cuadrado es bipartito?
6. (Papel) Mostrá que el producto alrededor del lazo $H_{01}H_{12}H_{20}$ es invariante de
   gauge, y que para un $H$ hermítico de $2\times 2$ la fase de $H_{01}$ siempre se puede
   llevar a $i$ con un gauge.
