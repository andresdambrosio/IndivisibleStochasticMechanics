# 12. Los números complejos y un bit oculto

> Código: `IndivisibleStochasticMechanics/Quantum/RealDilation.lean`,
> `IndivisibleStochasticMechanics/Examples/Qubit.lean`,
> `IndivisibleStochasticMechanics/Examples/Triangle.lean`,
> `IndivisibleStochasticMechanics/Quantum/Identifiability.lean`,
> `IndivisibleStochasticMechanics/Quantum/IdentifiabilityLevels.lean` y
> `IndivisibleStochasticMechanics/Examples/RulerQutrit.lean`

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


## Lo que $\Gamma(t)$ dice sobre $H$

La libertad de gauge plantea la pregunta recíproca. El contenido físico de un proceso
hamiltoniano es la familia $\Gamma(t)_{ij} = |U(t)_{ij}|^2$. ¿Cuánto de $H$ fija esa familia?
Hay tres operaciones que nunca la cambian:

* un **gauge** $H \mapsto DHD^\dagger$, con $D$ una matriz diagonal de fases;
* un **corrimiento de energía** $H \mapsto H + c\,\mathbb 1$, que multiplica $U(t)$ por la
  fase global $e^{-ict}$;
* **invertir el tiempo y la energía**, $H \mapsto -\bar H$: como $e^{it\bar H}$ es la
  conjugada compleja, entrada por entrada, de $e^{-itH}$, los módulos no cambian. (La
  conjugación sola, $H\mapsto \bar H$, no es una simetría: recorre $\Gamma$ hacia atrás,
  $\Gamma(t)\mapsto\Gamma(-t)$.)

¿Son todas? Para ver qué recuerda $\Gamma(t)$, diagonalicemos $H = V\Lambda V^\dagger$, con
autovalores $\lambda_a$ y autovectores ortonormales las columnas de $V$, de modo que
$U(t) = V\,\mathrm{diag}(e^{-it\lambda_a})\,V^\dagger$, y desarrollemos:

$$
|U(t)_{ij}|^2 = \sum_{a,b} w^{ab}_i\,\overline{w^{ab}_j}\; e^{-it(\lambda_a - \lambda_b)},
\qquad w^{ab}_i = V_{ia}\overline{V_{ib}} .
$$

Las diferencias $\lambda_a - \lambda_b$ son las **frecuencias de Bohr** de $H$. Las
funciones $e^{-i\omega t}$ con $\omega$ distintos son linealmente independientes: una
combinación finita que se anula en todo $t$ tiene todos los coeficientes nulos (lema de
Dedekind sobre caracteres; el capítulo 13 lo vuelve a usar). Así que $\Gamma(t)$ fija el
coeficiente total de cada frecuencia. Si las frecuencias de Bohr son **no degeneradas**
(pares distintos $a\neq b$ dan diferencias distintas), la frecuencia $\lambda_a - \lambda_b$
viene de un único par $(a, b)$, y $\Gamma$ fija la matriz $w^{ab}(w^{ab})^\dagger$, es decir,
el vector $w^{ab}$ salvo una fase. Supongamos ahora que ninguna entrada de $V$ se anula y que
hay al menos tres configuraciones. Comparar $|w^{ab}_i|^2 = |V_{ia}|^2|V_{ib}|^2$ para tres
autovectores distintos da los módulos $|V_{ia}|$. Comparar las fases de $w^{ab}_i$ para
distintos $i$ da después $V$ salvo una fase por fila y una fase por columna. Una fase por
columna es una fase por autovector, que no cambia $H$. Una fase por fila es exactamente un
gauge. Así que:

**Teorema (lo que fija $\Gamma$).** Sea $H$ con frecuencias de Bohr no degeneradas y
autovectores sin entradas nulas, en al menos tres configuraciones. Si $H'$ tiene los niveles
de energía de $H$ corridos en $c$, entonces $H'$ tiene la misma $\Gamma(t)$ que $H$ en todo
instante si y solo si $H' = DHD^\dagger + c\,\mathbb 1$. Si $H'$ tiene los niveles de $H$
reflejados ($\lambda' = c - \lambda$), la condición es $H' = c\,\mathbb 1 - D\bar H D^\dagger$.

La hipótesis sobre los niveles sirve para saber a qué par de autovectores pertenece cada
frecuencia. ¿Podemos sacarla? Las frecuencias mismas se leen de $\Gamma(t)$. Mirá una entrada
diagonal: el coeficiente de $\lambda_a - \lambda_b$ en $\Gamma_{ii}(t)$ es
$|w^{ab}_i|^2 = |V_{ia}|^2|V_{ib}|^2$, que no es cero si $V$ no tiene entradas nulas. Así que
toda frecuencia de Bohr de $H$ es frecuencia de Bohr de cualquier $H'$ con la misma $\Gamma$.
Contar termina el trabajo. $H$ tiene $n(n-1)$ frecuencias no nulas distintas, una por cada
par ordenado $a \neq b$, y $H'$ tiene a lo sumo $n(n-1)$ pares ordenados. Entonces las
frecuencias no nulas de $H'$ son exactamente las de $H$, y los niveles de $H'$ son distintos.

Lo que queda es una pregunta sobre números: ¿las diferencias de un conjunto de niveles fijan
el conjunto, salvo un corrimiento y una reflexión? Es el *problema del turnpike*: recuperar
puntos de una recta a partir de sus distancias. La respuesta es "no siempre". Las reglas
$\{0, 1, 4, 10, 12, 17\}$ y $\{0, 1, 8, 11, 13, 17\}$ tienen las mismas quince diferencias,
todas distintas. Un conjunto con todas sus diferencias distintas es una **regla de Golomb**.
S. Piccard afirmó en 1939 que dos reglas de Golomb con las mismas diferencias son siempre
congruentes. G. S. Bloom encontró el par de arriba como contraejemplo (J. Combin. Theory A 22,
378 (1977)), y A. Bekir y S. W. Golomb mostraron que es el único
([IEEE Trans. Inf. Theory 53, 2864 (2007)](https://doi.org/10.1109/TIT.2007.899468)).

Probamos un caso particular elemental, que alcanza para un $H$ genérico. Llamemos
**triángulo** a tres pares ordenados que dan la vuelta $a \to b \to c \to a$; sus diferencias
siempre suman cero, $(\lambda_a - \lambda_b) + (\lambda_b - \lambda_c) + (\lambda_c -
\lambda_a) = 0$. Supongamos que las diferencias son distintas y que tres de ellas suman cero
*solo* alrededor de un triángulo. Fijemos un nivel $a_0$ de $H'$. Cada diferencia
$\lambda'_b - \lambda'_{a_0}$ es una diferencia $\lambda_x - \lambda_y$ de $H$, y las tres
diferencias $\lambda'_b - \lambda'_{a_0}$, $\lambda'_{a_0} - \lambda'_c$,
$\lambda'_c - \lambda'_b$ suman cero. Entonces sus pares en $H$ forman un triángulo. Eso obliga
a los pares de $b$ y de $c$ a compartir el primer nivel o el segundo. Con tres niveles o más,
entonces o todos comparten el primero (los niveles de $H'$ son los de $H$ reflejados) o todos
comparten el segundo (corridos). Las reglas de Bloom no cumplen la condición del triángulo:
$1 + 1 - 2 = 0$, con $1 = 1 - 0$ y $2 = 12 - 10$, usa un par dos veces y no da la vuelta a
ningún triángulo. La condición vale siempre que los niveles formen un conjunto $B_3$ (todas
las sumas de tres niveles distintas salvo el orden), así que falla solo en una cantidad finita
de hiperplanos.

**Teorema ($\Gamma$ fija $H$, niveles incluidos).** Sea $H$ con autovectores sin entradas
nulas, en al menos tres configuraciones, y con niveles cuyas diferencias son distintas y
suman cero de a tres solo alrededor de triángulos. Entonces un $H'$ hermítico tiene la misma
$\Gamma(t)$ que $H$ en todo instante si y solo si $H' = DHD^\dagger + c\,\mathbb 1$ o
$H' = c\,\mathbb 1 - D\bar H D^\dagger$.

Por ejemplo, los niveles $0, 1, 4$ (la regla de Golomb de tres marcas) con los autovectores de
la reflexión $\mathbb 1 - \tfrac23 J$, donde $J$ es la matriz de unos, cumplen todas las
hipótesis. Queda abierto si $\Gamma(t)$ distingue también las dos reglas de Bloom, a través de
los coeficientes $w^{ab}$ de los autovectores. También queda abierto el teorema completo de
Piccard–Bekir–Golomb en Lean.

Esto también responde en parte cuándo se puede quitar el bit oculto. Para $S$ real
antisimétrica, $iS$ es hermítica y $\Gamma_{iS}(t) = |e^{tS}|^2$. Así que si un $H$ genérico
da $\Gamma(t) = |e^{tS}|^2$ en todo instante, y sus niveles son los de $iS$ salvo un
corrimiento (o una reflexión, que es lo mismo, porque el espectro de $iS$ es simétrico),
entonces $H = D^\dagger (iS)D + c\,\mathbb 1$: $H$ es gauge-imaginario salvo una constante.

Que las fases de gauge desaparecen de las probabilidades de transición es estándar en la
teoría de caminatas cuánticas quirales
([Zimborás et al., 2013](https://arxiv.org/abs/1208.4049)), y recuperar un hamiltoniano a
partir de la dinámica medida es un problema inverso clásico
([Le Bris et al., 2007](https://doi.org/10.1051/cocv:2007013); [Burgarth y Yuasa, 2012](https://arxiv.org/abs/1104.0583)). Hasta
donde sabemos, el enunciado para las probabilidades de transición de un proceso indivisible,
sus condiciones y su prueba son nuestros. El paso de las frecuencias a los niveles es un caso
particular elemental del teorema de Piccard, citado arriba; su prueba acá es nuestra.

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

Lo que fija $\Gamma(t)$, para cualquier descomposición $H = V\,\mathrm{diag}(\lambda)\,V^\dagger$ con
$V$ unitaria (la de Mathlib es `eq_eigenvectorUnitary_mul_diagonal_mul_star`); el caso
reflejado es `forall_normSq_hamiltonianEvolution_eq_iff_of_reflect`:

```lean
theorem forall_normSq_hamiltonianEvolution_eq_iff
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hV' : V' ∈ unitaryGroup n ℂ) (hH' : H' = V' * diagonal (fun a => (l' a : ℂ)) * star V')
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (hsupp : ∀ i a, V i a ≠ 0) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀)
    (hs : ∀ a, l' (s a) = l a + c) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1
```

Sin los niveles, con $H'$ cualquier matriz hermítica (`htri` es la condición del triángulo):

```lean
theorem forall_normSq_hamiltonianEvolution_eq_iff_of_generic_levels
    (hV : V ∈ unitaryGroup n ℂ) (hH : H = V * diagonal (fun a => (l a : ℂ)) * star V)
    (hH' : H'.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b → l a - l b = l c - l d → a = c ∧ b = d)
    (htri : ∀ a b c d e f, a ≠ b → c ≠ d → e ≠ f →
      l a - l b + (l c - l d) + (l e - l f) = 0 →
        (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a))
    (hsupp : ∀ i a, V i a ≠ 0) (hab : a₀ ≠ b₀) (hac : a₀ ≠ c₀) (hbc : b₀ ≠ c₀) :
    (∀ t i j, ‖hamiltonianEvolution H t i j‖ ^ 2 = ‖hamiltonianEvolution H' t i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∃ c : ℝ,
        H' = diagonal d * H * star (diagonal d) + (c : ℂ) • 1 ∨
        H' = (c : ℂ) • 1 - diagonal d * H.map (starRingEnd ℂ) * star (diagonal d)
```

Para los niveles $0, 1, 4$ las dos condiciones se verifican con `decide` sobre los enteros, en
las $3^4$ y $3^6$ elecciones de índices (`RulerQutrit.levels_gap`,
`RulerQutrit.levels_triangle`).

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
7. (Papel) Para un $H$ hermítico de $2\times 2$, calculá $\Gamma_{00}(t)$ (fórmula de Rabi) y
   verificá que fija $|H_{01}|$ y $|H_{00} - H_{11}|$. ¿Qué tres simetrías explican todo lo
   demás?
8. (Papel) Verificá que $\{0,1,4,10,12,17\}$ y $\{0,1,8,11,13,17\}$ tienen las mismas
   diferencias, y que ninguno es un corrimiento ni un reflejo del otro.
9. (Papel) Además de $1 + 1 - 2$, encontrá otra terna de diferencias de
   $\{0,1,4,10,12,17\}$ que sume cero sin dar la vuelta a un triángulo. ¿Por qué eso nunca
   pasa con $\{0, 1, 4\}$?
