# 12. Los números complejos y un bit oculto

> Código: `IndivisibleStochasticMechanics/Quantum/RealDilation.lean`,
> `IndivisibleStochasticMechanics/Examples/Qubit.lean`,
> `IndivisibleStochasticMechanics/Examples/Triangle.lean`,
> `IndivisibleStochasticMechanics/Examples/FieldReversal.lean`,
> `IndivisibleStochasticMechanics/Quantum/Memory.lean`,
> `IndivisibleStochasticMechanics/Quantum/BohrMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/QubitMemory.lean` y
> `IndivisibleStochasticMechanics/Examples/TriangleMemory.lean`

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
oculto no hace falta, y que para otros, incluso reales como un triángulo de tres
configuraciones, sí.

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

## Cuándo el bit es necesario: el triángulo

El bit no siempre se puede sacar, ni siquiera para un hamiltoniano **real**. Tomá tres
configuraciones, cada una conectada con las otras dos:
$$H = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}.$$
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
ortoestocástica ([Bengtsson et al., 2005](https://arxiv.org/abs/math/0402325)), y equivale
a que no existe una matriz de Hadamard real de orden 3.

**Teorema (el triángulo necesita el bit).** Ninguna familia de matrices ortogonales reales
sobre las tres configuraciones, sea o no un grupo uniparamétrico, tiene a $\Gamma(t)$ como
matriz de cuadrados de sus entradas. En particular $H$, aunque es real, no es equivalente
por gauge a una matriz puramente imaginaria.

La segunda afirmación se demuestra desde el lado estocástico: un $H$ imaginario por gauge
haría ortoestocástica a cada $\Gamma(t)$. También se puede ver directamente. El producto
$H_{01}H_{12}H_{20} = 1$ alrededor del triángulo no cambia con las transformaciones de
gauge, y para $iS$ vale $-i\,S_{01}S_{12}S_{20}$, que es puramente imaginario. Los grafos
bipartitos, como la única arista del qubit, no tienen lazos impares, y por eso el qubit
se salva.

O sea que **un hamiltoniano real no implica una dinámica real**. Para sacar el bit no
importa si $H$ es real, sino si es equivalente por gauge a una matriz puramente
imaginaria. La construcción del bit oculto igual realiza el triángulo, sobre
$3\times\mathrm{Bool}$, que tiene dimensión 6. Si alcanzaría con dimensión 4 o 5 es una
pregunta abierta. Cada ingrediente de esta sección es conocido; hasta donde sabemos,
juntarlos como prueba de que los procesos indivisibles a veces necesitan estructura real
extra es nuestro.

## Lo que $\Gamma$ olvida: no hay ley autónoma

Antes de preguntar cuánta estructura real hace falta, conviene probar que hace falta
*alguna* estructura además de $\Gamma$. La indivisibilidad de Barandes dice que $\Gamma(t_1)$
no sirve para reiniciar el proceso en $t_1$
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)). El qubit da una versión más fuerte:
ni siquiera $\Gamma$ en todo el intervalo $[0, t_1]$, junto con la dinámica *completa*
después de $t_1$, fija $\Gamma$ de ahí en adelante.

Corré dos veces el qubit del capítulo 6. En la primera, el campo es $\sigma_x$ todo el
tiempo, así que $U(t) = e^{-it\sigma_x}$. En la segunda, el campo es $-\sigma_x$ hasta
$\pi/4$ y $\sigma_x$ después:

$$
U'(t) = \begin{cases} e^{+it\sigma_x}, & t \le \pi/4,\\
e^{-i(t-\pi/4)\sigma_x}\, e^{+i\pi\sigma_x/4}, & t \ge \pi/4. \end{cases}
$$

- **Hasta $\pi/4$ las dos corridas se ven iguales.** $e^{+it\sigma_x} = \sigma_z\,
  e^{-it\sigma_x}\,\sigma_z$, y multiplicar por la diagonal $\sigma_z$ de cualquier lado solo
  cambia signos de entradas, así que $|U'(t)|^2 = |U(t)|^2$. En $\pi/4$ las dos son la
  matriz uniforme.
- **Después de $\pi/4$ evolucionan con la misma unitaria** $W(t) = e^{-i(t-\pi/4)\sigma_x}$:
  $U(t) = W(t)\,U(\pi/4)$ y $U'(t) = W(t)\,U'(\pi/4)$.
- **En $\pi/2$ no coinciden en nada.** $U(\pi/2) = -i\sigma_x$, así que la primera corrida
  intercambió las dos configuraciones con certeza; $U'(\pi/2) = \mathbb{1}$, así que la
  segunda volvió a su configuración inicial con certeza.

La conjetura markoviana $|W(\pi/2)|^2\,\Gamma(\pi/4)$ es la matriz uniforme, que no coincide
con ninguna de las dos. ¿Dónde está la diferencia? En $U'(\pi/4) = \sigma_z\,U(\pi/4)\,
\sigma_z$, la $\sigma_z$ de la derecha cambia la fase de las configuraciones iniciales, y
nada posterior la puede ver. La $\sigma_z$ de la izquierda es un signo relativo *entre las
configuraciones en* $\pi/4$, y $W$ lo convierte en interferencia. O sea que a $\Gamma(t_1)$
le faltan las fases relativas *dentro* de cada columna de $\Theta(t_1)$.

Dicho sin referirse a ningún proceso en particular: no hay ninguna función $F$ con
$|BA|^2 = F(B, |A|^2)$ para todas las unitarias $A$, $B$ de $2\times 2$. Tomá
$A = U(\pi/4)$, $A' = U(-\pi/4)$ y $B = U(\pi/4)$: entonces $|A|^2 = |A'|^2$, pero $|BA|^2$
es el intercambio y $|BA'|^2$ es la identidad. El ejemplo es elemental; hasta donde sabemos,
este enunciado y su uso como argumento de que hace falta memoria además de $\Gamma$ son
nuestros. Cuánta memoria alcanza, como *mínimo*, es una pregunta abierta (ver el roadmap,
Stage V).

### Lo que tiene que recordar

¿Cuánta memoria alcanza, entonces? Si la dinámica posterior puede ser *cualquier* unitaria
$B$, la respuesta es exacta. Para unitarias $A$ y $A'$,

$$
|BA|^2 = |BA'|^2 \ \text{ para toda unitaria } B
\iff A' = A\,D \ \text{ con } D \text{ diagonal}, \ |D_{jj}| = 1.
$$

A la demostración le alcanza con una sola $B$: $B = A^\dagger$. Entonces $|A^\dagger A|^2 = |\mathbb{1}|^2$,
así que $M = A^\dagger A'$ cumple $|M|^2 = \mathbb{1}$ entrada por entrada. Una matriz así es
diagonal con entradas de módulo uno, y $A' = A M$.

En términos de estados: la columna $j$ de $\Theta(t_1)$ es el estado en $t_1$ de un sistema
que empezó en la configuración $j$, y su proyector es la matriz densidad de Barandes
$\rho_j = \Theta\, e_j e_j^\dagger\, \Theta^\dagger$ para esa configuración inicial precisa.
El teorema dice que la memoria necesaria, y suficiente, es exactamente la familia
$\rho_1(t_1), \dots, \rho_n(t_1)$. Contando números reales, cada $\rho_j$ es un estado puro
($2(n-1)$ números) y $\Gamma(t_1)$ ya da su diagonal ($n-1$ números). O sea que la memoria
además de $\Gamma$ son exactamente **$n-1$ fases relativas por configuración inicial**: una
fase por entrada de $\Theta$, menos una por columna, que nunca se ve.

La matemática es estándar: un estado puro queda fijado, salvo una fase, por sus
probabilidades de Born en todas las bases, que es en lo que se apoya la tomografía de
estados cuánticos. Leerlo como la memoria mínima de un proceso indivisible es nuestro.
Responde la pregunta solo cuando el futuro es arbitrario. Para un hamiltoniano *fijo*
puede alcanzar con menos, y cuánto menos es una pregunta abierta.

### Con un futuro fijo, hace falta menos

Fijemos en cambio el futuro: el campo $\sigma_x$, $U(t) = e^{-it\sigma_x}$. Escribí una
columna de $\Theta(t_1)$ como $(a_0, a_1)$. Desarrollando,

$$
|(U(t)a)_0|^2 = \cos^2 t\,|a_0|^2 + \sin^2 t\,|a_1|^2 + 2\cos t\sin t\,\mathrm{Im}(\bar a_0 a_1),
$$

y lo mismo con el signo opuesto en el último término para $|(U(t)a)_1|^2$. O sea que todo
el futuro depende de la columna solo a través de $|a_0|^2$, $|a_1|^2$ (que da
$\Gamma(t_1)$) y de $\mathrm{Im}(\bar a_0 a_1) = \tfrac12\langle\sigma_y\rangle_{\rho_j}$. En
la imagen de Bloch: $\Gamma$ ve $\langle\sigma_z\rangle$, el campo convierte $\sigma_y$ en
$\sigma_z$ y vuelta, y $\langle\sigma_x\rangle$ conmuta con el campo, así que se conserva y no
aparece nunca en ningún $\Gamma(t)$. La memoria es $\langle\sigma_y\rangle$ de cada $\rho_j$;
el signo de $\langle\sigma_x\rangle$ no hace falta. Por ejemplo, la rotación real por $\pi/4$
y la misma matriz con la segunda fila cambiada de signo dan el mismo $\Gamma(t)$ para todo
$t$ bajo $\sigma_x$, pero no están relacionadas por fases de columna, así que alguna otra
evolución las distingue. La cuenta es elemental; leerla como la memoria para una dinámica
fija es nuestro.

### La regla general: lo que el futuro puede ver

Lo mismo vale para cualquier futuro fijo. Sea $S$ el conjunto de evoluciones que pueden
actuar después de $t_1$ (para un hamiltoniano, $S = \{U(t)\}$). Cada probabilidad de
transición posterior es un valor esperado en el estado condicionado,

$$
|(U\Theta)_{ij}|^2 = \mathrm{tr}\big(U^\dagger P_i U\,\rho_j\big),
\qquad P_i = e_i e_i^\dagger,
$$

o sea, el valor esperado del proyector de configuración $P_i$ evolucionado en la imagen de
Heisenberg. Por linealidad, dos representaciones tienen el mismo futuro bajo $S$ si y solo si
cada par $\rho_j$, $\rho'_j$ coincide en todo observable del span $\mathcal O_S$ de los
$U^\dagger P_i U$. Esa es toda la memoria: la "sombra" de cada $\rho_j$ sobre $\mathcal O_S$.
Lo que queda afuera, el futuro no lo ve nunca.

Hay una fuente de direcciones invisibles fácil de reconocer: un observable $X$ que conmuta
con toda $U \in S$ y tiene diagonal nula. Entonces

$$
\mathrm{tr}\big(U^\dagger P_i U\,X\big) = \mathrm{tr}\big(P_i\,UXU^\dagger\big) =
\mathrm{tr}(P_i X) = X_{ii} = 0,
$$

así que $X$ es ortogonal a todo $\mathcal O_S$. Para el qubit, $X = \sigma_x$: conmuta con el
campo y tiene diagonal nula, que es la razón general por la que $\langle\sigma_x\rangle$ no
hacía falta. La caracterización es la linealidad de la regla de Born en la imagen de
Heisenberg; enunciarla como la memoria mínima de un proceso indivisible, y el criterio de
direcciones invisibles, son nuestros.

### La memoria del triángulo

¿Qué tan grande es $\mathcal O_S$ para el triángulo? Llamemos $J$ a la matriz de unos, así
que $H = J - 1$. Como $J^2 = 3J$, la evolución es

$$
U(t) = e^{it}\,1 + \beta(t)\,J, \qquad \beta(t) = \tfrac13\big(e^{-2it} - e^{it}\big).
$$

Entonces $(U X U^\dagger)_{ii}$ depende solo de cuatro números armados con $X$: la entrada
diagonal $X_{ii}$, la suma de la fila $r_i = \sum_k X_{ik}$, la suma de la columna
$c_i = \sum_k X_{ki}$ y el total $s = \sum_{kl} X_{kl}$. Con $z = e^{3it}$,

$$
(U X U^\dagger)_{ii} = X_{ii} + \tfrac{z-1}{3}\,r_i + \tfrac{\bar z-1}{3}\,c_i
+ \tfrac{2-z-\bar z}{9}\,s .
$$

$X$ es invisible cuando esto se anula para todo $t$ e $i$. Los instantes $t = 0$, $\pi/3$ y
$\pi/6$ ($z = 1, -1, i$) dan $X_{ii} = 0$ y $r_i = c_i = s/3$: diagonal nula y todas las
sumas de filas y columnas iguales. En tres configuraciones eso son exactamente las
combinaciones $pC + qC^{\mathsf T}$ del corrimiento cíclico $C$ ($C_{ij} = 1$ cuando
$j = i + 1 \bmod 3$) y su inverso.

**Teorema (la memoria del triángulo).** Dos representaciones de Born tienen el mismo futuro
bajo la dinámica del triángulo si y solo si, para cada configuración inicial $j$, sus
estados condicionados difieren en $pC + qC^{\mathsf T}$.

En términos hermíticos, el futuro no ve nunca dos observables: la energía
$H = C + C^{\mathsf T}$ y la **circulación** $i(C - C^{\mathsf T})$, que distingue los dos
sentidos de giro alrededor del triángulo. Los dos conmutan con $H$ y tienen diagonal nula,
como predice el criterio de arriba; la cuenta muestra que no hay nada más. Contando: cada
$\rho_j$ tiene $6$ números reales fuera de la diagonal (tres coherencias complejas); el
futuro necesita $4$ y nunca ve $2$. Para el qubit la cuenta era $1$ y $1$, y la dirección
invisible era otra vez la energía, $\sigma_x$. La cuenta es elemental; leerla como la memoria
mínima de un proceso indivisible es nuestro.

### Cualquier hamiltoniano: frecuencias de Bohr

¿"Conservado y con diagonal nula" es siempre toda la parte invisible? No, y la razón se ve
mejor en la base de energía. Escribamos $H = V\Lambda V^\dagger$ con autovalores
$\lambda_a$. Entonces

$$
U(t)\,X\,U(t)^\dagger = \sum_\omega e^{-i\omega t}\,X_\omega ,
$$

donde la **componente de Bohr** $X_\omega$ se queda con los elementos de matriz de $X$ entre
autovectores cuyas energías difieren en $\omega = \lambda_a - \lambda_b$ (en la autobase,
$(V^\dagger X_\omega V)_{ab} = (V^\dagger X V)_{ab}$ si $\lambda_a - \lambda_b = \omega$, y $0$
si no). Las funciones $e^{-i\omega t}$ con $\omega$ distintos son linealmente independientes
(el lema de Dedekind sobre caracteres), así que:

**Teorema (lo que ve el futuro de $H$).** $X$ es invisible para todo el futuro de $H$ si y
solo si cada componente de Bohr $X_\omega$ tiene diagonal nula.

La componente $\omega = 0$ es la parte conservada de $X$, que devuelve el criterio de arriba.
Pero las otras frecuencias también pueden aportar. Si $H$ es diagonal en las
configuraciones, $U(t)$ es diagonal, $\Gamma(t) = 1$ para siempre y *toda* coherencia es
invisible, se conserve o no: para $H = \mathrm{diag}(0, 1)$, $\sigma_x$ es invisible pero no
conmuta con $H$. La descomposición es la forma de calcular la imagen de Heisenberg en la base
de energía; usarla para caracterizar la memoria de un proceso indivisible es nuestro. Cuándo
coinciden las dos nociones (el triángulo es un caso) queda abierto; frecuencias de Bohr no
degeneradas con autovectores que se superponen en alguna configuración parecen la condición
natural.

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
theorem Triangle.process_Γ_two_pi_div_nine :
    process.Γ (2 * Real.pi / 9) = Matrix.of fun _ _ => (1 / 3 : ℝ)

theorem not_isOrthostochastic_uniform_three :
    ¬ IsOrthostochastic (Matrix.of fun (_ _ : Fin 3) => (1 / 3 : ℝ))

theorem Triangle.not_exists_orthogonal_realization :
    ¬ ∃ O : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ t, O t ∈ orthogonalGroup (Fin 3) ℝ) ∧
      ∀ t i j, process.Γ t i j = O t i j ^ 2
theorem Qubit.reversedProcess_spec :
    (∀ t ≤ Real.pi / 4, reversedProcess.Γ t = process.Γ t) ∧
    (∀ t ≥ Real.pi / 4, U t = U (t - Real.pi / 4) * U (Real.pi / 4) ∧
      reversedU t = U (t - Real.pi / 4) * reversedU (Real.pi / 4)) ∧
    reversedProcess.Γ (Real.pi / 2) ≠ process.Γ (Real.pi / 2)

theorem Qubit.not_exists_law :
    ¬ ∃ F : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ A ∈ unitaryGroup (Fin 2) ℂ, ∀ B ∈ unitaryGroup (Fin 2) ℂ,
        (of fun i j => ‖(B * A) i j‖ ^ 2) = F B (of fun i j => ‖A i j‖ ^ 2)
theorem not_exists_law [Nontrivial n] :
    ¬ ∃ F : Matrix n n ℂ → Matrix n n ℝ → Matrix n n ℝ,
      ∀ A ∈ unitaryGroup n ℂ, ∀ B ∈ unitaryGroup n ℂ,
        (of fun i j => ‖(B * A) i j‖ ^ 2) = F B (of fun i j => ‖A i j‖ ^ 2)

theorem forall_normSq_mul_eq_iff (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d

theorem forall_normSq_mul_eq_iff_bornDensity (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∀ j, bornDensity A (Pi.single j 1) = bornDensity A' (Pi.single j 1)
theorem Qubit.forall_normSq_U_mul_eq_iff (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ t i j, ‖(U t * A) i j‖ ^ 2 = ‖(U t * A') i j‖ ^ 2) ↔
      (∀ i j, ‖A i j‖ ^ 2 = ‖A' i j‖ ^ 2) ∧
        ∀ j, (star (A 0 j) * A 1 j).im = (star (A' 0 j) * A' 1 j).im

theorem forall_normSq_mul_eq_iff_futureObservables (S : Set (Matrix n n ℂ))
    (A A' : Matrix n n ℂ) :
    (∀ U ∈ S, ∀ i j, ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2) ↔
      ∀ j, ∀ X ∈ futureObservables S,
        (X * bornDensity A (Pi.single j 1)).trace =
          (X * bornDensity A' (Pi.single j 1)).trace

theorem trace_mul_eq_zero_of_commute (hS : S ⊆ unitaryGroup n ℂ)
    (hX : ∀ U ∈ S, Commute U X) (hd : ∀ i, X i i = 0) :
    ∀ Y ∈ futureObservables S, (Y * X).trace = 0

theorem Triangle.trace_mul_eq_zero_iff (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∃ p q : ℂ, X = p • shift + q • shiftᵀ

theorem Triangle.forall_normSq_mul_eq_iff (A A' : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ j, ∃ p q : ℂ, bornDensity A' (Pi.single j 1) - bornDensity A (Pi.single j 1) =
        p • shift + q • shiftᵀ

theorem forall_trace_mul_eq_zero_iff_bohrComponent (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∀ ω i, bohrComponent hH ω X i i = 0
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
4. (Papel) Verificá que la $\Gamma(t)$ del triángulo es doblemente estocástica y que vuelve
   a la identidad en $t = 2\pi/3$.
5. (Para pensar) ¿Un cuadrado de cuatro configuraciones ($H_{ij} = 1$ entre vecinos del
   ciclo $0\to1\to2\to3\to0$) necesita el bit oculto? Pista: ¿el cuadrado es bipartito?
6. (Papel) Comprobá que $e^{+it\sigma_x} = \sigma_z\, e^{-it\sigma_x}\,\sigma_z$, y que
   $|DMD'|^2 = |M|^2$ entrada por entrada para cualquier par de unitarias diagonales $D$, $D'$.
   Después comprobá que $|W D M|^2$ y $|W M|^2$ pueden diferir, pero $|W M D'|^2 = |W M|^2$
   siempre.
7. (Papel) Mostrá que una unitaria $M$ con $|M_{ij}|^2 = \delta_{ij}$ es diagonal. Después
   contá: ¿cuántos números reales deja sin determinar $\Gamma(t_1)$ para $n = 3$?
8. (Papel) Para el qubit bajo $\sigma_x$, calculá $U(t)^\dagger \sigma_z U(t)$ y comprobá que
   $\mathcal O_S$ está generado por $1$, $\sigma_z$ y $\sigma_y$. ¿Qué observable falta?
9. (Papel) Comprobá que $C$ conmuta con $J$, que $C^2 = C^{\mathsf T}$ y que
   $i(C - C^{\mathsf T})$ es hermítica. En el estado $\psi = (1, \omega, \omega^2)/\sqrt3$ con
   $\omega = e^{2\pi i/3}$, calculá $\Gamma$ en todo instante y la circulación: ¿qué tienen
   en común el futuro de $\psi$ y el de $\bar\psi$?
