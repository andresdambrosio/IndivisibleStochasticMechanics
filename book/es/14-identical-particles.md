# 14. Partículas idénticas

> Código: `IndivisibleStochasticMechanics/Quantum/IdenticalParticles.lean` y
> `IndivisibleStochasticMechanics/Quantum/ExchangeSymmetry.lean`

## La idea física

Las partículas reales de una misma especie no se pueden distinguir: dos electrones no
tienen etiquetas. En la mecánica cuántica de manual esto es un postulado sobre el vector de
estado: tiene que ser simétrico (bosones) o antisimétrico (fermiones) ante el intercambio
de las partículas.

En el marco de Barandes un sistema no es más que sus configuraciones y sus probabilidades
de transición, así que la pregunta natural es otra: **¿cuál es el espacio de
configuraciones de dos partículas idénticas?** Si se pueden distinguir, una configuración
es un par ordenado $(i, j)$: la partícula 1 en $i$, la partícula 2 en $j$. Si son
**idénticas**, no hay un hecho sobre cuál está dónde, y una configuración es un par *no
ordenado* $\{i, j\}$. Esta visión de las partículas idénticas desde el espacio de
configuraciones es de Leinaas y Myrheim
([Leinaas y Myrheim, 1977](https://doi.org/10.1007/BF02727953)). Este capítulo muestra que
da procesos estocásticos generalizados honestos, primero para dos partículas y después
para $N$.

Todo acá es de dimensión finita: las partículas saltan sobre un conjunto finito de sitios
$n$, y cada partícula sola evoluciona con una unitaria $U$ de $n\times n$, como en el
capítulo 5.

## Dos herramientas: permanente y determinante

Para una matriz $A$ de $N\times N$, el **determinante** y el **permanente** son la misma
suma sobre las permutaciones $\sigma$ de $\{1, \dots, N\}$, con y sin signos:
$$\det A = \sum_\sigma \operatorname{sgn}\sigma \prod_{k} A_{k\,\sigma(k)}, \qquad
\operatorname{perm} A = \sum_\sigma \prod_{k} A_{k\,\sigma(k)} .$$
Para matrices de $2\times 2$, $\det A = A_{11}A_{22} - A_{12}A_{21}$ y
$\operatorname{perm} A = A_{11}A_{22} + A_{12}A_{21}$. Un determinante con dos filas
iguales se anula; un permanente no.

Dada una matriz $U$, una lista de filas $r$ y una lista de columnas $c$, escribimos
$U[r, c]$ para el **menor** con esas filas y columnas.

## Dos partículas

- **Bosones:** una configuración es cualquier par no ordenado, incluido $\{i, i\}$ (las
  dos en el mismo sitio).
- **Fermiones:** solo pares de sitios *distintos*.

La mecánica cuántica de manual da la amplitud de dos partículas de $\{k, l\}$ a
$\{i, j\}$ como el producto simetrizado o antisimetrizado de las amplitudes de una
partícula,

$$U_{ik}U_{jl} + U_{il}U_{jk} \quad\text{(bosones, un permanente)},\qquad
U_{ik}U_{jl} - U_{il}U_{jk} \quad\text{(fermiones, un determinante)}.$$

Los dos términos son las dos maneras en que las partículas pueden llegar: "la que está en
$k$ va a $i$ y la que está en $l$ va a $j$", o cruzadas. Para partículas idénticas las dos
historias no se pueden distinguir, así que sus amplitudes se suman (o se restan), e
interfieren.

Para fermiones con $i = j$ el determinante se anula: dos fermiones nunca están en el mismo
sitio. Es la **exclusión de Pauli**, y es por eso que el espacio de configuraciones
fermiónico puede dejar afuera la diagonal. Tomamos el módulo al cuadrado como probabilidad
de transición (para bosones, dividido por $2$ por cada par doblemente ocupado, para
compensar el doble conteo del vector simetrizado).

**Teorema.** *Para cualquier unitaria $U$, estas probabilidades de transición forman una
matriz estocástica.*

*Demostración.* Desarrollá el cuadrado y usá que las columnas de $U$ son ortonormales,
$\sum_i \overline{U_{ik}}U_{il} = \delta_{kl}$:

$$\sum_{i,j} \big|U_{ik}U_{jl} \pm U_{il}U_{jk}\big|^2 = 2 \pm 2\,\delta_{kl}.$$

Cada par no ordenado $\{i, j\}$ con $i \ne j$ aparece dos veces en la suma sobre pares
ordenados. Para fermiones ($k \ne l$) la suma sobre pares no ordenados es entonces
$2/2 = 1$. Para bosones, los factores $1/2$ de los pares doblemente ocupados hacen que la
cuenta también dé $1$. $\blacksquare$

Con $U(0) = \mathbb 1$ estas matrices empiezan en la identidad, así que una familia unitaria
de una partícula da un proceso estocástico generalizado de dos bosones y otro de dos
fermiones. **La indistinguibilidad no es un postulado extra encima del cuadro estocástico;
es una elección del espacio de configuraciones.**

Las fórmulas son mecánica cuántica de manual restringida a dos partículas. La lectura
estocástica y la formalización son nuestras.

## $N$ fermiones

Lo mismo funciona para cualquier número de fermiones. Una configuración es un conjunto $S$
de $N$ sitios ocupados, y la amplitud de $T$ a $S$ es el **determinante de Slater**
$\det U[S, T]$ del menor de $N \times N$. Su módulo al cuadrado vuelve a ser una matriz
estocástica, así que $N$ fermiones que se mueven con una familia unitaria de una partícula
forman un proceso estocástico generalizado.

*Demostración.* Sumá sobre tuplas *ordenadas* $r$ de filas en lugar de conjuntos. Al
desarrollar los dos determinantes en permutaciones y sumar sobre $r$, todo se factoriza en
productos internos de columnas de $U$:

$$\sum_{r} \big|\det U[r, T]\big|^2 = \sum_{\sigma,\tau} \operatorname{sgn}\sigma\,
\operatorname{sgn}\tau \prod_{i} \delta_{\sigma(i)\tau(i)} = N!.$$

Solo sobrevive $\sigma = \tau$ al producto de deltas, y hay $N!$ de esos, cada uno con
signo $(\operatorname{sgn}\sigma)^2 = 1$. Las tuplas con un sitio repetido dan
determinante cero (Pauli otra vez), y cada conjunto $S$ aparece como $N!$ tuplas ordenadas,
todas con el mismo $|\det|^2$. Dividiendo por $N!$ queda
$\sum_S |\det U[S, T]|^2 = 1$. $\blacksquare$

Esta demostración evita la fórmula de Cauchy–Binet, que Mathlib no tiene.

## $N$ bosones

Para bosones una configuración es una tupla de sitios salvo reordenamiento, o sea, un
**multiconjunto**: registra cuántas partículas hay en cada sitio (los *números de
ocupación*), no cuál es cuál. La amplitud es el **permanente** del menor, y la
probabilidad es

$$P(q \leftarrow p) = \frac{|\operatorname{perm} U[q, p]|^2}{|\mathrm{Stab}\,q|\;|\mathrm{Stab}\,p|},$$

donde $|\mathrm{Stab}\,q|$ es la cantidad de permutaciones que dejan fija la tupla $q$: el
producto de los factoriales de los números de ocupación. Para dos bosones es el factor
$1/2$ de un par doblemente ocupado. Esta matriz también es estocástica, lo que da el
proceso de $N$ bosones.

*Demostración.* El mismo desarrollo da, sobre tuplas ordenadas,
$\sum_r |\operatorname{perm} U[r, p]|^2 = N!\,|\mathrm{Stab}\,p|$: ahora los sitios
repetidos no se cancelan, y la suma cuenta los pares de permutaciones que coinciden sobre
$p$. Cada configuración $q$ aparece como $N!/|\mathrm{Stab}\,q|$ tuplas ordenadas (es el
teorema de órbita y estabilizador: la órbita de $q$ bajo las $N!$ permutaciones tiene
$N!/|\mathrm{Stab}\,q|$ elementos), y dividiendo queda $\sum_q P(q \leftarrow p) = 1$.
$\blacksquare$

## ¿Por qué solo bosones y fermiones?

Hasta acá las dos elecciones de signo se pusieron a mano. ¿Por qué solo estas dos? La
respuesta tiene dos mitades.

**La mitad algebraica.** Escribamos una función de onda de $N$ partículas idénticas sobre
tuplas *ordenadas* $x = (x_1, \dots, x_N)$. Al olvidar el orden conservamos las multiplicidades.
**Suponemos** que cada permutación preserva el rayo del estado completo.
Así, $\psi(x\circ\sigma)=c(\sigma)\psi(x)$ con una misma fase para todas
las tuplas. La igualdad de probabilidades por sí sola deja abierta la
posibilidad de fases distintas según la tupla.

Reetiquetar dos veces
multiplica las fases, así que $c(\sigma\tau) = c(\sigma)\,c(\tau)$: $c$ es un carácter de
dimensión uno del grupo simétrico $S_N$. Para $N\ge2$ hay dos caracteres de este tipo.
Si $N=0$ o $1$, el trivial y el signo coinciden. Dos transposiciones
cualesquiera son conjugadas, $\tau' = \pi \tau \pi^{-1}$, así que
$c(\tau') = c(\pi)c(\tau)c(\pi)^{-1} = c(\tau)$: $c$ toma un único valor en todas las
transposiciones. Como $\tau^2 = 1$, ese valor es $\pm 1$. Toda permutación es producto de
transposiciones, así que $c \equiv 1$ (bosones) o $c = \operatorname{sign}$ (fermiones).

**Teorema (bosones o fermiones).** Una función de onda no nula sobre tuplas ordenadas, cuyos
reetiquetados actúan por fases, es simétrica o antisimétrica.

**La mitad topológica.** ¿Por qué los reetiquetados deberían actuar a través de $S_N$? Siguiendo a
[Leinaas y Myrheim](https://doi.org/10.1007/BF02727953), consideremos
configuraciones sin orden de partículas en posiciones distintas en $\mathbb R^d$.
En el caso escalar, las fases de intercambio forman una representación de
dimensión uno del grupo fundamental de ese espacio. Para $d \ge 3$ ese grupo es $S_N$, y
se aplica el teorema de arriba. Para $d = 2$ es el grupo de trenzas, cuyas representaciones de
dimensión uno permiten cualquier fase $e^{i\theta}$: los *anyones*. Esta mitad la citamos;
calcular grupos fundamentales de espacios de configuraciones está más allá de lo que Mathlib
ofrece hoy.

La clasificación de los caracteres de $S_N$ es estándar, y el argumento para funciones de onda
es el de los libros de texto; la formalización es nuestra.

## En Lean

Los pares no ordenados son el `Sym2 n` de Mathlib. Los pares fermiónicos
(`ISM.FermiConfig`) son los que están fuera de la diagonal; las configuraciones de $N$
fermiones (`ISM.FermiConfigN`) son conjuntos de tamaño $N$, y las de $N$ bosones
(`ISM.BoseConfigN`) son multiconjuntos de tamaño $N$.

| Resultado | Lean |
|---|---|
| dos fermiones: estocástica | `ISM.fermiMatrix_mem_colStochastic` |
| dos bosones: estocástica, con el factor $1/2$ en `ISM.boseWeight` | `ISM.boseMatrix_mem_colStochastic` |
| los procesos de dos partículas | `ISM.fermiProcess`, `ISM.boseProcess` |
| $N$ fermiones (Slater) | `ISM.slaterMatrix_mem_colStochastic`, `ISM.slaterProcess` |
| $N$ bosones (permanente) | `ISM.boseMatrixN_mem_colStochastic`, `ISM.boseProcessN` |
| los caracteres de $S_N$: trivial o signo | `ISM.monoidHom_perm_eq_one_or_sign` |
| bosones o fermiones | `ISM.exchange_symmetric_or_antisymmetric` |

## Ejercicios

1. (Papel) Dos fermiones en tres sitios: ¿cuántas configuraciones hay? ¿Y dos bosones?
   Compará con dos partículas distinguibles.
2. (Papel) Tomá $U = \tfrac{1}{\sqrt2}\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}$ (un
   divisor de haz) y dos bosones que empiezan en $\{0, 1\}$. Mostrá que la probabilidad de
   terminar en $\{0, 1\}$ es cero: los dos bosones salen por el mismo sitio. Es el efecto
   Hong–Ou–Mandel.
3. (Papel) La misma $U$, dos fermiones en dos sitios. ¿Cuál es la única configuración, y
   cuánto vale $\Gamma$?
4. (Papel) Verificá la fórmula $\sum_{i,j}|U_{ik}U_{jl} \pm U_{il}U_{jk}|^2 = 2 \pm
   2\delta_{kl}$ desarrollando el cuadrado.
5. (Para pensar) ¿El proceso de dos bosones es divisible siempre que lo sea el de una
   partícula? Probá con el qubit del capítulo 6 como evolución de una partícula.
