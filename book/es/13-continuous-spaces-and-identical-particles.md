# 13. Espacios de configuraciones continuos y partículas idénticas

> Código: `IndivisibleStochasticMechanics/Stochastic/Kernel.lean` y
> `IndivisibleStochasticMechanics/Quantum/IdenticalParticles.lean`

Hasta ahora todos los espacios de configuraciones fueron finitos. Las partículas reales
viven en $\mathbb R^3$, y las partículas reales de la misma especie no se pueden distinguir.
Este capítulo da el primer paso en cada dirección: qué es un proceso estocástico
generalizado cuando las configuraciones forman un continuo, y qué cambia cuando dos
partículas son idénticas.

## Procesos sobre un continuo

Cuando hay infinitas configuraciones, una matriz de transición $\Gamma_{ij}$ deja de tener
sentido: la probabilidad de caer en un punto exacto suele ser cero. El objeto correcto es un
**núcleo de Markov**. Para cada configuración inicial $x$, $\Gamma(t)(x)$ es una medida de
probabilidad, y $\Gamma(t)(x)(A)$ es la probabilidad de estar en la región $A$ en el instante
$t$ dado $x$ en el instante $0$. La multiplicación de matrices se vuelve composición de
núcleos:

$$(\Delta \circ \Gamma)(x)(A) = \int \Delta(y)(A)\; \Gamma(x)(dy).$$

Mathlib tiene todo esto (`ProbabilityTheory.Kernel`, con la composición `∘ₖ`). Las
definiciones de Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) se trasladan
palabra por palabra:

- un **proceso con núcleos** (`ISM.KernelProcess`) es una familia de núcleos de Markov
  $\Gamma(t)$ para $t \ge 0$ con $\Gamma(0) = \mathrm{id}$;
- $t'$ es un **evento de división** si $\Gamma(t) = \Delta(t) \circ \Gamma(t')$ para ciertos
  núcleos de Markov $\Delta(t)$, para todo $t \ge t'$.

¿Es la generalización correcta? Una prueba: en un espacio finito no debería decir nada nuevo.
Todo proceso finito $P$ da un proceso con núcleos `P.toKernel`, cuyo núcleo pone masa
$\Gamma_{ij}$ en el punto $i$ partiendo de $j$.

**Teorema** (`ISM.GenStochasticProcess.isDivisionEvent_toKernel_iff`). *En un espacio finito,
$t'$ es un evento de división del proceso con núcleos exactamente cuando lo es del proceso
matricial.*

La demostración es un diccionario. En un espacio finito, componer núcleos es multiplicar sus
matrices, $(\eta \circ \kappa)(j)(\{i\}) = \sum_k \eta(k)(\{i\})\,\kappa(j)(\{k\})$, y los núcleos
de Markov corresponden a las matrices estocásticas. Así, todo lo demostrado para procesos
finitos, por ejemplo la indivisibilidad del qubit, vale sin cambios para sus versiones con
núcleos.

El ejemplo continuo más simple es el movimiento uniforme en la recta: $x \mapsto x + vt$, un
núcleo determinista. Es divisible, con $\Delta(t)$ la traslación en $v(t - t')$
(`ISM.KernelProcess.translation_isDivisible`).

Lo que todavía falta en un continuo es el lado cuántico: escribir $\Gamma(t)$ como
$|\Theta(t)|^2$ con $\Theta(t)$ un núcleo integral, la representación de Born continua. Eso
necesita operadores unitarios sobre $L^2(\mathbb R^3)$ y sus generadores, que Mathlib todavía
no tiene (Etapa II.2 de la hoja de ruta).

## Dos partículas idénticas

Dos partículas saltan entre los sitios $n$. Si se pueden distinguir, una configuración es un
par ordenado $(i, j)$. Si son **idénticas**, no hay un hecho sobre cuál está dónde: una
configuración es un par *no ordenado* $\{i, j\}$. Esta visión de las partículas idénticas
desde el espacio de configuraciones es de Leinaas y Myrheim ([Leinaas y Myrheim, 1977]).
Encaja bien con el marco de Barandes, porque ahí un sistema no es más que sus
configuraciones y sus probabilidades de transición. En Lean, los pares no ordenados son el
`Sym2 n` de Mathlib.

- **Bosones:** cualquier par no ordenado, incluido $\{i, i\}$ (las dos en el mismo sitio).
- **Fermiones:** solo pares de sitios *distintos* (`ISM.FermiConfig`).

Que cada partícula sola evolucione con una unitaria $U$. La mecánica cuántica de manual da la
amplitud de dos partículas de $\{k, l\}$ a $\{i, j\}$ como el producto simetrizado o
antisimetrizado,

$$U_{ik}U_{jl} + U_{il}U_{jk} \quad\text{(bosones, un permanente)},\qquad
U_{ik}U_{jl} - U_{il}U_{jk} \quad\text{(fermiones, un determinante)}.$$

Para fermiones con $i = j$ el determinante se anula: dos fermiones nunca están en el mismo
sitio. Es la **exclusión de Pauli**, y es por eso que el espacio de configuraciones
fermiónico puede dejar afuera la diagonal. Tomamos el módulo al cuadrado como probabilidad
de transición (para bosones, dividido por $2$ por cada par doblemente ocupado:
`ISM.boseWeight`).

**Teorema** (`ISM.fermiMatrix_mem_colStochastic`, `ISM.boseMatrix_mem_colStochastic`). *Para
cualquier unitaria $U$, estas probabilidades de transición forman una matriz estocástica.*

*Demostración.* Desarrollá el cuadrado y usá que las columnas de $U$ son ortonormales:

$$\sum_{i,j} \big|U_{ik}U_{jl} \pm U_{il}U_{jk}\big|^2 = 2 \pm 2\,\delta_{kl}.$$

Cada par no ordenado $\{i, j\}$ con $i \ne j$ aparece dos veces en la suma sobre pares
ordenados. Para fermiones ($k \ne l$) la suma sobre pares no ordenados es entonces
$2/2 = 1$. Para bosones, los factores $1/2$ de los pares doblemente ocupados hacen que la
cuenta también dé $1$. $\blacksquare$

Con $U(0) = 1$ estas matrices empiezan en la identidad, así que una familia unitaria de una
partícula da un proceso estocástico generalizado de dos bosones y otro de dos fermiones
(`ISM.boseProcess`, `ISM.fermiProcess`). La indistinguibilidad no es un postulado extra
encima del cuadro estocástico; es una elección del espacio de configuraciones.

Las fórmulas son mecánica cuántica de manual restringida a dos partículas. La lectura
estocástica y la formalización son nuestras.

## Lo que todavía falta

- **$N$ partículas idénticas.** Las configuraciones son multiconjuntos de $N$ sitios; las
  amplitudes son permanentes y determinantes de $N \times N$.
- **¿Por qué solo bosones y fermiones?** En tres dimensiones, el espacio de configuraciones
  de partículas idénticas admite solo estos dos (Leinaas y Myrheim); en dos dimensiones
  aparecen los aniones. Acá las dos elecciones de signo se ponen a mano.
- **La representación de Born continua** y los sistemas que la necesitan: el oscilador
  armónico y el átomo de hidrógeno.
