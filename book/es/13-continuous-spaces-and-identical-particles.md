# 13. Espacios de configuraciones continuos y partículas idénticas

> Código: `IndivisibleStochasticMechanics/Stochastic/Kernel.lean` y
> `IndivisibleStochasticMechanics/Quantum/IdenticalParticles.lean`, con
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/StronglyContSemigroup.lean`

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

## La evolución temporal en dimensión infinita

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/StronglyContSemigroup.lean`

Para $\Theta(t)$ sobre un continuo necesitamos $e^{-itH}$ con $H$ un operador **no acotado**,
como $-\tfrac{1}{2m}\nabla^2 + V$. La serie de potencias de la exponencial ya no converge, y el
reemplazo estándar es un **semigrupo fuertemente continuo (C₀)**: operadores acotados
$T(t)$, $t \ge 0$, con $T(0) = 1$, $T(s+t) = T(s)T(t)$ y $T(t)x \to x$ cuando $t \to 0$ para
cada vector $x$ ([Engel y Nagel, 2000]). Mathlib todavía no los tiene, así que los empezamos
en `ForMathlib/`, escritos para llevarlos a Mathlib:

- la **cota exponencial** $\|T(t)\| \le M e^{\omega t}$, por el principio de acotación uniforme
  (`exists_norm_le_exp`);
- $t \mapsto T(t)x$ es continua en todo $t$, no solo en $0$ (`continuous_apply`);
- el **generador** $Ax = \lim_{h\to 0^+} (T(h)x - x)/h$, un operador no acotado definido en los
  vectores donde el límite existe; $T(t)$ preserva ese dominio y conmuta con $A$
  (`generator_apply_map`); para $A$ acotado, $e^{tA}$ es un semigrupo C₀ con generador $A$
  (`ofBounded_generator`);
- **la mitad fácil del teorema de Stone** ([Stone, 1932]): si cada $T(t)$ es una isometría,
  entonces $\langle Ax, y\rangle + \langle x, Ay\rangle = 0$, así que $H = iA$ es simétrico
  (`inner_generator_add_inner_generator`).

- el generador está **densamente definido y es cerrado**, como corresponde a un operador no
  acotado: los promedios $\tfrac1t\int_0^t T(s)x\,ds$ están en su dominio y tienden a $x$
  (`dense_generator_domain`), y $T(h)x - x = \int_0^h T(s)Ax\,ds$ pasa al límite
  (`isClosed_generator`).

- **la mitad necesaria del teorema de Hille–Yosida** ([Engel y Nagel, 2000]): por encima de
  la cota de crecimiento $\omega$, $\lambda - A$ es una biyección de su dominio sobre todo el
  espacio, invertida por la transformada de Laplace
  $R(\lambda)y = \int_0^\infty e^{-\lambda s}T(s)y\,ds$ (`bijective_sub_generator`), con
  $\|R(\lambda)\| \le M/(\lambda-\omega)$ (`norm_resolvent_le`).

- **la mitad recíproca de Hille–Yosida, para contracciones** ([Hille, 1948], [Yosida, 1948]):
  si $A$ está densamente definido y $\lambda - A$ es invertible con
  $\|(\lambda - A)^{-1}\| \le 1/\lambda$ para todo $\lambda > 0$, entonces $A$ genera un
  semigrupo C₀ de contracciones (`StronglyContSemigroup.exists_generator_eq`).

Esta última demostración es la de Yosida. Las **aproximaciones de Yosida**
$A_\lambda = \lambda^2 R(\lambda) - \lambda$ son acotadas, así que $e^{tA_\lambda}$ es una
exponencial común, y $A_\lambda x \to Ax$ en el dominio. Cada $e^{tA_\lambda}$ es una
contracción, y la desigualdad del valor medio da
$\|e^{tA_\lambda}x - e^{tA_\mu}x\| \le t\,\|A_\lambda x - A_\mu x\|$, así que las
exponenciales convergen; el límite es el semigrupo. Su generador extiende a $A$, y como
$1 - A$ ya es sobreyectivo, no puede ser más grande.

Reescalando se extiende a las **cuasi-contracciones**: $e^{\omega t} S(t)$ es otra vez un
semigrupo C₀, y su generador es $B + \omega$ en el mismo dominio
(`StronglyContSemigroup.generator_expShift`). Así, si $B$ cumple las condiciones de arriba,
$B + \omega$ genera un semigrupo con $\|T(t)\| \le e^{\omega t}$
(`StronglyContSemigroup.exists_generator_eq_add`). La misma prueba sirve para la cota general
$M e^{\omega t}$, si la condición sobre la resolvente se refuerza a todas sus potencias,
$\|R(\lambda)^n\| \le M/\lambda^n$ (Engel–Nagel 2000, Teo. II.3.8). Sumando término a término
la serie de $e^{t\lambda^2 R(\lambda)}$ sale $\|e^{tA_\lambda}\| \le M$, y el resto arrastra la
constante $M$. Así se evita el desvío habitual por una norma equivalente. Recíprocamente, todo semigrupo C₀
con $\|T(t)\| \le M e^{\omega t}$ cumple estas cotas para las potencias,
$\|R(\lambda)^n\| \le M/(\lambda-\omega)^n$ (`StronglyContSemigroup.norm_resolvent_iterate_le`).
La prueba es por inducción: $R(\lambda)$ conmuta con $T(s)$, así que una cota
$\|T(t)z\| \le C e^{\omega t}$ en toda la órbita de $z$ pasa a $R(\lambda)z$ con $C$ dividido por
$\lambda - \omega$.

- **la mitad difícil del teorema de Stone** ([Stone, 1932]): si $H$ es autoadjunto,
  entonces $-iH$ genera un semigrupo C₀ de **unitarios** $U(t) = e^{-itH}$
  (`StronglyContSemigroup.exists_unitary_of_isSelfAdjoint`).

La demostración de Stone pasa por Hille–Yosida. Para $c$ imaginario puro,
$\|(\lambda - cH)x\| \ge \lambda\|x\|$, porque $\langle x, Hx\rangle$ es real. Entonces
$\lambda - cH$ es inyectivo con rango cerrado ($H$ es cerrado), y el rango es denso: un
vector ortogonal a él sería un autovector de $H^\dagger = H$ con autovalor no real.
Hille–Yosida da entonces semigrupos de contracciones $U$ y $V$ generados por $-iH$ e $iH$.
Una regla del producto muestra que $\tfrac{d}{dt}V(t)U(t)x = 0$, así que $V(t)U(t) = 1$, y
del mismo modo $U(t)V(t) = 1$. Un operador invertible cuyo inverso también es una
contracción preserva la norma, así que cada $U(t)$ es unitario.

- **la recíproca del teorema de Stone**: el generador de un semigrupo C₀ de unitarios es
  $-iH$ con $H$ autoadjunto (`StronglyContSemigroup.exists_isSelfAdjoint_of_unitary`). Los
  adjuntos $U(t)^*$ forman otro semigrupo C₀ cuyo generador es $-A$, así que $1 - A$ y
  $1 + A$ son sobreyectivos. Junto con $\langle Ax, y\rangle + \langle x, Ay\rangle = 0$,
  eso obliga a que $(iA)^\dagger = iA$.

Así el teorema de Stone queda completo: los hamiltonianos autoadjuntos y las evoluciones
unitarias se determinan mutuamente. Los resultados son de manual; la formalización es
nuestra.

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

## `N` fermiones

Lo mismo funciona para cualquier número de fermiones. Una configuración es un conjunto $S$ de
$N$ sitios ocupados (`ISM.FermiConfigN`), y la amplitud de $T$ a $S$ es el **determinante de
Slater** $\det U[S, T]$ del menor de $N \times N$. Su módulo al cuadrado vuelve a ser una
matriz estocástica (`ISM.slaterMatrix_mem_colStochastic`), así que $N$ fermiones que se mueven
con una familia unitaria de una partícula forman un proceso estocástico generalizado
(`ISM.slaterProcess`).

*Demostración.* Sumá sobre tuplas *ordenadas* $r$ de filas en lugar de conjuntos. Al
desarrollar los dos determinantes en permutaciones y sumar sobre $r$, todo se factoriza en
productos internos de columnas de $U$:

$$\sum_{r} \big|\det U[r, T]\big|^2 = \sum_{\sigma,\tau} \operatorname{sgn}\sigma\,
\operatorname{sgn}\tau \prod_{i} \delta_{\sigma(i)\tau(i)} = N!.$$

Las tuplas con un sitio repetido dan determinante cero (Pauli otra vez), y cada conjunto $S$
aparece como $N!$ tuplas ordenadas, todas con el mismo $|\det|^2$. Dividiendo por $N!$ queda
$\sum_S |\det U[S, T]|^2 = 1$. $\blacksquare$ Así evitamos la fórmula de Cauchy–Binet, que
Mathlib no tiene.

## `N` bosones

Para bosones una configuración es una tupla de sitios salvo reordenamiento, un
multiconjunto (`ISM.BoseConfigN`). La amplitud es el **permanente** del menor, y la
probabilidad es

$$P(q \leftarrow p) = \frac{|\operatorname{perm} U[q, p]|^2}{|\mathrm{Stab}\,q|\;|\mathrm{Stab}\,p|},$$

donde $|\mathrm{Stab}\,q|$ es la cantidad de permutaciones que fijan la tupla: el producto de
los factoriales de los números de ocupación. Esta matriz también es estocástica
(`ISM.boseMatrixN_mem_colStochastic`), y da el proceso de $N$ bosones `ISM.boseProcessN`.

*Demostración.* El mismo desarrollo da, sobre tuplas ordenadas, $\sum_r |\operatorname{perm}
U[r, p]|^2 = N!\,|\mathrm{Stab}\,p|$: ahora los sitios repetidos no se cancelan, y la suma
cuenta los pares de permutaciones que coinciden sobre $p$. Cada configuración $q$ aparece como
$N!/|\mathrm{Stab}\,q|$ tuplas ordenadas (órbita–estabilizador), y dividiendo queda
$\sum_q P(q \leftarrow p) = 1$. $\blacksquare$

## Hacia el teorema espectral: la transformada de Cayley

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/Cayley.lean`

El teorema espectral para un $H$ autoadjunto no acotado es lo que necesitan el oscilador
armónico y el átomo de hidrógeno en el espacio de posiciones. Mathlib lo tiene solo para
operadores normales acotados, como un cálculo funcional continuo. Seguimos el camino de von
Neumann [von Neumann, 1930], que reduce el caso no acotado a uno unitario mediante la
**transformada de Cayley**

$$U = (H - i)(H + i)^{-1} = 1 - 2(1 - iH)^{-1},$$

el análogo de la transformación de Möbius $x \mapsto (x - i)/(x + i)$ de la recta real al
círculo unidad. Para $x$ en el dominio, $\|(1 + iH)x\| = \|(1 - iH)x\|$ porque
$\langle x, Hx\rangle$ es real, así que $U$ es una isometría; es sobreyectiva porque $1 + iH$ lo
es, así que es unitaria (`IsSelfAdjoint.cayley_mem_unitary`). El punto $1$, la imagen de
$\infty$, no es autovalor (`IsSelfAdjoint.eq_zero_of_cayley_apply_eq`), el dominio de $H$ es el
rango de $1 - U$, y $H(1 - U)y = i(1 + U)y$ (`IsSelfAdjoint.cayley_inverse`): $U$ determina a $H$.

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/SpectralTheorem.lean`

Ahora el **cálculo funcional**. Para $f \in C_0(\mathbb R)$, una función continua que se anula
en $\pm\infty$, llevamos $f$ al círculo: $g(z) = f\big(i(1 + z)/(1 - z)\big)$ y $g(1) = 0$.
Cuando $z \to 1$ por el círculo, $i(1 + z)/(1 - z) \to \pm\infty$, así que $g$ es continua ahí
(`Complex.continuousOn_circleFun`), y el cálculo funcional continuo de Mathlib para el operador
normal $U$ da $f(H) := g(U)$ (`IsSelfAdjoint.fc`). Es un $*$-homomorfismo con
$\|f(H)\| \le \sup|f|$ (`fc_mul`, `fc_star`, `norm_fc_le`), y para $f(x) = 1/(x + i)$ da
exactamente el resolvente $(H + i)^{-1}$ (`IsSelfAdjoint.fc_resolvent_spec`): en el círculo $g$ es
$(1 - z)/(2i)$, y $(1 - U)/(2i) = (H + i)^{-1}$.

Después vienen las **medidas espectrales**. Para un vector $x$, $f \mapsto \langle x, f(H)x\rangle$
es un funcional lineal positivo sobre las funciones continuas de soporte compacto, porque
$f \ge 0$ da $f(H) \ge 0$. El teorema de Riesz–Markov–Kakutani, que Mathlib tiene, lo convierte
en una medida $\mu_x$ sobre $\mathbb R$ (`IsSelfAdjoint.spectralMeasure`) con

$$\langle x, f(H)x\rangle = \int f\,d\mu_x \qquad\text{y}\qquad \mu_x(\mathbb R) \le \|x\|^2$$

(`IsSelfAdjoint.inner_fc_eq_integral`, `spectralMeasure_univ_le`). Es el teorema espectral en
forma de medidas: para un vector unitario, $\mu_x$ es la distribución de probabilidad de la
energía en el estado $x$.

Después el cálculo se extiende a $f$ continuas **acotadas**, como $e^{-itx}$, que no se anula en
el infinito. El truco es multiplicar por la resolvente $r(x) = (x+i)^{-1}$, que sí se anula:
$f r$ está en $C_0$, así que $(fr)(H)$ ya está definido, y ponemos $f(H)\,r(H)z := (fr)(H)z$. El
rango de $r(H)$ es denso, y la positividad de $(\|f\|^2|r|^2 - |fr|^2)(H)$ da
$\|(fr)(H)z\| \le \|f\|_\infty \|r(H)z\|$, así que $f(H)$ se extiende por continuidad a un
operador acotado (`IsSelfAdjoint.fb`). Es lineal, multiplicativo y respeta $*$, con
$\|f(H)\| \le \|f\|_\infty$.

Con $f(x) = e^{itx}$ sale un grupo unitario $e^{itH}$ (`IsSelfAdjoint.expGroup`). Su generador es
$iH$ sobre los vectores $r(H)^2 z$, porque ahí el cociente incremental es $(H+i)^{-2}$ por
$(e^{ihx} - 1)/h - ix$, que es a lo sumo $3h$. Una regla del producto sobre este núcleo muestra
que **cualquier** semigrupo de contracciones generado por $-iH$, en particular el de Stone,
cumple $U(t)\,e^{itH} = 1$, así que

$$U(t) = e^{-itH} \quad\text{(cálculo funcional)}$$

(`IsSelfAdjoint.eq_fb_expI_of_generator`, `exists_generator_eq_fb`). Esto muestra además que el
grupo es único. La construcción es la estándar (Reed–Simon 1980, §VIII.3–4); el camino por la
transformada de Cayley y el núcleo $r(H)^2E$ es la forma que elegimos para formalizarla.

Por último, el **cálculo de Borel** para $\varphi$ acotadas *medibles*, como la indicadora $1_A$
de un conjunto de energías. La polarización define $\int\varphi\,d\mu_{x,y} :=
\tfrac14\sum_{c\in\{\pm1,\pm i\}}\bar c\int\varphi\,d\mu_{x+cy}$. Toda identidad que esta forma
necesita (sesquilineal, acotada, multiplicativa) vale para $\varphi$ continuas de soporte
compacto, y una medida finita sobre $\mathbb R$ queda determinada por sus integrales de esas
funciones (unicidad de Riesz–Markov–Kakutani), así que las identidades pasan a toda $\varphi$
acotada medible. La representación de Riesz da entonces un operador $\varphi(H)$
(`IsSelfAdjoint.borel`) con $\langle x,\varphi(H)x\rangle = \int\varphi\,d\mu_x$ y
$(\varphi\psi)(H) = \varphi(H)\psi(H)$. Un argumento de cortes muestra que
$\mu_x(\mathbb R) = \|x\|^2$. Las **proyecciones espectrales** $E(A) = 1_A(H)$
(`IsSelfAdjoint.spectralProj`) son proyecciones ortogonales con $E(A\cap B) = E(A)E(B)$,
$E(\mathbb R) = 1$, y

$$\langle\psi, E(A)\psi\rangle = \mu_\psi(A).$$

Es la regla de Born para un observable de espectro continuo: en el estado $\psi$, la energía
está en $A$ con probabilidad $\mu_\psi(A)$, y $\mu_\psi$ es una medida de probabilidad. Por último, $H$ mismo es $\int\lambda\,dE(\lambda)$: un vector $x$ está en el dominio de $H$
exactamente cuando $\int\lambda^2\,d\mu_x < \infty$, y entonces

$$\|Hx\|^2 = \int\lambda^2\,d\mu_x, \qquad \langle x, Hx\rangle = \int\lambda\,d\mu_x$$

(`IsSelfAdjoint.mem_domain_of_integrable`, `norm_map_sq_eq_integral`,
`inner_map_eq_integral`), así que la energía media es la media de $\mu_x$. El paso clave es
$\mu_{r(H)y} = |r|^2\mu_y$ con $r(\lambda) = (\lambda+i)^{-1}$, porque todo vector del dominio es
$r(H)y$. Con esto queda completo, en el proyecto, el teorema espectral para operadores
autoadjuntos no acotados (para $\varphi$ reales en el cálculo de Borel). La organización de las pruebas por transferencia de unicidad es nuestra; el teorema es
de von Neumann (1930).

## Operadores densidad en dimensión infinita

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/DensityOperator.lean`

Mathlib tiene la traza solo en dimensión finita. Para un operador positivo $\rho$ en un espacio
de Hilbert la definimos en una base de Hilbert $(e_i)$ como
$\operatorname{tr}\rho = \sum_i \langle e_i, \rho e_i\rangle \in [0, \infty]$, y probamos que no
depende de la base (`ContinuousLinearMap.traceIn_eq`). La demostración escribe
$\langle e_i, \rho e_i\rangle = \|\sqrt\rho\, e_i\|^2$ y desarrolla con Parseval en una segunda
base $(f_j)$:

$$\sum_i \|\sqrt\rho\, e_i\|^2 = \sum_i \sum_j |\langle f_j, \sqrt\rho\, e_i\rangle|^2
= \sum_j \sum_i |\langle e_i, \sqrt\rho\, f_j\rangle|^2 = \sum_j \|\sqrt\rho\, f_j\|^2.$$

Un **operador densidad** es un operador positivo de traza uno
(`ContinuousLinearMap.IsDensityOperator`), como en la formulación de von Neumann. De ahí salen
dos cosas: la **regla de Born** vale en cualquier base, es decir, los números
$\langle e_i, \rho e_i\rangle$ son probabilidades (`IsDensityOperator.hasSum_re_inner`), y los
**canales unitarios** $\rho \mapsto U\rho U^*$ preservan los operadores densidad
(`IsDensityOperator.conj_unitary`), y también los canales con finitos operadores de Kraus,
$\rho \mapsto \sum_i K_i \rho K_i^*$ con $\sum_i K_i^* K_i = 1$ (`IsDensityOperator.kraus`,
Kraus, 1971), incluso con numerables operadores de Kraus y sumas que convergen
puntualmente (`IsDensityOperator.kraus_hasSum`). 
Para operadores que no son positivos tomamos como **clase de traza** el subespacio complejo
generado por los operadores positivos de traza finita (`ContinuousLinearMap.traceClass`; esta
elección de definición es nuestra). Para esos $T$ la suma $\sum_i \langle e_i, T e_i\rangle$
converge en toda base al mismo número (`ContinuousLinearMap.hasSum_trace`): vale para cada
generador positivo y pasa a las combinaciones lineales. Eso da la traza como funcional lineal
(`ContinuousLinearMap.traceLM`). La definición de los libros pide $\operatorname{tr}|T| < \infty$
con $|T| = \sqrt{T^*T}$ [Reed y Simon, 1980, §VI.6], y las dos definiciones coinciden
(`ContinuousLinearMap.mem_traceClass_iff`). La demostración usa la **descomposición polar**
$T = V|T|$ (`ContinuousLinearMap.polarV`), que construimos: como $\||T|x\| = \|Tx\|$, la
aplicación $|T|x \mapsto Tx$ se extiende a una isometría en la clausura del rango de $|T|$, y $V$
es esa isometría compuesta con la proyección ortogonal, así que $V^*T = |T|$. Si
$\operatorname{tr}|T| < \infty$, entonces $T = B^*A$ con $A = |T|^{1/2}$ y $B = |T|^{1/2}V^*$, y la
identidad de polarización $B^*A = \tfrac14\sum_{k=0}^{3} i^k (A + i^kB)^*(A + i^kB)$ escribe a $T$
como combinación de cuatro operadores positivos de traza finita. Al revés, para $T$ en el
subespacio generado, $\operatorname{tr}|T| = \sum_i \langle e_i, V^*Te_i\rangle$, y Cauchy–Schwarz
acota la contribución de cada generador positivo.

La misma idea da la **norma de traza** $\|T\|_1 = \operatorname{tr}|T|$
(`ContinuousLinearMap.traceNorm`). Para toda contracción $W$,
$\sum_i |\langle e_i, WSe_i\rangle| \le \operatorname{tr}|S|$; tomando $W = V^*$ para $S + T$ sale
la desigualdad triangular $\|S + T\|_1 \le \|S\|_1 + \|T\|_1$, y tomando $W = 1$ sale
$|\operatorname{tr} T| \le \|T\|_1$. La norma de traza es homogénea y solo se anula en $0$.
Los operadores de clase de traza forman un ideal a izquierda, $\|AT\|_1 \le \|A\|\,\|T\|_1$
(`ContinuousLinearMap.mul_mem_traceClass`), así que para un operador densidad el **valor
esperado** $\operatorname{tr}(A\rho)$ de un observable acotado $A$ está definido y
$|\operatorname{tr}(A\rho)| \le \|A\|$ (`IsDensityOperator.norm_trace_mul_le`).

La clase de traza es además **completa** en la norma de traza (`exists_tendsto_traceNorm`).
Primero, $\|T\| \le \|T\|_1$, así que una sucesión de Cauchy en norma de traza converge en norma
de operador a cierto $T$. Después, $\operatorname{tr}|\cdot|$ es semicontinua inferiormente: es un
supremo de sumas finitas $\sum_{i\in F}|\langle e_i, W S e_i\rangle|$ sobre contracciones $W$,
cada una continua en $S$. Así $\|T - T_m\|_1 \le \limsup_n \|T_n - T_m\|_1$, que es chico
(Reed–Simon 1980, §VI.6).

Por último, el **dual de la clase de traza es $B(\mathcal H)$** (`exists_eq_trace_mul`): toda
funcional lineal $\varphi$ con $|\varphi(T)| \le C\|T\|_1$ es $\varphi(T) = \operatorname{tr}(AT)$
para un $A$ acotado con $\|A\| \le C$, y $A$ es único (Reed–Simon 1980, Teo. VI.26). El operador
$A$ sale de la representación de Riesz de $\langle x, Ay\rangle = \varphi(|y\rangle\langle x|)$.
La igualdad en toda la clase de traza vale porque los operadores de rango finito son densos:
$T = \sum_i |V s e_i\rangle\langle s e_i|$ con $s = \sqrt{|T|}$, y las colas tienen norma de traza a
lo sumo $\sum_{i\notin F}\|s e_i\|^2$. Físicamente, los observables son exactamente las
funcionales lineales continuas sobre los estados.

## La representación de Born en espacios numerables

> Código: `IndivisibleStochasticMechanics/Quantum/BornKernel.lean`

Con una base de Hilbert $(e_i)$ indexada por las configuraciones, la correspondencia de
Barandes [Barandes, 2023a] lee las probabilidades de transición en una evolución unitaria:

$$\Gamma_{ij}(t) = |\langle e_i, U(t) e_j\rangle|^2.$$

Ahora las configuraciones pueden ser infinitas numerables (niveles de energía, estados
ligados, sitios de una red). Para un unitario $V$, Parseval da
$\sum_i |\langle e_i, V e_j\rangle|^2 = \|V e_j\|^2 = 1$ y
$\sum_j |\langle e_i, V e_j\rangle|^2 = \|V^* e_i\|^2 = 1$, así que la matriz infinita es
doblemente estocástica (`ISM.tsum_bornWeight_col`, `ISM.tsum_bornWeight_row`). Una evolución
unitaria con $U(0) = 1$, por ejemplo la que da el teorema de Stone a partir de un hamiltoniano
autoadjunto, define entonces un proceso estocástico generalizado (`ISM.bornProcess`).

En un continuo como $\mathbb R$ esta fórmula no se traslada directamente: un unitario en
$L^2(\mathbb R)$ no tiene por qué tener un núcleo $\Theta(x,y)$ con $|\Theta(x,y)|^2$ densidad de
probabilidad en $x$. Para la transformada de Fourier, $|\Theta|^2$ es constante. De hecho,
$\Theta(\cdot, y)$ es formalmente $U\delta_y$, y $\delta_y$ no está en $L^2$, así que la
normalización $\int|\Theta(x,y)|^2dx = 1$ no puede valer exactamente.

> Código: `IndivisibleStochasticMechanics/Quantum/ContinuumBorn.lean`

Lo que sí funciona es usar núcleos de Markov en vez de densidades, con estados localizados
cerca de cada configuración. Para un unitario $V$ en $L^2(X,\mu)$ y una familia continua de
vectores unitarios $\varphi_y$ concentrados cerca de $y$, el **núcleo de Born localizado**

$$\Gamma(A \mid y) = \int_A |(V\varphi_y)(x)|^2\,d\mu(x)$$

es un núcleo de Markov (`ISM.isMarkovKernel_localBornKernel`). En un espacio numerable con
estados puntuales exactos $\varphi_y = \delta_y$ devuelve los pesos de Born de arriba
(`ISM.localBornKernel_pointState_singleton`). En un espacio sin átomos, como $\mathbb R$ con la
medida de Lebesgue, no pone masa en ningún punto, así que **nunca** es el núcleo identidad
(`ISM.localBornKernel_ne_id`). En $t = 0$ el proceso arranca de la dispersión
$|\varphi_y|^2\,d\mu$ y no de $y$ mismo. Esta formulación, y la obstrucción, son nuestras. La
pregunta abierta es el límite exacto: si $\Gamma^\varepsilon(t)$ tiene límite cuando los estados
localizados se achican a puntos, para hamiltonianos físicos.

## El oscilador armónico

> Código: `IndivisibleStochasticMechanics/Examples/Oscillator.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/PointSpectrum.lean`

En la representación de números, el oscilador vive en un espacio de Hilbert con una base de
Hilbert $(e_n)_{n\ge 0}$ de estados de número, y $H e_n = \omega(n + \tfrac12) e_n$. $H$ no es
acotado, así que hay que decir en qué dominio es autoadjunto. Evitamos calcular su adjunto a
mano. Los unitarios diagonales $e^{-itH} e_n = e^{-it\omega(n+1/2)} e_n$ forman un grupo unitario
fuertemente continuo; la continuidad fuerte es convergencia dominada para
$\sum_n |e^{-it\lambda_n} - 1|^2|x_n|^2$. La mitad recíproca del teorema de Stone da entonces el
generador autoadjunto, y cada $e_n$ está en su dominio con el autovalor correcto
(`HilbertBasis.exists_isSelfAdjoint_diag`, `ISM.exists_oscillator`). La misma construcción sirve
para cualquier sucesión real $\lambda_n$, es decir, para cualquier hamiltoniano con espectro
puramente puntual.

Para la mecánica estocástica indivisible, dos hechos. En la base de energía el proceso de
Born es trivial: $\Gamma(t)$ es la identidad, porque los estados estacionarios nunca saltan
(`ISM.bornKernel_diagOp_self`). Después de un período $T = 2\pi/\omega$ la evolución es
$e^{-iTH} = -1$, porque $e^{-i\pi(2n+1)} = -1$ (`ISM.oscillator_period`). El signo global
desaparece en $|\langle e_i, U e_j\rangle|^2$, así que en **toda** base de configuraciones numerable
el proceso del oscilador es periódico, $\Gamma(t + T) = \Gamma(t)$, y $\Gamma(T)$ es la identidad
(`ISM.oscillator_bornKernel_periodic`, `ISM.oscillator_bornKernel_period`). Estas dos
observaciones son consecuencias elementales del espectro, agregadas acá.

### El oscilador en la representación de posiciones

> Código: `IndivisibleStochasticMechanics/Examples/OscillatorPosition.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/HermiteBasis.lean`

En el espacio de posiciones las configuraciones son los puntos $x \in \mathbb R$ y el espacio de
Hilbert es $L^2(\mathbb R)$. Medimos longitudes en unidades de la longitud del oscilador
$\sqrt{\hbar/m\omega}$. La construcción de arriba solo necesita una base de Hilbert, y las
**funciones de Hermite** son una. Las obtenemos por Gram–Schmidt a partir de $x^n e^{-x^2/2}$
(`hermiteBasis`). Su completitud es clásica (ver por ejemplo Reed y Simon, vol. I, cap. V); la
prueba formal sigue el argumento usual. Supongamos que $F \in L^2$ es ortogonal a todas las
$x^n e^{-x^2/2}$. Desarrollá $e^{ixt}$ en su serie de potencias; la cota
$e^{-x^2/2 + |t||x|}|F(x)|$ es integrable, así que la serie se puede integrar término a término,
y la transformada de Fourier de $e^{-x^2/2}F$ se anula. La unicidad de Fourier da entonces
$F = 0$ (`ae_eq_zero_of_moments`). Deducimos la unicidad de Fourier de la unicidad de las
funciones características de medidas finitas de Mathlib, aplicada a las partes positiva y
negativa. Las primeras $n+1$ funciones de Hermite generan exactamente las funciones
$p(x)e^{-x^2/2}$ con $\deg p \le n$ (`span_hermiteBasis_Iic`). Entonces hay un $H$ autoadjunto en
$L^2(\mathbb R)$ con $H h_n = \omega(n+\tfrac12) h_n$ (`ISM.exists_oscillator_position`).

Con los núcleos de Born localizados de la sección anterior, el oscilador tiene un proceso
estocástico genuino en el continuo. Para toda familia continua de estados unitarios $\varphi_y$,
$\Gamma(t)(A \mid y) = \int_A |(e^{-itH}\varphi_y)(x)|^2\,dx$ es un núcleo de Markov en todo tiempo
(`ISM.isMarkovKernel_oscillator_localBornKernel`). Es periódico con el período clásico,
$\Gamma(t + 2\pi/\omega) = \Gamma(t)$, porque un signo global no cambia las probabilidades de Born
(`ISM.localBornKernel_neg`, `ISM.oscillator_localBornKernel_periodic`). A diferencia del caso
numerable, después de un período el proceso vuelve a $\Gamma(0)$, que *no* es la identidad
(`ISM.oscillator_localBornKernel_period`): vuelve a la dispersión inicial de los estados
localizados, nunca a posiciones exactas. Estos enunciados en el continuo son originales de
este proyecto.

Hasta acá $H$ está definido por su espectro. También es el operador diferencial. Las funciones
de Hermite son autofunciones de $-\tfrac12 \tfrac{d^2}{dx^2} + \tfrac12 x^2$: la $n$-ésima es
$q(x)e^{-x^2/2}$ con $\deg q = n$ y $-\tfrac12 g'' + \tfrac12 x^2 g = (n+\tfrac12) g$
(`hermiteBasis_eigenfunction`). Sobre $g = p(x)e^{-x^2/2}$ el operador actúa sobre el polinomio
como $p \mapsto \tfrac12(-p'' + 2xp' + p)$ (`oscDiff_gPoly`). La prueba no necesita ninguna
fórmula explícita de los polinomios de Hermite. Ese operador polinomial es simétrico para el
producto interno gaussiano, consecuencia de la recursión de momentos $2M_{k+2} = (k+1)M_k$
para $M_k = \int x^k e^{-x^2}dx$, que a su vez es una integración por partes
(`inner_polyLp_hermiteOp`). Además es triangular en los grados. Entonces, para el $n$-ésimo
polinomio de Gram–Schmidt $q$, la diferencia $\tfrac12(-q'' + 2xq' + q) - (n+\tfrac12)q$ tiene
grado $< n$ y es ortogonal a todo lo de grado $< n$, así que es cero. De ahí sale que toda
$p(x)e^{-x^2/2}$ está en el dominio de $H$ y que ahí
$Hg = \omega(-\tfrac12 g'' + \tfrac12 x^2 g)$ (`ISM.exists_oscillator_position_oscDiff`).
Estas funciones también forman un núcleo (*core*), así que $H$ es exactamente la clausura del
operador diferencial sobre ellas. Todo $x$ en el dominio de $H$ es límite de los truncamientos
$\sum_{n \in s}\langle h_n, x\rangle h_n$, que son de la forma $p(x)e^{-x^2/2}$, y sus imágenes
$\sum_{n\in s} \omega(n+\tfrac12)\langle h_n, x\rangle h_n$ convergen a $Hx$. Esto vale porque la
autoadjunción da $\langle h_n, Hx\rangle = \omega(n+\tfrac12)\langle h_n, x\rangle$
(`HilbertBasis.hasSum_eigen`).

## Perturbaciones: el teorema de Kato–Rellich

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/KatoRellich.lean`

Los hamiltonianos realistas son sumas $H = A + B$ de una parte libre y un potencial, y la suma
de dos operadores no acotados no tiene por qué ser autoadjunta. El teorema de Kato (T. Kato,
*Trans. Amer. Math. Soc.* 70 (1951); Reed y Simon, vol. II, Teo. X.12) resuelve el caso
estándar. Sea $A$ autoadjunto y $B$ simétrico con $\operatorname{dom} A \subseteq
\operatorname{dom} B$, y supongamos $\|Bx\| \le a\|Ax\| + b\|x\|$ con $a < 1$. Entonces $A + B$
es autoadjunto en $\operatorname{dom} A$ (`LinearPMap.isSelfAdjoint_add`).

La prueba usa el criterio básico: un $T$ simétrico densamente definido es autoadjunto si
$\mu \mp iT$ son sobreyectivos para algún $\mu > 0$ (`LinearPMap.isSelfAdjoint_of_surjective`;
Reed y Simon, vol. I, Teo. VIII.3). Para $\mu$ grande, el operador $K = cB(\mu - cA)^{-1}$
($c = \pm i$) tiene norma a lo sumo $a + b/\mu < 1$, porque $\|A(\mu - cA)^{-1}\| \le 1$ y
$\|(\mu - cA)^{-1}\| \le 1/\mu$. Entonces $\mu - c(A + B) = (1 - K)(\mu - cA)$ es sobreyectivo,
y $1 - K$ se invierte con la serie de Neumann. Esto es lo que necesita el átomo de hidrógeno,
con $A = -\tfrac12\Delta$ y $B = -1/r$. Necesita además dos ingredientes analíticos en
$L^2(\mathbb R^3)$: la autoadjunción del laplaciano y la cota
$\|\psi/r\| \le a\|\Delta\psi\| + b\|\psi\|$. Las dos secciones que siguen los dan.

## El hamiltoniano libre $-\tfrac12\Delta$

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/MultiplicationOperator.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/FreeHamiltonian.lean`

Para el primer ingrediente analítico del hidrógeno seguimos el camino de los libros
(Reed y Simon, vol. I, §VIII.3 y vol. II, §IX.7): en el espacio de Fourier, el laplaciano es
un operador de multiplicación.

**Operadores de multiplicación.** Para una $f$ real medible, multiplicar por $f$ en
$\{\psi : f\psi \in L^2(\mu)\}$ es autoadjunto (`MeasureTheory.exists_isSelfAdjoint_mul`).
Acá nunca calculamos un adjunto. Las fases $e^{-itf}$ forman un grupo unitario fuertemente
continuo (`MeasureTheory.phaseGroup`), así que, por la mitad recíproca del teorema de Stone,
$i$ por su generador es autoadjunto. Falta identificar el generador. Si $f\psi \in L^2$,
convergencia dominada con la cota $|e^{-i\theta} - 1| \le |\theta|$ da $A\psi = -if\psi$.
Al revés, en el dominio los cocientes incrementales convergen en $L^2$. Entonces una
subsucesión converge en casi todo punto, y su límite puntual es $-if\psi$; por lo tanto
$f\psi \in L^2$.

**El laplaciano.** Mathlib da la transformada de Fourier–Plancherel como un unitario en
$L^2(V)$, para $V$ un espacio real con producto interno de dimensión finita, como
$\mathbb R^3$ (`MeasureTheory.Lp.fourierTransformₗᵢ`). También da la identidad
$\Delta = -(2\pi)^2\,\mathcal F^{-1}\|\xi\|^2\mathcal F$ en funciones de Schwartz
(`SchwartzMap.laplacian_eq_fourierMultiplierCLM`, de Moritz Doll y la comunidad de Mathlib).
Con la convención $e^{-2\pi i\langle x,\xi\rangle}$, el símbolo de $-\tfrac12\Delta$ es
$2\pi^2\|\xi\|^2$. La evolución libre es el grupo de fases de ese símbolo conjugado por
$\mathcal F$ (`MeasureTheory.freeGroup`). Por el teorema de Stone, esto da un $H_0$
autoadjunto (`MeasureTheory.exists_freeHamiltonian_laplacian`) con tres propiedades:

- su dominio es exactamente $\{\psi : \|\xi\|^2\hat\psi \in L^2\}$, el espacio de Sobolev
  $H^2$;
- actúa como $\widehat{H_0\psi} = 2\pi^2\|\xi\|^2\hat\psi$;
- coincide con $-\tfrac12\Delta$ en toda función de Schwartz.

## El átomo de hidrógeno

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/SchrodingerOperator.lean`,
> `IndivisibleStochasticMechanics/Examples/Hydrogen.lean`

En unidades atómicas, el hamiltoniano hidrogenoide es $H = -\tfrac12\Delta - \kappa/r$ en
$L^2(\mathbb R^3)$, con $\kappa = Z$ la carga nuclear. Kato probó que es autoadjunto (T. Kato,
*Trans. Amer. Math. Soc.* 70 (1951)). Seguimos la prueba de Reed y Simon (vol. II, Teo. X.15).
Ese teorema es más general: en dimensión a lo sumo tres, $H_0 + W$ es autoadjunto en el dominio
de $H_0$ para todo $W = W_1 + W_2$ real con $W_1 \in L^2$ y $W_2$ acotado
(`MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add`). La prueba tiene cuatro pasos.

1. **Las funciones del dominio de $H_0$ son acotadas.** Si $\hat\psi$ y $\|\xi\|^2\hat\psi$
   están en $L^2$, entonces $\hat\psi \in L^1$, por Cauchy–Schwarz contra
   $(\gamma + 2\pi^2\|\xi\|^2)^{-1}$. Ese peso está en $L^2$ justamente porque la dimensión es a
   lo sumo tres (`MeasureTheory.integrable_of_memLp_kinetic`). Una transformada de Fourier en
   $L^1$ da una función acotada: $|\psi(x)| \le \|\hat\psi\|_1$. Para esto probamos que en
   $L^1 \cap L^2$ la transformada inversa en $L^2$ de Mathlib es la integral de Fourier,
   comparando las dos como distribuciones temperadas
   (`MeasureTheory.Lp.fourierInv_ae_eq_integral`). Juntando:
   $\|\psi\|_\infty \le c_\gamma(\gamma\|\psi\| + \|H_0\psi\|)$, con
   $c_\gamma = \|(\gamma + 2\pi^2\|\xi\|^2)^{-1}\|_2$.
2. **La constante se puede achicar.** $c_\gamma \to 0$ cuando $\gamma \to \infty$, por
   convergencia dominada (`MeasureTheory.tendsto_norm_inv_gamma_add`).
3. **La cota.** $\|W\psi\| \le \|W_1\|_2\|\psi\|_\infty + C\|\psi\|
   \le a\|H_0\psi\| + b\|\psi\|$ con $a = c_\gamma\|W_1\|_2 < \tfrac12$.
4. **Conclusión.** Multiplicar por $W$ es autoadjunto, y por lo tanto simétrico, así que se
   aplica Kato–Rellich.

Las funciones de Schwartz son un core para $H_0$
(`MeasureTheory.exists_schwartz_tendsto_freeHamiltonian`). Para aproximar $\psi$, se aproxima
$(1 + \|\xi\|^2)\hat\psi \in L^2$ con funciones de Schwartz $v_n$. Entonces $\varphi_n$ es la
transformada inversa de $(1 + \|\xi\|^2)^{-1}v_n$. Ese factor tiene crecimiento temperado, así
que lleva funciones de Schwartz en funciones de Schwartz. La misma cota las hace un core también
para $H_0 + W$. Todo estado del dominio es entonces límite de estados suaves y de decaimiento
rápido cuyas energías convergen.

Para el hidrógeno, $1/r$ se parte en su parte dentro de la bola unidad, que está en
$L^2(\mathbb R^3)$ porque $\int_{r<1} r^{-2}\,d^3x < \infty$, y su parte de afuera, acotada por
$1$ (`ISM.exists_hydrogen`).

**Qué le da esto a ISM.** Por el teorema de Stone, $H$ genera una evolución unitaria $U(t)$.
Entonces, para cualesquiera estados normalizados $\varphi_y$ localizados cerca de cada
$y \in \mathbb R^3$, el proceso de Born localizado del hidrógeno es un núcleo de Markov en
$\mathbb R^3$ en todo tiempo (`ISM.isMarkovKernel_hydrogen_localBornKernel`; esta conexión es
nuestra, construida sobre el diccionario de la regla de Born de Barandes).

### El estado fundamental

> Código: `IndivisibleStochasticMechanics/Examples/HydrogenGroundState.lean`

Para $\kappa > 0$, $e^{-\kappa r}$ está en el dominio de $H$ y
$He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$
(`ISM.Hydrogen.exists_hydrogen_ground_state`). Es la conocida energía del estado fundamental
$-Z^2/2$ hartree de los átomos hidrogenoides. En los libros de física (por ejemplo Griffiths y Schroeter, §4.2) se obtiene aplicando el
laplaciano radial a $e^{-\kappa r}$. La dificultad en Lean es que $e^{-\kappa r}$ no es suave en
el origen, donde $1/r$ es singular. La prueba tiene cuatro pasos.

1. **Suavizar.** Se reemplaza $e^{-\kappa r}$ por
   $g_\varepsilon = e^{-\kappa\sqrt{r^2+\varepsilon^2}}$. Esta función es suave. Integrando por
   partes dos veces contra una función de Schwartz $\chi$, en cada vector de una base
   ortonormal, se obtiene $\int g_\varepsilon\,\Delta\chi = \int(\Delta g_\varepsilon)\,\chi$
   (`ISM.Hydrogen.integral_gsε_mul_laplacian`).
2. **Hacer $\varepsilon \to 0$.** La cota $|\Delta g_\varepsilon| \le \kappa^2 + (d+1)\kappa/r$
   vale uniformemente en $\varepsilon$, y $\chi/r$ es integrable en dimensión $d \ge 2$.
   Entonces la convergencia dominada da
   $\int e^{-\kappa r}\Delta\chi = \int e^{-\kappa r}(\kappa^2 - (d-1)\kappa/r)\,\chi$
   (`ISM.Hydrogen.integral_gs_mul_laplacian`). En $\mathbb R^3$, el término $2\kappa/r$ cancela
   exactamente el término de Coulomb.
3. **La ecuación de autovalores en forma débil.** Por lo tanto
   $\langle e^{-\kappa r}, H\varphi\rangle = -\tfrac{\kappa^2}{2}\langle e^{-\kappa r},
   \varphi\rangle$ para toda $\varphi$ de Schwartz. Como las funciones de Schwartz son un core,
   vale para toda $\varphi$ del dominio.
4. **Autoadjunción.** Eso hace de $e^{-\kappa r}$ un vector del dominio de $H^\dagger = H$, con
   $He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$.

No calculamos los estados excitados $-\kappa^2/2n^2$ ni el espectro continuo. Tampoco
probamos que $-\kappa^2/2$ sea la energía más baja.

## Lo que todavía falta

- **¿Por qué solo bosones y fermiones?** En tres dimensiones, el espacio de configuraciones
  de partículas idénticas admite solo estos dos (Leinaas y Myrheim); en dos dimensiones
  aparecen los aniones. Acá las dos elecciones de signo se ponen a mano.
- **El límite nítido en el continuo**: si los núcleos de Born localizados tienen un límite
  cuando los estados $\varphi_y$ se concentran en $y$, para hamiltonianos físicos.
- **El resto del espectro del hidrógeno**: el estado fundamental $-\kappa^2/2$ está hecho;
  faltan los estados excitados $-\kappa^2/2n^2$, el continuo $[0,\infty)$ y la cota inferior
  $H \ge -\kappa^2/2$.
