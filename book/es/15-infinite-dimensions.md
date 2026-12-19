# 15. La mecánica cuántica en dimensión infinita

> Código: `IndivisibleStochasticMechanics/ForMathlib/Analysis/StronglyContSemigroup.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/Cayley.lean`,
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/SpectralTheorem.lean` y
> `IndivisibleStochasticMechanics/ForMathlib/Analysis/DensityOperator.lean`

## La idea física

Hasta ahora todos los espacios de configuraciones fueron finitos, y todos los operadores,
matrices. Una partícula en una recta, o un electrón alrededor de un núcleo, tiene infinitas
configuraciones, y su hamiltoniano, como $-\tfrac{1}{2m}\nabla^2 + V$, no es una matriz.
Antes de poder armar procesos estocásticos para esos sistemas (capítulo 16), necesitamos
las versiones de dimensión infinita de tres herramientas de los capítulos anteriores:

| Dimensión finita | Dimensión infinita | Sección |
|---|---|---|
| $U(t) = e^{-itH}$ como serie de potencias (capítulo 5) | grupos fuertemente continuos y el **teorema de Stone** | 3–5 |
| diagonalizar una matriz hermítica | el **teorema espectral** | 6 |
| matrices densidad y canales (capítulo 7) | **operadores densidad** y la clase traza | 7 |

Este es el capítulo más matemático del libro. Los resultados son análisis funcional clásico
de manual (Stone, Hille, Yosida, von Neumann); lo nuestro es la formalización y algunas
elecciones de camino, que señalamos donde aparecen. Mathlib no tenía la mayoría de estos
teoremas, así que el código vive en `ForMathlib/`, escrito para llevarlo a Mathlib. Si solo
te interesa la física, leé la sección 1, los enunciados en negrita y el resumen de la
sección 8.

## 1. Repaso de operadores en espacios de Hilbert

Recordamos el vocabulario que usa el resto del capítulo. Una buena referencia es Reed y
Simon, vol. I (1980), capítulos II, VI y VIII.

**Espacio de Hilbert.** Un espacio vectorial complejo $\mathcal H$ con un producto interno
$\langle x, y\rangle$ (lineal en $y$, antilineal en $x$) que es *completo*: toda sucesión de
Cauchy converge. Ejemplos: $\mathbb C^n$; las sucesiones de cuadrado sumable $\ell^2$; las
funciones de cuadrado integrable $L^2(\mathbb R^3)$, donde viven las funciones de onda de
la mecánica cuántica.

**Base de Hilbert.** Una familia ortonormal $(e_i)$ cuyas combinaciones lineales finitas
son densas. Todo vector se desarrolla como $x = \sum_i \langle e_i, x\rangle e_i$, y vale la
**identidad de Parseval** $\|x\|^2 = \sum_i |\langle e_i, x\rangle|^2$. Es la versión
infinita de una base ortonormal. En $L^2$ no hay una base de "estados de posición": las
deltas no son de cuadrado integrable.

**Operadores acotados.** Una aplicación lineal $A$ definida en todo $\mathcal H$ con
$\|Ax\| \le C\|x\|$. La menor de esas $C$ es la **norma de operador** $\|A\|$. Los operadores
acotados se comportan bastante como matrices: tienen un adjunto $A^\dagger$ con
$\langle A^\dagger x, y\rangle = \langle x, Ay\rangle$, y las series de potencias en ellos
convergen. Una **unitaria** es un $U$ acotado con $U^\dagger U = UU^\dagger = 1$; una
**isometría** solo cumple $\|Ux\| = \|x\|$; una **contracción** cumple $\|U\| \le 1$.

**Operadores no acotados.** Los hamiltonianos físicos no son acotados: la energía cinética
puede ser tan grande como se quiera. Un $H$ así está definido solo en un subespacio, su
**dominio** $\operatorname{dom} H$. Para $-\tfrac12 \tfrac{d^2}{dx^2}$ en $L^2(\mathbb R)$, el
dominio tiene que excluir las funciones que no son derivables. El dominio es *parte del
operador*: la misma fórmula en dos dominios distintos da dos operadores distintos. Siempre
pedimos que el dominio sea **denso**.

**Adjunto, simétrico, autoadjunto.** El adjunto $H^\dagger$ está definido en los vectores
$y$ para los que $x \mapsto \langle y, Hx\rangle$ es acotada, por
$\langle H^\dagger y, x\rangle = \langle y, Hx\rangle$. El operador $H$ es **simétrico** si
$\langle Hx, y\rangle = \langle x, Hy\rangle$ en su dominio, y **autoadjunto** si además
$\operatorname{dom} H^\dagger = \operatorname{dom} H$, de modo que $H^\dagger = H$
exactamente. En dimensión finita las dos nociones coinciden (las dos dicen "hermítico"). En
dimensión infinita no, y la diferencia es física: **solo los operadores autoadjuntos generan
evoluciones unitarias** (teorema de Stone, más abajo). Un operador simétrico con un dominio
demasiado chico es una especificación incompleta de la dinámica. El ejemplo clásico es
$-i\,\tfrac{d}{dx}$ en un intervalo finito: qué pasa en los extremos es una condición de
borde que la fórmula sola no fija.

**Operadores cerrados y cores.** $H$ es **cerrado** si cada vez que $x_n \to x$ en el
dominio y $Hx_n \to y$, entonces $x$ está en el dominio y $Hx = y$. Los operadores
autoadjuntos son cerrados. Un **core** (a veces traducido "núcleo"; acá decimos *core* para no confundirlo con
los núcleos de Markov del capítulo 16) es un subespacio $D$ del dominio desde el
cual se recupera todo por límites: todo $x$ del dominio es límite de $x_n \in D$ con
$Hx_n \to Hx$. Los cores permiten verificar identidades en funciones lindas (suaves, de
decaimiento rápido) y extenderlas.

**Resolvente.** Para un número $\lambda$, si $\lambda - H$ es una biyección del dominio sobre
$\mathcal H$ con inversa acotada, esa inversa $R(\lambda) = (\lambda - H)^{-1}$ es la
**resolvente**. Es un operador acotado que lleva toda la información de $H$, y muchas
demostraciones trabajan con ella en lugar de con $H$.

**En Lean.** Un operador no acotado es un `LinearPMap`, escrito `E →ₗ.[ℂ] E`: una
aplicación lineal junto con su dominio, un submódulo. Un operador acotado es una aplicación
lineal continua `E →L[ℂ] E`.

## 2. Por qué no alcanza la serie de potencias

En el capítulo 5, $U(t) = e^{-itH} = \sum_k (-itH)^k/k!$. Para $H$ no acotado la serie no
tiene sentido: $H^k x$ puede ni siquiera estar definido, y cuando lo está, la serie no tiene
por qué converger. El reemplazo conserva las *propiedades* de la exponencial en lugar de su
fórmula.

**Definición (semigrupo C₀).** Una familia de operadores acotados $T(t)$, $t \ge 0$, con
$$T(0) = 1, \qquad T(s+t) = T(s)\,T(t), \qquad T(t)x \to x \text{ cuando } t \to 0 \text{ para cada } x .$$
La última condición es la **continuidad fuerte**: es puntual en $x$, no en norma de
operador. Para una evolución cuántica, la continuidad en norma sería pedir demasiado: vale
solo para hamiltonianos acotados.

**Definición (generador).** El generador de $T$ es
$$Ax = \lim_{h\to 0^+} \frac{T(h)x - x}{h},$$
definido en los vectores $x$ donde el límite existe. Es la derivada en $t = 0$, así que
"$T(t) = e^{tA}$". Para una evolución cuántica $U(t) = e^{-itH}$ el generador es $A = -iH$.

La referencia estándar es [Engel y Nagel, 2000] (ver la [bibliografía](99-references.md)).

## 3. Hechos básicos de los semigrupos C₀

Cada uno de estos está demostrado en el código:

- **Cota exponencial.** Hay $M \ge 1$ y $w$ con $\|T(t)\| \le M e^{w t}$. La demostración usa
  el principio de acotación uniforme: la continuidad fuerte da una cota para cada $x$ cerca
  de $t = 0$, que se vuelve una cota uniforme, y la ley de semigrupo la propaga.
- **Continuidad en todas partes.** $t \mapsto T(t)x$ es continua en todo $t$, no solo en $0$.
- **Generadores acotados.** Para $A$ acotado, $e^{tA}$ (la serie de potencias) es un
  semigrupo C₀ con generador $A$. O sea que la noción nueva contiene a la vieja.
- **El generador conmuta con la evolución.** $T(t)$ preserva el dominio de $A$ y
  $AT(t)x = T(t)Ax$: la energía se conserva.
- **El generador está densamente definido y es cerrado**, como corresponde a un operador no
  acotado. Los promedios $\tfrac1t\int_0^t T(s)x\,ds$ están en el dominio y tienden a $x$
  cuando $t \to 0$, así que el dominio es denso. Y $T(h)x - x = \int_0^h T(s)Ax\,ds$ pasa al
  límite, lo que da que es cerrado.

## 4. Qué operadores generan un semigrupo: Hille–Yosida

No todo operador es un generador. El **teorema de Hille–Yosida** ([Hille, 1948];
[Yosida, 1948]) dice exactamente cuáles, en términos de la resolvente.

**Mitad necesaria.** Si $A$ genera $T$ con $\|T(t)\| \le Me^{wt}$, entonces para
$\lambda > w$ el operador $\lambda - A$ es una biyección de su dominio sobre todo el
espacio. Su inversa es la transformada de Laplace del semigrupo,
$$R(\lambda)y = \int_0^\infty e^{-\lambda s}\,T(s)y\,ds,$$
el análogo de $\int_0^\infty e^{-\lambda s} e^{as}\,ds = 1/(\lambda - a)$ para números.
Cumple $\|R(\lambda)^n\| \le M/(\lambda - w)^n$ para todo $n$. La demostración de la cota de
las potencias es una inducción: $R(\lambda)$ conmuta con $T(s)$, así que una cota
$\|T(t)z\| \le C e^{wt}$ sobre toda la órbita de $z$ pasa a $R(\lambda)z$ con $C$ dividido
por $\lambda - w$.

**Mitad suficiente, para contracciones.** Si $A$ está densamente definido y $\lambda - A$
es invertible con $\|(\lambda - A)^{-1}\| \le 1/\lambda$ para todo $\lambda > 0$, entonces
$A$ genera un semigrupo C₀ de contracciones ($\|T(t)\| \le 1$).

La demostración es de Yosida, y es una idea linda. Las **aproximaciones de Yosida**
$A_\lambda = \lambda^2 R(\lambda) - \lambda$ son operadores acotados, así que
$e^{tA_\lambda}$ es una serie de potencias común. Cuando $\lambda \to \infty$,
$A_\lambda x \to Ax$ en el dominio. Cada $e^{tA_\lambda}$ es una contracción, y la
desigualdad del valor medio da
$\|e^{tA_\lambda}x - e^{tA_\mu}x\| \le t\,\|A_\lambda x - A_\mu x\|$, así que las
exponenciales convergen. El límite es el semigrupo. Su generador extiende a $A$, y como
$1 - A$ ya es sobreyectivo, no puede ser más grande.

**Variantes.** Reescalar resuelve las **cuasi-contracciones**: $e^{wt}S(t)$ vuelve a ser un
semigrupo C₀, con generador $B + w$ en el mismo dominio, así que si $B$ cumple las
condiciones de arriba, $B + w$ genera un semigrupo con $\|T(t)\| \le e^{wt}$. La misma
demostración resuelve la cota general $Me^{wt}$ si la condición sobre la resolvente se pide
para todas sus potencias, $\|R(\lambda)^n\| \le M/\lambda^n$ (Engel y Nagel, Thm. II.3.8).
Sumar término a término la serie de $e^{t\lambda^2 R(\lambda)}$ da
$\|e^{tA_\lambda}\| \le M$, y el resto arrastra la constante $M$. Así se evita el desvío
habitual por una norma equivalente; esa elección de camino es nuestra.

## 5. El teorema de Stone: hamiltonianos y grupos unitarios

Ahora el caso que le importa a la mecánica cuántica.

**Teorema (Stone, 1932).** Los operadores autoadjuntos $H$ y los grupos unitarios
fuertemente continuos $U(t)$ se corresponden uno a uno, mediante $U(t) = e^{-itH}$, es
decir, mediante "el generador de $U$ es $-iH$".

Esto es lo que hace de "autoadjunto" la definición correcta de hamiltoniano: es exactamente
lo que hace falta para que la evolución exista, sea única y conserve la probabilidad. Lo
demostramos en tres partes.

**La mitad fácil.** Si cada $T(t)$ es una isometría, entonces
$\langle Ax, y\rangle + \langle x, Ay\rangle = 0$ en el dominio: derivá
$\langle T(t)x, T(t)y\rangle = \langle x, y\rangle$ en $t = 0$. Así que $H = iA$ es
simétrico.

**La mitad difícil.** Si $H$ es autoadjunto, entonces $-iH$ genera un semigrupo C₀ de
unitarias. La demostración pasa por Hille–Yosida:

1. Para $c$ imaginario puro, $\|(\lambda - cH)x\| \ge \lambda\|x\|$, porque
   $\langle x, Hx\rangle$ es real. Así que $\lambda - cH$ es inyectivo con imagen cerrada
   ($H$ es cerrado).
2. La imagen es densa: un vector ortogonal a ella sería un autovector de $H^\dagger = H$
   con un autovalor no real, lo que es imposible.
3. Entonces Hille–Yosida da semigrupos de contracciones $U$ y $V$ generados por $-iH$ e
   $iH$.
4. Una regla del producto muestra que $\tfrac{d}{dt}V(t)U(t)x = 0$, así que
   $V(t)U(t) = 1$, y lo mismo $U(t)V(t) = 1$. Una contracción invertible cuya inversa
   también es una contracción preserva normas, así que cada $U(t)$ es unitaria.

**La recíproca.** El generador de un semigrupo C₀ de unitarias es $-iH$ con $H$
autoadjunto. Los adjuntos $U(t)^\dagger$ forman otro semigrupo C₀, cuyo generador es $-A$,
así que $1 - A$ y $1 + A$ son sobreyectivos. Junto con la mitad fácil, eso obliga a que
$(iA)^\dagger = iA$.

La recíproca también es una forma cómoda de *construir* operadores autoadjuntos sin
calcular ningún adjunto: escribís un grupo unitario, y su generador es automáticamente
autoadjunto. El capítulo 16 usa este truco tres veces.

## 6. El teorema espectral

En dimensión finita una matriz hermítica se diagonaliza, $H = \sum_a \lambda_a P_a$, y
entonces cualquier función de ella es $f(H) = \sum_a f(\lambda_a) P_a$; la regla de Born
dice que la energía es $\lambda_a$ con probabilidad $\langle\psi, P_a\psi\rangle$. Para un
$H$ autoadjunto no acotado la suma se vuelve una integral sobre el espectro,
$H = \int \lambda\,dE(\lambda)$. Mathlib tiene el teorema espectral para operadores normales
acotados, como un cálculo funcional continuo. Seguimos el camino de von Neumann
([von Neumann, 1930]), que reduce el caso no acotado a uno unitario.

**La transformada de Cayley.** Sea
$$U = (H - i)(H + i)^{-1} = 1 - 2(1 - iH)^{-1},$$
el análogo de la transformación de Möbius $x \mapsto (x - i)/(x + i)$, que manda la recta
real al círculo unidad menos el punto $1$. Para $x$ en el dominio,
$\|(1 + iH)x\| = \|(1 - iH)x\|$ porque $\langle x, Hx\rangle$ es real, así que $U$ es una
isometría; es sobreyectiva porque $1 + iH$ lo es, así que es **unitaria**. El punto $1$, la
imagen de $\infty$, no es autovalor de $U$, el dominio de $H$ es la imagen de $1 - U$, y
$H(1 - U)y = i(1 + U)y$: $U$ determina a $H$.

**Funciones que se anulan en el infinito.** Para una $f$ continua en $\mathbb R$ con
$f(\pm\infty) = 0$, llevamos $f$ al círculo: $g(z) = f\big(i(1 + z)/(1 - z)\big)$ y
$g(1) = 0$. Cuando $z \to 1$ por el círculo, $i(1 + z)/(1 - z) \to \pm\infty$, así que $g$
es continua. El cálculo funcional de Mathlib para la unitaria $U$ da entonces
$f(H) := g(U)$. Es multiplicativo y respeta adjuntos, con $\|f(H)\| \le \sup|f|$, y para
$f(x) = 1/(x + i)$ da exactamente la resolvente $(H + i)^{-1}$.

**Medidas espectrales.** Para un vector $x$, $f \mapsto \langle x, f(H)x\rangle$ es un
funcional lineal positivo sobre las funciones continuas de soporte compacto. El teorema de
Riesz–Markov–Kakutani, que Mathlib tiene, convierte un funcional así en una medida $\mu_x$
sobre $\mathbb R$ con
$$\langle x, f(H)x\rangle = \int f\,d\mu_x .$$
Para un vector unitario, **$\mu_x$ es la distribución de probabilidad de la energía en el
estado $x$**: es el teorema espectral en forma de medida.

**Funciones acotadas, y la evolución.** El cálculo se extiende a $f$ continuas acotadas,
como $e^{-itx}$, que no se anula en el infinito. El truco es multiplicar por
$r(x) = (x+i)^{-1}$, que sí se anula: $fr$ se anula en el infinito, así que $(fr)(H)$ está
definido, y ponemos $f(H)\,r(H)z := (fr)(H)z$. La imagen de $r(H)$ es densa y
$\|(fr)(H)z\| \le \sup|f|\,\|r(H)z\|$, así que $f(H)$ se extiende por continuidad a un
operador acotado con $\|f(H)\| \le \sup|f|$. Con $f(x) = e^{itx}$ esto da un grupo unitario
$e^{itH}$, y una regla del producto sobre el core de vectores $r(H)^2z$ muestra que
**cualquier** semigrupo de contracciones generado por $-iH$, en particular el de Stone, es
igual a $e^{-itH}$ del cálculo funcional. O sea que las dos construcciones de la evolución
coinciden, y el grupo es único. La construcción es la estándar (Reed y Simon, vol. I,
§VIII.3–4); el camino por la transformada de Cayley y ese core es como elegimos
formalizarla.

**Funciones de Borel y proyecciones espectrales.** Por último, el cálculo se extiende a
$\varphi$ *medibles* acotadas, como la indicadora $1_A$ de un conjunto de energías, por
polarización y la parte de unicidad de Riesz–Markov–Kakutani. Las **proyecciones
espectrales** $E(A) = 1_A(H)$ son proyecciones ortogonales con $E(A\cap B) = E(A)E(B)$,
$E(\mathbb R) = 1$ y
$$\langle\psi, E(A)\psi\rangle = \mu_\psi(A).$$
Es la **regla de Born para un observable con espectro continuo**: en el estado $\psi$, la
energía está en $A$ con probabilidad $\mu_\psi(A)$. Finalmente, $H$ mismo es
$\int\lambda\,dE(\lambda)$: un vector $x$ está en el dominio de $H$ exactamente cuando
$\int\lambda^2\,d\mu_x < \infty$, y entonces
$$\|Hx\|^2 = \int\lambda^2\,d\mu_x, \qquad \langle x, Hx\rangle = \int\lambda\,d\mu_x ,$$
así que la energía media es la media de $\mu_x$. El teorema es de von Neumann; la
organización de las demostraciones es nuestra.

## 7. Operadores densidad y la clase traza

El capítulo 7 usó matrices densidad. En dimensión infinita la traza pide cuidado: una suma
infinita puede diverger, y no tiene que depender de la base.

**Traza de un operador positivo.** Para un operador positivo $\rho$
($\langle x, \rho x\rangle \ge 0$) y una base de Hilbert $(e_i)$, ponemos
$\operatorname{tr}\rho = \sum_i \langle e_i, \rho e_i\rangle \in [0, \infty]$. No depende de
la base: escribí $\langle e_i, \rho e_i\rangle = \|\sqrt\rho\, e_i\|^2$ y desarrollá con
Parseval en una segunda base $(f_j)$,
$$\sum_i \|\sqrt\rho\, e_i\|^2 = \sum_i \sum_j |\langle f_j, \sqrt\rho\, e_i\rangle|^2
= \sum_j \sum_i |\langle e_i, \sqrt\rho\, f_j\rangle|^2 = \sum_j \|\sqrt\rho\, f_j\|^2.$$
Se pueden intercambiar las dos sumas porque todos los términos son no negativos.

**Operadores densidad.** Un **operador densidad** es un operador positivo de traza uno,
como en la formulación de von Neumann. Salen dos hechos: la **regla de Born** vale en
cualquier base (los números $\langle e_i, \rho e_i\rangle$ son probabilidades), y los
**canales** preservan los operadores densidad. Esto cubre los canales unitarios
$\rho \mapsto U\rho U^\dagger$ y los canales de Kraus
$\rho \mapsto \sum_k K_k \rho K_k^\dagger$ con $\sum_k K_k^\dagger K_k = 1$
([Kraus, 1971](https://doi.org/10.1016/0003-4916(71)90108-4)), con finitos o numerables
operadores de Kraus.

**Clase traza.** Para operadores que no son positivos tomamos como **clase traza** el span
complejo de los operadores positivos de traza finita (esta elección de definición es
nuestra). Para un $T$ así, $\sum_i \langle e_i, Te_i\rangle$ converge en toda base al mismo
número: vale para cada generador positivo y pasa a las combinaciones lineales. La
definición de manual (Reed y Simon, vol. I, §VI.6) pide en cambio que
$\operatorname{tr}|T| < \infty$, con $|T| = \sqrt{T^\dagger T}$, y demostramos que las dos
definiciones coinciden. La demostración construye la **descomposición polar**
$T = V|T|$, el análogo para operadores de $z = e^{i\theta}|z|$: como $\||T|x\| = \|Tx\|$,
la aplicación $|T|x \mapsto Tx$ se extiende a una isometría $V$ en la clausura de la imagen
de $|T|$.

**Norma traza y dualidad.** La **norma traza** $\|T\|_1 = \operatorname{tr}|T|$ es una
norma, la clase traza es completa con ella, y $|\operatorname{tr}T| \le \|T\|_1$. Para un
$A$ acotado, $\|AT\|_1 \le \|A\|\,\|T\|_1$, así que el **valor esperado**
$\operatorname{tr}(A\rho)$ de un observable acotado en un operador densidad está definido, y
$|\operatorname{tr}(A\rho)| \le \|A\|$. Recíprocamente, todo funcional lineal $\varphi$ con
$|\varphi(T)| \le C\|T\|_1$ es $\varphi(T) = \operatorname{tr}(AT)$ para un único $A$
acotado con $\|A\| \le C$ (Reed y Simon, vol. I, Thm. VI.26). El dual continuo
complejo de la clase traza se identifica así con los operadores acotados.
Al restringirnos a los estados de densidad, que forman un conjunto convexo,
los operadores autoadjuntos acotados dan esperanzas reales y afines.
Para observables no acotados hay que precisar las condiciones de dominio.

## 8. Resumen

- La evolución temporal con un hamiltoniano no acotado es un grupo unitario fuertemente
  continuo.
- Stone: esos grupos son lo mismo que los hamiltonianos autoadjuntos.
- Teorema espectral: un $H$ autoadjunto tiene una medida espectral $\mu_\psi$ en cada
  estado, la distribución de probabilidad de la energía, y $e^{-itH}$ es una función de $H$.
- Los operadores densidad, la clase traza y los canales de Kraus funcionan como en
  dimensión finita, una vez que la traza se define con cuidado.

## En Lean

Los semigrupos C₀ son la estructura `StronglyContSemigroup`, con campos para $T(0) = 1$, la
ley de semigrupo y la continuidad fuerte en $0$. El generador es un `LinearPMap`.

| Resultado | Lean |
|---|---|
| cota exponencial | `StronglyContSemigroup.exists_norm_le_exp` |
| continuidad en todo $t$ | `StronglyContSemigroup.continuous_apply` |
| generadores acotados | `StronglyContSemigroup.ofBounded_generator` |
| el generador conmuta con $T(t)$ | `StronglyContSemigroup.generator_apply_map` |
| dominio denso, generador cerrado | `dense_generator_domain`, `isClosed_generator` |
| Hille–Yosida, mitad necesaria | `bijective_sub_generator`, `norm_resolvent_le`, `norm_resolvent_iterate_le` |
| Hille–Yosida, mitad suficiente | `StronglyContSemigroup.exists_generator_eq`, `exists_generator_eq_add`, `generator_expShift` |
| Stone, mitad fácil | `inner_generator_add_inner_generator` |
| Stone, mitad difícil | `StronglyContSemigroup.exists_unitary_of_isSelfAdjoint` |
| Stone, recíproca | `StronglyContSemigroup.exists_isSelfAdjoint_of_unitary` |
| transformada de Cayley | `IsSelfAdjoint.cayley_mem_unitary`, `eq_zero_of_cayley_apply_eq`, `cayley_inverse` |
| cálculo para funciones $C_0$ | `IsSelfAdjoint.fc`, `fc_resolvent_spec`, `norm_fc_le` |
| medidas espectrales | `IsSelfAdjoint.spectralMeasure`, `inner_fc_eq_integral` |
| cálculo acotado, evolución | `IsSelfAdjoint.fb`, `expGroup`, `eq_fb_expI_of_generator` |
| cálculo de Borel, proyecciones | `IsSelfAdjoint.borel`, `spectralProj` |
| $H = \int\lambda\,dE$ | `mem_domain_of_integrable`, `norm_map_sq_eq_integral`, `inner_map_eq_integral` |
| traza independiente de la base | `ContinuousLinearMap.traceIn_eq` |
| operadores densidad, regla de Born | `IsDensityOperator`, `IsDensityOperator.hasSum_re_inner` |
| canales | `IsDensityOperator.conj_unitary`, `kraus`, `kraus_hasSum` |
| clase traza | `traceClass`, `hasSum_trace`, `traceLM`, `mem_traceClass_iff`, `polarV` |
| norma traza, completitud, dualidad | `traceNorm`, `exists_tendsto_traceNorm`, `exists_eq_trace_mul` |
| valores esperados | `mul_mem_traceClass`, `IsDensityOperator.norm_trace_mul_le` |

## Ejercicios

1. (Papel) Mostrá que en $\ell^2$ el operador $(Hx)_n = n\,x_n$ no es acotado. ¿Cuál es su
   dominio natural? Mostrá que $U(t)x = (e^{-itn}x_n)_n$ es un grupo unitario fuertemente
   continuo que *no* es continuo en norma de operador.
2. (Papel) Para un $A$ acotado, verificá que $e^{tA}$ es un semigrupo C₀ con generador $A$.
3. (Papel) Calculá $\int_0^\infty e^{-\lambda s}e^{as}\,ds$ para $\lambda > a$, y compará con
   la fórmula de la resolvente.
4. (Papel) Demostrá la mitad fácil del teorema de Stone: derivá
   $\langle U(t)x, U(t)y\rangle$ en $t = 0$.
5. (Papel) Para una matriz hermítica con autovalores $\lambda_a$ y autovectores $v_a$, ¿cuál
   es la medida espectral $\mu_\psi$? Verificá que es una suma de masas puntuales con pesos
   dados por la regla de Born.
6. (Papel) Mostrá que la transformación de Möbius $x \mapsto (x - i)/(x + i)$ manda
   $\mathbb R$ al círculo unidad menos $\{1\}$, y encontrá su inversa.
7. (Para pensar) ¿Por qué la definición de la traza tiene que verificar que no depende de
   la base, si en dimensión finita era automático?
