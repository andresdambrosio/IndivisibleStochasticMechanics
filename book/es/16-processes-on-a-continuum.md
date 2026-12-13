# 16. Procesos sobre un continuo, el oscilador y el espectro completo del hidrógeno

> Código: `IndivisibleStochasticMechanics/Stochastic/Kernel.lean`,
> `IndivisibleStochasticMechanics/Quantum/BornKernel.lean`,
> `IndivisibleStochasticMechanics/Quantum/ContinuumBorn.lean`,
> `IndivisibleStochasticMechanics/Quantum/SharpLimit.lean`,
> `IndivisibleStochasticMechanics/Examples/Oscillator.lean`,
> `IndivisibleStochasticMechanics/Examples/OscillatorPosition.lean`,
> `IndivisibleStochasticMechanics/Examples/Hydrogen.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenGroundState.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenSpectrum.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenContinuum.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenResidual.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenVirial.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenNegative.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenSturmians.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenForms.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenWeights.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenTriangular.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenNormalization.lean`,
> `IndivisibleStochasticMechanics/Examples/HydrogenCompleteness.lean`, y en
> `ForMathlib/Analysis/`: `PointSpectrum`, `HermiteBasis`, `KatoRellich`,
> `MultiplicationOperator`, `FreeHamiltonian`, `FourierIntegrable` y `SchrodingerOperator`

## La idea física

Las partículas reales viven en $\mathbb R^3$, no en un conjunto finito de sitios. Este
capítulo extiende el diccionario estocástico-cuántico a espacios de configuraciones
infinitos, y lo aplica a los dos sistemas que resuelve todo curso de mecánica cuántica: el
oscilador armónico y el átomo de hidrógeno. Tiene tres partes:

1. **Procesos estocásticos sobre un continuo**: las definiciones de Barandes, con las
   matrices reemplazadas por núcleos de Markov.
2. **La regla de Born en espacios infinitos**: de una evolución unitaria a probabilidades
   de transición, primero para numerables configuraciones y después en un continuo, donde
   aparece un obstáculo genuinamente nuevo.
3. **Los ejemplos**: el oscilador y el hidrógeno, con sus hamiltonianos construidos como
   operadores autoadjuntos con las herramientas del capítulo 15.

## 1. Procesos sobre un continuo

Cuando hay infinitas configuraciones, una matriz de transición $\Gamma_{ij}$ deja de tener
sentido: la probabilidad de caer en un punto exacto suele ser cero. En cambio, asignamos
probabilidades a *regiones*.

**Definición (núcleo de Markov).** Un núcleo de Markov $\Gamma$ le asigna a cada
configuración inicial $x$ una medida de probabilidad $\Gamma(x)$; el número $\Gamma(x)(A)$
es la probabilidad de terminar en la región $A$ habiendo empezado en $x$.

Es la versión continua de una columna de una matriz estocástica: no negativa, y con masa
total uno. La multiplicación de matrices se vuelve **composición de núcleos**, "ir a $y$
con $\Gamma$, después a $A$ con $\Delta$, y sumar sobre $y$":

$$(\Delta \circ \Gamma)(x)(A) = \int \Delta(y)(A)\; \Gamma(x)(dy).$$

Mathlib tiene todo esto (`ProbabilityTheory.Kernel`, con la composición `∘ₖ`). Las
definiciones de Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) se trasladan
palabra por palabra:

- un **proceso con núcleos** es una familia de núcleos de Markov $\Gamma(t)$ para $t \ge 0$
  con $\Gamma(0) = \mathrm{id}$, el núcleo que se queda quieto;
- $t'$ es un **evento de división** si $\Gamma(t) = \Delta(t) \circ \Gamma(t')$ para ciertos
  núcleos de Markov $\Delta(t)$, para todo $t \ge t'$.

¿Es la generalización correcta? Una prueba: en un espacio finito no debería decir nada
nuevo. Todo proceso finito da un proceso con núcleos, cuyo núcleo pone masa $\Gamma_{ij}$ en
el punto $i$ partiendo de $j$.

**Teorema.** *En un espacio finito, $t'$ es un evento de división del proceso con núcleos
exactamente cuando lo es del proceso matricial.*

La demostración es un diccionario. En un espacio finito, componer núcleos es multiplicar sus
matrices, $(\eta \circ \kappa)(j)(\{i\}) = \sum_k \eta(k)(\{i\})\,\kappa(j)(\{k\})$, y los
núcleos de Markov corresponden a las matrices estocásticas. Así, todo lo demostrado para
procesos finitos, por ejemplo la indivisibilidad del qubit, vale sin cambios para sus
versiones con núcleos.

El ejemplo continuo más simple es el movimiento uniforme en la recta: $x \mapsto x + vt$, un
núcleo determinista. Es divisible, con $\Delta(t)$ la traslación en $v(t - t')$.

## 2. La regla de Born en espacios infinitos

### Numerables configuraciones

Con una base de Hilbert $(e_i)$ indexada por las configuraciones, la correspondencia de
Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)) lee las probabilidades de
transición de una evolución unitaria igual que en el capítulo 5:

$$\Gamma_{ij}(t) = |\langle e_i, U(t) e_j\rangle|^2.$$

Ahora las configuraciones pueden ser infinitas numerables (niveles de energía, sitios de
una red). Para una unitaria $V$, Parseval da
$\sum_i |\langle e_i, V e_j\rangle|^2 = \|V e_j\|^2 = 1$ y
$\sum_j |\langle e_i, V e_j\rangle|^2 = \|V^\dagger e_i\|^2 = 1$, así que la matriz infinita
es doblemente estocástica. Una evolución unitaria con $U(0) = 1$, por ejemplo la que da el
teorema de Stone a partir de un hamiltoniano autoadjunto (capítulo 15), define entonces un
proceso estocástico generalizado.

### Un continuo: el obstáculo

En un continuo como $\mathbb R$ la fórmula no se traslada directamente. Querríamos un
núcleo integral $\Theta(x,y)$, "la amplitud de ir de $y$ a $x$", con $|\Theta(x,y)|^2$ una
densidad de probabilidad en $x$. Pero $\Theta(\cdot, y)$ es formalmente $U\delta_y$, y el
estado de posición $\delta_y$ no está en $L^2$ (capítulo 15, sección 1), así que la
normalización $\int|\Theta(x,y)|^2dx = 1$ no puede valer exactamente. Para la transformada
de Fourier, por ejemplo, $|\Theta|^2$ es constante, y su integral en $x$ es infinita.

### Núcleos de Born localizados

Lo que sí funciona es reemplazar el punto exacto $y$ por un estado localizado cerca de él.
Para una unitaria $V$ sobre $L^2(X,\mu)$ y una familia continua de vectores unitarios
$\varphi_y$ concentrados cerca de $y$ (por ejemplo, gaussianas angostas centradas en $y$),
el **núcleo de Born localizado** es

$$\Gamma(A \mid y) = \int_A |(V\varphi_y)(x)|^2\,d\mu(x):$$

"preparar el sistema cerca de $y$, evolucionarlo, y preguntar la probabilidad de
encontrarlo en $A$".

**Teorema.** *El núcleo de Born localizado es un núcleo de Markov.* En un espacio numerable
con estados puntuales exactos $\varphi_y = \delta_y$ devuelve los pesos de Born de arriba.
En un espacio sin átomos, como $\mathbb R$ con la medida de Lebesgue, no pone masa en ningún
punto, así que **nunca** es el núcleo identidad.

O sea que en $t = 0$ el proceso arranca desde la dispersión $|\varphi_y|^2\,d\mu$ y no desde
$y$ mismo. Esta formulación, y la obstrucción, son nuestras.

### No hay límite puntual

¿Podríamos al menos tomar un límite, achicando los estados localizados a puntos? Para la
partícula libre $H_0 = -\tfrac12\frac{d^2}{dx^2}$ la respuesta es no. Tomemos el estado
gaussiano $\varphi_\beta \propto e^{-\pi\beta x^2}$ centrado en $0$, de ancho
$1/\sqrt{4\pi\beta}$, y hagamos $\beta \to \infty$. En el espacio de Fourier la evolución libre
multiplica por la fase $e^{-2\pi^2 i t\xi^2}$, y la transformada de Fourier de una gaussiana es
una gaussiana, así que el estado evolucionado vuelve a ser una gaussiana: con
$B = 1/\beta + 2\pi i t$,

$$e^{-itH_0}\,e^{-\pi\beta x^2} = \beta^{-1/2}B^{-1/2}\,e^{-\pi x^2/B}.$$

Como $|B| \ge 2\pi t$ y $\operatorname{Re}(1/B) > 0$, la densidad normalizada es a lo sumo
$1/(\pi t\sqrt{2\beta})$ en todo punto. Entonces la probabilidad de encontrar la partícula en
un conjunto $A$ de longitud finita es a lo sumo $|A|/(\pi t\sqrt{2\beta})$, que tiende a $0$.

**Teorema (no hay límite puntual).** *Para la partícula libre en cualquier instante $t > 0$,
las probabilidades de Born $\Gamma_\beta(t)(A \mid 0)$ de todo conjunto de longitud finita
tienden a $0$ a medida que la gaussiana inicial se afina.*

Cada $\Gamma_\beta(t)(\cdot\mid 0)$ es una medida de probabilidad, y sin embargo todo conjunto
acotado pierde toda su masa: la probabilidad se escapa al infinito, y ningún núcleo de Markov
es el límite. Una posición inicial más nítida significa una distribución de momentos más
ancha, y por lo tanto una dispersión más rápida: el principio de incertidumbre en acción. Así
que en un continuo los estados localizados no se pueden sacar. La dispersión libre de paquetes
gaussianos es de libro de texto; su uso como un no-go para el límite puntual de los núcleos de
Born localizados es nuestro. Para pasar entre la transformada de Fourier en $L^2$ y la
integral de Fourier probamos que coinciden en $L^1 \cap L^2$ (Mathlib lo tenía solo para
funciones de Schwartz).

## 3. El oscilador armónico

### En la base de números

En la representación de números, el oscilador vive en un espacio de Hilbert con una base de
Hilbert $(e_n)_{n\ge 0}$ de estados de número, y $H e_n = \omega(n + \tfrac12) e_n$. $H$ no
es acotado, así que hay que decir en qué dominio es autoadjunto. Evitamos calcular su
adjunto usando la recíproca del teorema de Stone (capítulo 15, sección 5). Las unitarias
diagonales $e^{-itH} e_n = e^{-it\omega(n+1/2)} e_n$ forman un grupo unitario fuertemente
continuo: la continuidad fuerte es convergencia dominada para
$\sum_n |e^{-it\lambda_n} - 1|^2|x_n|^2$. La recíproca de Stone da entonces el generador
autoadjunto, y cada $e_n$ está en su dominio con el autovalor correcto. La misma
construcción funciona para cualquier sucesión real $\lambda_n$, es decir, para cualquier
hamiltoniano con espectro puramente puntual.

Para la mecánica estocástica indivisible, dos hechos:

- En la base de energía el proceso de Born es trivial, $\Gamma(t) = \mathbb 1$: los estados
  estacionarios nunca saltan (compará con el ejercicio 4 del capítulo 5).
- Después de un período $T = 2\pi/\omega$ la evolución es $e^{-iTH} = -1$, porque
  $e^{-i\pi(2n+1)} = -1$. El signo global desaparece de $|\langle e_i, U e_j\rangle|^2$, así
  que en **toda** base numerable de configuraciones el proceso del oscilador es periódico,
  $\Gamma(t + T) = \Gamma(t)$, y $\Gamma(T)$ es la identidad.

Estas dos observaciones son consecuencias elementales del espectro.

### En el espacio de posiciones

En el espacio de posiciones las configuraciones son los puntos $x \in \mathbb R$ y el espacio
de Hilbert es $L^2(\mathbb R)$. Medimos longitudes en unidades de la longitud del oscilador
$\sqrt{\hbar/m\omega}$. La construcción de arriba solo necesita una base de Hilbert, y las
**funciones de Hermite** son una. Las obtenemos por Gram–Schmidt a partir de
$x^n e^{-x^2/2}$.

Su completitud es clásica (ver por ejemplo Reed y Simon, vol. I, cap. V), y la demostración
formal sigue el argumento habitual. Supongamos que $F \in L^2$ es ortogonal a todas las
$x^n e^{-x^2/2}$. Desarrollamos $e^{ixt}$ en su serie de potencias; la cota
$e^{-x^2/2 + |t||x|}|F(x)|$ es integrable, así que la serie se puede integrar término a
término, y la transformada de Fourier de $e^{-x^2/2}F$ se anula. La unicidad de Fourier da
entonces $F = 0$. Deducimos la unicidad de Fourier de la unicidad de las funciones
características de medidas finitas de Mathlib, aplicada a las partes positiva y negativa.
Así hay un $H$ autoadjunto sobre $L^2(\mathbb R)$ con $H h_n = \omega(n+\tfrac12) h_n$.

**El oscilador como proceso en la recta.** Con los núcleos de Born localizados, el oscilador
tiene un proceso estocástico genuino sobre el continuo. Para toda familia continua de
estados unitarios $\varphi_y$,
$$\Gamma(t)(A \mid y) = \int_A |(e^{-itH}\varphi_y)(x)|^2\,dx$$
es un núcleo de Markov en todo instante. Es periódico con el período clásico,
$\Gamma(t + 2\pi/\omega) = \Gamma(t)$, porque un signo global no cambia las probabilidades
de Born. A diferencia del caso numerable, después de un período el proceso vuelve a
$\Gamma(0)$, que *no* es la identidad: vuelve a la dispersión inicial de los estados
localizados, nunca a posiciones exactas. Estos enunciados sobre el continuo son originales
del proyecto.

### Es el operador diferencial

Hasta acá $H$ está definido por su espectro. También es el operador diferencial de siempre:
las funciones de Hermite son autofunciones de $-\tfrac12 \tfrac{d^2}{dx^2} + \tfrac12 x^2$.
La demostración no necesita ninguna fórmula explícita de los polinomios de Hermite:

1. Sobre $g = p(x)e^{-x^2/2}$ el operador actúa sobre el polinomio como
   $p \mapsto \tfrac12(-p'' + 2xp' + p)$.
2. Ese operador sobre polinomios es simétrico para el producto interno gaussiano
   $\langle p, q\rangle = \int \bar p\,q\,e^{-x^2}dx$, consecuencia de la recursión de
   momentos $2M_{k+2} = (k+1)M_k$ para $M_k = \int x^k e^{-x^2}dx$, que a su vez es una
   integración por partes.
3. No sube los grados. Entonces para el $n$-ésimo polinomio de Gram–Schmidt $q$, la
   diferencia $\tfrac12(-q'' + 2xq' + q) - (n+\tfrac12)q$ tiene grado $< n$ y es ortogonal a
   todo lo de grado $< n$, así que es cero.

De ahí sale que toda $p(x)e^{-x^2/2}$ está en el dominio de $H$ y
$Hg = \omega(-\tfrac12 g'' + \tfrac12 x^2 g)$ ahí. Estas funciones forman además un **core**
(capítulo 15, sección 1): todo $x$ del dominio es límite de sus truncaciones
$\sum_{n \le N}\langle h_n, x\rangle h_n$, y sus imágenes convergen a $Hx$. O sea que $H$ es
exactamente la clausura del operador diferencial sobre ellas.

## 4. El átomo de hidrógeno

En unidades atómicas el hamiltoniano hidrogenoide es
$$H = -\tfrac12\Delta - \frac{\kappa}{r} \qquad\text{sobre } L^2(\mathbb R^3),$$
con $\kappa = Z$ la carga nuclear y $\Delta$ el laplaciano. Kato demostró que es autoadjunto
([Kato, 1951](https://doi.org/10.1090/S0002-9947-1951-0041010-X)). A diferencia del
oscilador, no conocemos de antemano todo su espectro, así que no lo podemos construir a
partir de una base. Necesitamos tres ingredientes:

1. un teorema que diga cuándo la **suma** de un operador autoadjunto y una perturbación
   sigue siendo autoadjunta (Kato–Rellich);
2. el hamiltoniano libre $-\tfrac12\Delta$ como operador autoadjunto;
3. una cota que muestre que $1/r$ es una perturbación suficientemente chica de él.

### Kato–Rellich

La suma de dos operadores no acotados no tiene por qué ser autoadjunta, aunque cada uno lo
sea: los dominios pueden casi no superponerse. El teorema de Kato (Reed y Simon, vol. II,
Thm. X.12) resuelve el caso estándar.

**Teorema (Kato–Rellich).** Sea $A$ autoadjunto y $B$ simétrico con
$\operatorname{dom} A \subseteq \operatorname{dom} B$, y supongamos que
$$\|Bx\| \le a\|Ax\| + b\|x\| \qquad\text{con } a < 1 .$$
Entonces $A + B$ es autoadjunto en $\operatorname{dom} A$.

En palabras: una perturbación "más chica que $A$", salvo un error acotado, no arruina la
autoadjunción. La demostración usa el criterio básico: un $T$ simétrico densamente definido
es autoadjunto en cuanto $\mu \mp iT$ son sobreyectivos para algún $\mu > 0$ (Reed y Simon,
vol. I, Thm. VIII.3). Para $\mu$ grande, el operador $K = cB(\mu - cA)^{-1}$ ($c = \pm i$)
tiene norma a lo sumo $a + b/\mu < 1$, así que $\mu - c(A + B) = (1 - K)(\mu - cA)$ es
sobreyectivo, y $1 - K$ se invierte con la serie de Neumann $\sum_k K^k$.

### El hamiltoniano libre $-\tfrac12\Delta$

El camino de manual (Reed y Simon, vol. I, §VIII.3 y vol. II, §IX.7) es que **en el espacio
de Fourier el laplaciano es un operador de multiplicación**:
$\widehat{\Delta\psi}(\xi) = -(2\pi)^2\|\xi\|^2\hat\psi(\xi)$, con la convención
$\hat\psi(\xi) = \int e^{-2\pi i\langle x,\xi\rangle}\psi(x)\,dx$. Así que necesitamos dos
hechos.

**Los operadores de multiplicación son autoadjuntos.** Para una $f$ real medible, la
multiplicación por $f$ en $\{\psi : f\psi \in L^2\}$ es autoadjunta. Otra vez no calculamos
ningún adjunto: las fases $e^{-itf}$ forman un grupo unitario fuertemente continuo, así que
por la recíproca del teorema de Stone, $i$ por su generador es autoadjunto. Falta
identificar el generador. Si $f\psi \in L^2$, la convergencia dominada con
$|e^{-i\theta} - 1| \le |\theta|$ da $A\psi = -if\psi$. Recíprocamente, en el dominio los
cocientes incrementales convergen en $L^2$; entonces una subsucesión converge en casi todo
punto, y su límite puntual es $-if\psi$, así que $f\psi \in L^2$.

**La transformada de Fourier.** Mathlib da la transformada de Fourier–Plancherel como una
unitaria sobre $L^2(\mathbb R^3)$, y la identidad
$\Delta = -(2\pi)^2\,\mathcal F^{-1}\|\xi\|^2\mathcal F$ sobre las **funciones de
Schwartz**: funciones suaves que, junto con todas sus derivadas, decaen más rápido que
cualquier potencia de $1/|x|$. Las gaussianas son el ejemplo típico.

Juntando todo, $-\tfrac12\Delta$ tiene símbolo $2\pi^2\|\xi\|^2$, la evolución libre es el
grupo de fases de ese símbolo conjugado por $\mathcal F$, y el teorema de Stone da un $H_0$
autoadjunto tal que:

- su dominio es exactamente $\{\psi : \|\xi\|^2\hat\psi \in L^2\}$ (el espacio de Sobolev
  $H^2$, las funciones con dos derivadas en $L^2$);
- actúa como $\widehat{H_0\psi} = 2\pi^2\|\xi\|^2\hat\psi$;
- es igual a $-\tfrac12\Delta$ en toda función de Schwartz.

### Agregar el potencial de Coulomb

Seguimos a Reed y Simon (vol. II, Thm. X.15), que es más general que el hidrógeno: **en
dimensión a lo sumo tres, $H_0 + W$ es autoadjunto en el dominio de $H_0$ para todo
potencial real $W = W_1 + W_2$ con $W_1 \in L^2$ y $W_2$ acotado.** La demostración tiene
cuatro pasos.

1. **Las funciones del dominio de $H_0$ son acotadas.** Si $\hat\psi$ y
   $\|\xi\|^2\hat\psi$ están en $L^2$, entonces $\hat\psi \in L^1$, por Cauchy–Schwarz
   contra $(\gamma + 2\pi^2\|\xi\|^2)^{-1}$. Ese peso está en $L^2$ justamente porque la
   dimensión es a lo sumo tres. Una transformada de Fourier integrable da una función
   acotada, $|\psi(x)| \le \|\hat\psi\|_1$. (Para esto demostramos que en $L^1 \cap L^2$ la
   transformada inversa $L^2$ de Mathlib es la integral de Fourier.) Junto:
   $\|\psi\|_\infty \le c_\gamma(\gamma\|\psi\| + \|H_0\psi\|)$, con
   $c_\gamma = \|(\gamma + 2\pi^2\|\xi\|^2)^{-1}\|_2$.
2. **La constante se puede hacer chica.** $c_\gamma \to 0$ cuando $\gamma \to \infty$, por
   convergencia dominada.
3. **La cota.** $\|W\psi\| \le \|W_1\|_2\|\psi\|_\infty + \sup|W_2|\,\|\psi\|
   \le a\|H_0\psi\| + b\|\psi\|$ con $a = c_\gamma\|W_1\|_2 < \tfrac12$ para $\gamma$
   grande.
4. **Conclusión.** La multiplicación por $W$ es autoadjunta, y por lo tanto simétrica, así
   que se aplica Kato–Rellich.

Para el hidrógeno, $1/r$ se parte en su parte dentro de la bola unidad, que está en
$L^2(\mathbb R^3)$ porque $\int_{r<1} r^{-2}\,d^3x = 4\pi < \infty$, y su parte de afuera,
acotada por $1$.

Las funciones de Schwartz son un core para $H_0$, y la misma cota las hace un core también
para $H_0 + W$: todo estado del dominio es límite de estados suaves y de decaimiento rápido
cuyas energías convergen. (Para aproximar $\psi$, aproximá
$(1 + \|\xi\|^2)\hat\psi \in L^2$ con funciones de Schwartz $v_n$, y tomá la transformada
inversa de $(1 + \|\xi\|^2)^{-1}v_n$.)

**Lo que esto le da a la mecánica estocástica indivisible.** Por el teorema de Stone, $H$
genera una evolución unitaria $U(t)$. Así que para cualesquiera estados normalizados
$\varphi_y$ localizados cerca de cada $y \in \mathbb R^3$, el proceso de Born localizado del
hidrógeno es un núcleo de Markov sobre $\mathbb R^3$ en todo instante. Esta conexión es
nuestra, construida sobre el diccionario de la regla de Born de Barandes.

### El estado fundamental

Para $\kappa > 0$, $e^{-\kappa r}$ está en el dominio de $H$, y
$$He^{-\kappa r} = -\tfrac{\kappa^2}{2}\,e^{-\kappa r}.$$
Es la conocida energía del estado fundamental $-Z^2/2$ hartree de los átomos hidrogenoides.
Los libros de física (por ejemplo Griffiths y Schroeter, §4.2) la obtienen aplicando el
laplaciano radial a $e^{-\kappa r}$. La dificultad en una demostración rigurosa es que
$e^{-\kappa r}$ no es suave en el origen, justo donde $1/r$ es singular. La demostración
tiene cuatro pasos.

1. **Suavizar.** Reemplazamos $e^{-\kappa r}$ por
   $g_\varepsilon = e^{-\kappa\sqrt{r^2+\varepsilon^2}}$, que es suave. Integrando por
   partes dos veces contra una función de Schwartz $\chi$ queda
   $\int g_\varepsilon\,\Delta\chi = \int(\Delta g_\varepsilon)\,\chi$.
2. **Hacer $\varepsilon \to 0$.** La cota $|\Delta g_\varepsilon| \le \kappa^2 + (d+1)\kappa/r$
   vale uniformemente en $\varepsilon$, y $\chi/r$ es integrable en dimensión $d \ge 2$. Así
   que la convergencia dominada da
   $\int e^{-\kappa r}\Delta\chi = \int e^{-\kappa r}(\kappa^2 - (d-1)\kappa/r)\,\chi$. En
   $\mathbb R^3$ el término $2\kappa/r$ cancela exactamente el término de Coulomb.
3. **La ecuación de autovalores en forma débil.** Por lo tanto
   $\langle e^{-\kappa r}, H\varphi\rangle = -\tfrac{\kappa^2}{2}\langle e^{-\kappa r},
   \varphi\rangle$ para toda $\varphi$ de Schwartz. Como las funciones de Schwartz son un
   core, vale para toda $\varphi$ del dominio.
4. **Autoadjunción.** Eso hace de $e^{-\kappa r}$ un vector del dominio de
   $H^\dagger = H$, con $He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$.

En el paso 4 es donde la autoadjunción, y no la mera simetría, rinde: una ecuación que vale
"contra toda función de prueba" se vuelve una ecuación en el dominio.

### Los niveles de Bohr

Para todo $n \ge 1$, la función $\psi_n = e^{-\kappa r/n}(x + iy)^{n-1}$ está en el dominio
de $H$, y
$$H\psi_n = -\frac{\kappa^2}{2n^2}\,\psi_n.$$
Son las energías de Bohr $-Z^2/2n^2$ hartree. $\psi_n$ es la autofunción de libro con
$l = m = n - 1$ (Griffiths y Schroeter, §4.2). No rehacemos el suavizado: dos observaciones
lo reducen al estado fundamental.

1. **$z = x + iy$ es armónica, y también sus potencias**, porque $\partial_x z = 1$,
   $\partial_y z = i$ y $1 + i^2 = 0$. Así que para $\chi$ de Schwartz,
   $\Delta(z^l\chi) = z^l\Delta\chi + 2l\,z^{l-1}(\partial_x + i\partial_y)\chi$.
2. **Una integración por partes contra $e^{-\kappa r}$**,
   $\int e^{-\kappa r}\,\partial_v\chi = \int \kappa e^{-\kappa r}\,\frac{x\cdot v}{r}\,\chi$,
   demostrada con el mismo suavizado del paso 1 de arriba. Como $\partial_x + i\partial_y$
   anula a $z$, convierte el término cruzado en $\kappa\int e^{-\kappa r}z^l\chi/r$.

Aplicando la identidad del estado fundamental a la función de Schwartz $z^l\chi$ queda
$$\int e^{-\kappa r}z^l\,\Delta\chi = \int e^{-\kappa r}\Big(\kappa^2 -
\frac{2\kappa(l+1)}{r}\Big)z^l\chi.$$
Con $\kappa/n$ en lugar de $\kappa$ y $l = n - 1$, el término $2\kappa/r$ vuelve a cancelar
el de Coulomb, y queda $-\kappa^2/2n^2$. Los pasos 3 y 4 siguen sin cambios.

### El fondo del espectro

**Teorema.** *$H \ge -\kappa^2/2$: $\operatorname{Re}\langle\psi, H\psi\rangle \ge
-\tfrac{\kappa^2}{2}\|\psi\|^2$ para todo $\psi$ del dominio.* Junto con el estado
fundamental, esto hace de $-\kappa^2/2$ la energía más baja.

La demostración completa un cuadrado. Para $\varphi$ de Schwartz,
$$\langle\varphi, H\varphi\rangle + \frac{\kappa^2}{2}\|\varphi\|^2 =
\frac12\int\sum_i\Big|\partial_i\varphi + \kappa\,\frac{x_i}{r}\,\varphi\Big|^2 \ge 0.$$
Al desarrollar el cuadrado, el término cruzado es
$\kappa\sum_i\int\frac{x_i}{r}\,\partial_i|\varphi|^2$, y vale $-2\kappa\int|\varphi|^2/r$
porque $\Delta r = 2/r$. Esa identidad nos hace falta solo en forma débil,
$\sum_i\int\frac{x_i}{r}\partial_i\chi = -2\int\chi/r$, y sale gratis de las identidades del
estado fundamental: valen para todo $\kappa > 0$, y dividiendo por $\kappa$ y haciendo
$\kappa \to 0$ se obtiene. El campo $-\kappa x/r$ es $\nabla\log e^{-\kappa r}$, así que esta
es la sustitución por el estado fundamental, un truco estándar en física; la formalización
es nuestra. La desigualdad pasa de las funciones de Schwartz a todo el dominio porque son un
core.

### El espectro continuo

**Teorema.** *Todo $E \ge 0$ es un autovalor aproximado de $H$: para todo
$\varepsilon > 0$ hay un vector unitario $\psi$ en el dominio con
$\|H\psi - E\psi\| < \varepsilon$.* Así que $[0,\infty)$ está en el espectro: si $H - E$
tuviera inversa acotada $R$, sería $1 = \|\psi\| \le \|R\|\,\|(H - E)\psi\| <
\|R\|\varepsilon$ para todo $\varepsilon$, lo cual es imposible. Es el criterio de Weyl
(Weyl 1910; Reed y Simon I, Thm. VII.12).

Los estados son los de siempre: una onda plana $e^{ikx}$ con $k = \sqrt{2E}$, bajo una
envolvente extendida sobre una región de tamaño $L$. Físicamente describen un electrón no
ligado que se mueve con energía $E$ lejos del núcleo. Tomamos un bump suave fijo $\beta$ con
soporte en la bola unidad alrededor de $(2,0,0)$ y ponemos
$\psi_L \propto e^{ikx}\beta(x/L)$. Dos estimaciones dan $\|H\psi_L - E\psi_L\| = O(1/L)$:

1. **La parte libre.** $-\tfrac12\Delta(e^{ikx}u) - \tfrac{k^2}{2}e^{ikx}u =
   e^{ikx}\big(-\tfrac12\Delta u - ik\,\partial_x u\big)$. Estirar por $L$ divide
   $\|\Delta u\|$ por $L^2$ y $\|\partial_x u\|$ por $L$, relativo a $\|u\|$.
2. **La parte de Coulomb.** $\beta(x/L)$ se anula en la bola de radio $L$, así que
   $\|(\kappa/r)\psi_L\| \le (|\kappa|/L)\,\|\psi_L\|$.

Alejar el bump del núcleo a medida que se estira evita estimar $1/r^2$ cerca del origen. La
construcción es estándar; la formalización es nuestra.

¿Podrías hacer lo mismo para $E<-\kappa^2/2$? Para todo vector unitario
del dominio, Cauchy–Schwarz y la cota inferior dan

$$\|(H-E)\psi\|\ge\operatorname{Re}\langle\psi,(H-E)\psi\rangle
\ge-\kappa^2/2-E>0.$$

El error no puede tender a cero. `ISM.Hydrogen.exists_hydrogen_residual_bound`
formaliza esta estimación. Entre el estado fundamental y cero la cota deja
de excluir energías. Ahí hace falta otro argumento.

## 5. ¿Hay otras energías?

Trabajamos con $\kappa>0$, sin espín, en las unidades de este capítulo.
Hasta acá exhibimos un estado por nivel y estados de error arbitrariamente
chico para cualquier energía no negativa. Eso deja dos preguntas. ¿Podría
haber otra línea **entre** dos niveles de Bohr? ¿Cuántos estados independientes
dan la **misma** energía?

El resultado para el hamiltoniano de Coulomb es

$$\boxed{\sigma(H)=
\left\{-\frac{\kappa^2}{2n^2}:n=1,2,\ldots\right\}\cup[0,\infty)}.$$

Cada nivel negativo tiene multiplicidad espacial $n^2$. Cero pertenece al
espectro continuo. Como $H$ es autoadjunto, su espectro es real. Para una
energía real, la biyectividad de $H-E$ implica que su inversa es acotada
por el teorema del gráfico cerrado. **Lean verifica el espectro completo y
la multiplicidad espacial.** Primero vamos a ver el argumento con armónicos
esféricos. Después vamos a construir las sturmianas en coordenadas cartesianas,
como lo hace la prueba formal.

### El umbral de ionización

Tomá $H\psi=E\psi$ con $\psi$ normalizable y no nula. Escribí $H=T-W$,
donde $T=-\Delta/2$ y $W=\kappa/r$ es positivo. Siguiendo el argumento de
dilataciones del [teorema del virial de Teschl, teorema 10.3](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=235),
compará $\psi$ con $D_s\psi(x)=\psi(sx)$, para $s>1$. La energía cinética
escala con $s^2$ y el término de Coulomb con $s$. Pasá las derivadas a una
función de prueba y usá la autoadjunción. Al evaluar contra $\psi$ queda

$$E\langle D_s\psi,\psi\rangle =
s^2E\langle D_s\psi,\psi\rangle+
(s^2-s)\langle D_s W\psi,\psi\rangle.$$

Dividí por $s-1$ antes de hacer $s\downarrow1$. La dilatación converge
fuertemente a la identidad en $L^2$. Basta probarlo para funciones de Schwartz
y usar $\|D_s\|=s^{-3/2}\le1$. Obtenemos

$$2E\|\psi\|^2=-\int_{\mathbb R^3}\frac{\kappa}{r}|\psi(x)|^2\,d^3x<0.$$

Esto excluye también $E=0$. Para $E\ge0$, $H-E$ es inyectivo y su imagen
es densa porque el complemento ortogonal es el núcleo del adjunto. Si fuera
sobreyectivo, la inversa sería simétrica en todo el espacio y por lo tanto
acotada. Los vectores unitarios con residuo arbitrariamente pequeño que
construimos antes lo impiden. Es exactamente el criterio de espectro continuo
en términos del operador. La prueba no determina el tipo de medida espectral.

### Por qué debajo de cero solo hay niveles aislados

Imaginá estados normalizados $\psi_j$ con $(H-E)\psi_j\to0$ y $E<0$.
Si $E$ no es autovalor, la imagen de $H-E$ es densa. Entonces
$\langle (H-E)u,\psi_j\rangle\to0$ para todo $u$ del dominio. Por densidad,
$\psi_j$ converge débilmente a cero. Mostremos por qué eso es imposible.

1. Los pares $(\psi_j,H\psi_j)$ están acotados y convergen débilmente a
   cero en el gráfico del operador. En efecto, $H\psi_j=E\psi_j+o(1)$.
2. La condición de Fourier del dominio implica que cada estado tiene un
   representante continuo y acotado. La aplicación desde el gráfico a esos
   representantes es continua por el teorema del gráfico cerrado. Un límite
   uniforme tiene que coincidir casi en todas partes con el límite en $L^2$.
   Así, evaluar en un punto es un funcional continuo del gráfico. Los
   representantes convergen puntualmente a cero con una cota uniforme.
3. En cada bola, $\kappa/r$ es integrable. Por convergencia dominada, la
   contribución de esa bola a $\langle W\rangle$ tiende a cero. Fuera de
   la bola de radio $\kappa/\delta$, la contribución es a lo sumo $\delta$.
   Como $\delta>0$ es arbitrario y $T\ge0$, la energía media no puede
   converger a un número negativo.

Por lo tanto, en ausencia de autovectores hay una cota
$\|(H-E)u\|\ge c\|u\|$ con $c>0$. La imagen es cerrada porque $H$ es
cerrado, y ya era densa. Así, $E$ queda fuera del espectro.

El mismo argumento descarta una sucesión ortonormal de autovectores con
energías que converjan a un número negativo, ya que toda sucesión ortonormal
converge débilmente a cero. Eso prueba multiplicidad finita. Además, en
$[-\kappa^2/2,b]$ con $b<0$ solo caben finitos niveles. Una sucesión de
niveles distintos tendría una subsucesión convergente y sus autovectores
normalizados serían ortogonales. Para comparar con el tratamiento clásico,
ver [Teschl, capítulo 10](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=235).

### Fijar la energía y variar el acoplamiento

Queda la parte más delicada. Fijá **cualquier** $E=-a^2/2$ con $a>0$,
antes de elegir $n$. Usamos las funciones sturmianas de Coulomb
([McCoy y Caprio, sección II](https://arxiv.org/abs/1605.04994)) y los
[armónicos esféricos de Teschl, secciones 10.3 y 10.4](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=241).
Para $0\le\ell<n$ y $-\ell\le m\le\ell$ tomá

$$b_{n\ell m}=C_{n\ell}\,r^\ell e^{-ar}
p_{n-\ell-1}^{(2\ell+1)}(2ar)\,Y_{\ell m}(\omega),
\qquad d_{n\ell m}=b_{n\ell m}/r.$$

Acá $Y_{\ell m}$ son ortonormales en la esfera. Elegí $C_{n\ell}>0$
para que $\int |b_{n\ell m}|^2/r=1$. Para un mismo $n$, los distintos
pares $(\ell,m)$ ya son ortogonales por la parte angular.

El polinomio de Laguerre $p_k^{(\alpha)}(t)=\sum_j c_jt^j$ se normaliza
con $c_0=1$. Al igualar coeficientes obtenés

$$c_{j+1}=\frac{(j-k)c_j}{(j+1)(j+1+\alpha)},\qquad
t p''+(\alpha+1-t)p'+kp=0.$$

La serie termina en grado exactamente $k$. Lean verifica tanto el grado
como la ecuación. Para ver qué hace el laplaciano, escribí $R=r^\ell e^{-ar}p(2ar)$
y usá $\Delta(RY)=(R''+2R'/r-\ell(\ell+1)R/r^2)Y$. Al poner $t=2ar$,
el término radial de $(T+a^2/2)RY$ se reduce a

$$a r^{\ell-1}e^{-ar}
\left[(\ell+1)p-tp''-(2\ell+2-t)p'\right].$$

El corchete vale $(\ell+1+k)p=np$. La identidad se extiende a través del
origen. En una esfera de radio $\epsilon$, $b$ y su derivada radial están
acotados y el área es $4\pi\epsilon^2$, así que los términos de borde de
Green desaparecen. Tanto $b$ como $d$ están en $L^2$, incluso para $\ell=0$.
La identidad débil, el core de Schwartz y la autoadjunción dan $b\in D(H)$ y

$$\boxed{(H+a^2/2)b_{n\ell m}=(an-\kappa)d_{n\ell m}}.$$

### Por qué estas funciones detectan cualquier estado

Si $f\in L^2$ es ortogonal a todos los $d$, fijá $\ell,m$ y llamá $F(r)$
a su coeficiente angular. Por Cauchy–Schwarz, $F\in L^2(r^2\,dr)$. Al
variar $n$ recorremos polinomios de todos los grados con coeficiente
principal no nulo. Por triangularidad, para cada entero $j\ge0$,

$$\int_0^\infty F(r)\,r^{\ell+1+j} e^{-ar}\,dr=0.$$

La función $G(z)=\int_0^\infty F(r)\,r^{\ell+1}e^{-ar}e^{zr}\,dr$
es holomorfa para $\operatorname{Re}z<a$. Sobre cada compacto de ese
semiplano queda un factor de decaimiento exponencial aun después de
multiplicar por cualquier potencia de $r$, y Cauchy–Schwarz permite
derivar bajo la integral. Todas las derivadas en cero se anulan. Por el
teorema de identidad, $G$ se anula en el semiplano. En el eje imaginario
es una transformada de Fourier de una función integrable, extendida por
cero a la semirrecta negativa. La unicidad de Fourier da $F=0$ casi en
todas partes. Por completitud de los armónicos esféricos, $f=0$.

### El espectro y el conteo

Ahora probá la identidad encuadrada contra una autofunción de energía
$-a^2/2$. Por autoadjunción, $(an-\kappa)\langle d_{n\ell m},\psi\rangle=0$.
Si ningún $n$ cumple $an=\kappa$, todos los coeficientes se anulan y por
el argumento anterior $\psi=0$. Así quedan excluidos los niveles extra.

Cuando $an=\kappa$, cada $b_{n\ell m}$ de ese nivel es una autofunción.
Restale a $\psi$ la suma de esos $b$ con coeficientes
$\langle d_{n\ell m},\psi\rangle$. El residuo sigue en el mismo autoespacio.
Los coeficientes de ese nivel se anulan por normalización y ortogonalidad,
y los de los demás niveles por la identidad anterior. Luego el residuo es
cero. La base del autoespacio tiene exactamente

$$\sum_{\ell=0}^{n-1}(2\ell+1)=n^2$$

elementos. Para $n=2$ hay un estado $2s$ y tres $2p$. Con $a=\kappa/2$, el factor
radial del primero es proporcional a $(1-ar)e^{-ar}$, con un nodo en
$r=2/\kappa$. Los tres estados $2p$ comparten el factor $re^{-ar}$ y
difieren en la parte angular. El estado
$e^{-\kappa r/2}(x+iy)$ construido antes es solo uno de esos cuatro.

### Cómo construye Lean las sturmianas

¿Por qué aparecen cuatro estados en el segundo nivel? Podés verlos sin elegir
un eje de cuantización. Fijá $a>0$ y empezá con las cuatro funciones
$x,y,z,r$. Las tres primeras, multiplicadas por $e^{-ar}$, ya resuelven
la ecuación de acoplamiento $2a$. La cuarta necesita una corrección constante.
Para calcularla, escribí $T=-\Delta/2$ y definí $A_a$ por la identidad débil

$$(T+a^2/2)(e^{-ar}P)=\frac{e^{-ar}}{r}A_a P.$$

La ecuación del estado fundamental da $A_a 1=a$. Al derivarla respecto de $a$,
obtenés $A_a r=2ar-1$. Entonces

$$A_a(r-1/a)=2a(r-1/a).$$

Ahí está el estado $2s$. El cero en $r=1/a$ reproduce el nodo que acabamos de
calcular para $a=\kappa/2$. La corrección conserva el término de grado uno.

**El mismo procedimiento funciona en todos los grados.** La ecuación a escala
fija y su peso son los de [McCoy y Caprio, ecuaciones (7)–(9)](https://arxiv.org/pdf/1605.04994#page=7).
Para formalizarlos en este proyecto usamos la siguiente construcción cartesiana.
En grado $k$ escribí cada expresión como $P_k(x,y,z)+rQ_{k-1}(x,y,z)$, con
polinomios homogéneos. Cuando $k=0$ solo está la constante. Basta una potencia
de $r$ porque $r^2=x^2+y^2+z^2$. Al invertir las coordenadas, los dos sumandos
tienen paridades opuestas. Por eso la dimensión total es

$$\binom{k+2}{2}+\binom{k+1}{2}=(k+1)^2.$$

Para separar grados, evaluá en $tx$, dividí por $t^k$ y hacé tender
$t$ a infinito. Sobrevive la parte de grado $k$ y desaparecen las de grado menor.

Fuera del origen, la regla del producto y la homogeneidad dan

$$A_a P=a(k+1)P-\frac{r}{2}\Delta P.$$

El último término tiene grado menor. Para controlar también el origen, Lean
trabaja contra funciones de Schwartz. Parte de las identidades débiles para
$e^{-ar}$, las deriva bajo la integral para obtener las de $re^{-ar}$ y aplica
la regla del producto al multiplicar por cada coordenada. En el paso de
derivación alcanza con mantener la escala por encima de $a/2$ para conservar
una cota integrable. Así se prueba la fórmula triangular sin perder un posible
término concentrado en el origen.

Para resolver $A_a P=a(k+1)P$, corregí los grados inferiores de mayor a menor.
En grado $j<k$ dividís por $a(j+1)-a(k+1)=a(j-k)$, que nunca se anula.
Cada término inicial admite una corrección. Para $n=k+1$ quedan $n^2$
soluciones independientes. Las normalizamos tomando una base ortonormal de
las funciones $b/\sqrt r$ en $L^2$. Eso da exactamente el producto con peso
$1/r$ entre las $b$. Como $H$ es autoadjunto y las funciones de Schwartz
forman un core, la identidad débil da la ecuación en el dominio de $H$. Los índices de
la base cuentan estados. En la construcción cartesiana pueden mezclar
distintos valores de $\ell$ y $m$.

### Qué significa que sean completas

**Fijar $a$ es esencial.** Con esa escala, cambiamos el acoplamiento $an$
al recorrer los niveles. En el átomo físico fijamos $\kappa$ y usamos una
escala distinta $a=\kappa/n$ en cada nivel. La completitud a escala fija
es compatible con que al átomo de acoplamiento fijo le haga falta también
el continuo.

Supongamos que $f\in L^2$ es ortogonal a todas las $b$ de escala fija.
Las correcciones de grado menor permiten recuperar por inducción todos
los momentos de $e^{-ar}f$. Si en cambio $f$ es ortogonal a todas las
duales $d=b/r$, usá la misma inducción con $rP$ para cancelar el denominador.
En ambos casos, para todo polinomio cartesiano $P$,

$$\int_{\mathbb R^3}e^{-ar}P(x)f(x)\,d^3x=0.$$

Como en la [prueba del oscilador](#3-el-oscilador-armónico), queremos
introducir $e^{i w\cdot x}$ mediante su serie. Acá hay una dificultad.
El valor absoluto de las sumas parciales se acota por $e^{\|w\|r}$ y
solo queda decaimiento garantizado para $\|w\|<a$. Pero en ese paso
**se anulan todos los momentos de nuevo**, porque cada término de la
serie multiplica a $P$ por otro polinomio. Para llegar a una frecuencia
arbitraria $\xi$, elegí $N$ con $\|\xi/N\|<a$ y repetí el paso $N$ veces.
La fase acumulada tiene módulo uno. Por eso en cada paso sirve la misma
cota integrable $e^{-(a-\|\xi/N\|)r}|P(x)f(x)|$, por Cauchy–Schwarz.
La transformada de Fourier de $e^{-ar}f$ se anula en todas partes y la
unicidad de Fourier da $f=0$.

En Lean, `Coulomb.complete_family` prueba las dos afirmaciones de completitud
y la relación $d=b/r$ casi en todas partes. `Coulomb.orthogonal_shells`
verifica la ortogonalidad entre niveles con el peso de Coulomb.
`Model.spectrum` combina esta construcción con la clasificación espectral
del mismo operador que realiza `model_nonempty`. La identificación del
espectro y la multiplicidad espacial ya se deducen para todo $\kappa>0$.

## En Lean

| Resultado | Lean |
|---|---|
| procesos con núcleos | `ISM.KernelProcess` |
| procesos finitos como núcleos | `ISM.GenStochasticProcess.isDivisionEvent_toKernel_iff` |
| el movimiento uniforme es divisible | `ISM.KernelProcess.translation_isDivisible` |
| pesos de Born en espacios numerables | `ISM.tsum_bornWeight_col`, `ISM.tsum_bornWeight_row`, `ISM.bornProcess` |
| núcleos de Born localizados | `ISM.isMarkovKernel_localBornKernel`, `ISM.localBornKernel_pointState_singleton`, `ISM.localBornKernel_ne_id` |
| no hay límite puntual (partícula libre) | `ISM.FreeGaussian.freeGroup_gaussLp`, `ISM.FreeGaussian.tendsto_bornMeasure_freeGroup_gaussState`, `MeasureTheory.fourier_toLp_eq_of_integrable` |
| espectro puntual, oscilador | `HilbertBasis.exists_isSelfAdjoint_diag`, `ISM.exists_oscillator` |
| oscilador: trivial en la base de energía, periódico | `ISM.bornKernel_diagOp_self`, `ISM.oscillator_period`, `ISM.oscillator_bornKernel_periodic`, `ISM.oscillator_bornKernel_period` |
| base de Hermite | `hermiteBasis`, `ae_eq_zero_of_moments`, `span_hermiteBasis_Iic`, `ISM.exists_oscillator_position` |
| el oscilador en la recta | `ISM.isMarkovKernel_oscillator_localBornKernel`, `ISM.localBornKernel_neg`, `ISM.oscillator_localBornKernel_periodic`, `ISM.oscillator_localBornKernel_period` |
| el operador diferencial | `hermiteBasis_eigenfunction`, `oscDiff_gPoly`, `inner_polyLp_hermiteOp`, `ISM.exists_oscillator_position_oscDiff`, `HilbertBasis.hasSum_eigen` |
| Kato–Rellich | `LinearPMap.isSelfAdjoint_add`, `LinearPMap.isSelfAdjoint_of_surjective` |
| operadores de multiplicación | `MeasureTheory.exists_isSelfAdjoint_mul`, `MeasureTheory.phaseGroup` |
| hamiltoniano libre | `MeasureTheory.freeGroup`, `MeasureTheory.exists_freeHamiltonian_laplacian` |
| teorema de Kato (X.15) | `MeasureTheory.exists_isSelfAdjoint_freeHamiltonian_add`, `integrable_of_memLp_kinetic`, `Lp.fourierInv_ae_eq_integral`, `tendsto_norm_inv_gamma_add` |
| core de Schwartz | `MeasureTheory.exists_schwartz_tendsto_freeHamiltonian` |
| hidrógeno | `ISM.exists_hydrogen`, `ISM.isMarkovKernel_hydrogen_localBornKernel` |
| estado fundamental | `ISM.Hydrogen.exists_hydrogen_ground_state`, `integral_gsε_mul_laplacian`, `integral_gs_mul_laplacian` |
| niveles de Bohr | `ISM.Hydrogen.exists_hydrogen_excited_states`, `ISM.Hydrogen.laplacian_zmul`, `ISM.Hydrogen.integral_gs_zmul_laplacian` |
| espectro continuo | `ISM.Hydrogen.exists_hydrogen_continuum`, `ISM.Hydrogen.laplacian_pmul`, `ISM.Hydrogen.norm_hydrogen_sub_le` |
| formas homogéneas y correcciones | `Coulomb.layer_dim`, `Coulomb.triangular`, `Coulomb.lift_exists` |
| normalización y dominio | `Coulomb.normalized`, `Coulomb.domain_eq` |
| completitud de ambas familias | `Coulomb.moment_unique`, `Coulomb.complete_family` |
| espectro y multiplicidad espacial | `ISM.Hydrogen.Model.spectrum` |
| cota inferior | `ISM.Hydrogen.exists_hydrogen_lower_bound`, `ISM.Hydrogen.energy_completed_square`, `ISM.Hydrogen.sum_integral_rad_mul_lineDeriv` |

El enunciado de `ISM.exists_hydrogen` muestra cómo encajan las piezas: hay $H_0$ y $H$,
`LinearPMap`s sobre $L^2(\mathbb R^3)$, con $H_0$ autoadjunto, su dominio dado por la
condición de Fourier, y $H_0 = -\tfrac12\Delta$ en las funciones de Schwartz; y lo mismo para
$H$.

## Ejercicios

1. (Papel) Mostrá que la composición de dos núcleos deterministas $x \mapsto f(x)$ y
   $x \mapsto g(x)$ es el núcleo determinista de $g \circ f$.
2. (Papel) Para el movimiento uniforme, verificá $\Gamma(t) = \Delta(t)\circ\Gamma(t')$ con
   $\Delta(t)$ la traslación en $v(t-t')$.
3. (Papel) Demostrá que la matriz de Born numerable de una unitaria es doblemente
   estocástica, usando Parseval.
4. (Papel) Tomá $\varphi_y$ una gaussiana normalizada de ancho $\sigma$ centrada en $y$, y
   $V = 1$. Calculá $\Gamma(A\mid y)$ para $A = (-\infty, y]$. ¿Por qué no es el núcleo
   identidad, por chico que sea $\sigma$?
5. (Papel) Verificá que $h_0 = \pi^{-1/4}e^{-x^2/2}$ cumple
   $-\tfrac12 h_0'' + \tfrac12 x^2 h_0 = \tfrac12 h_0$.
6. (Papel) Demostrá la recursión de momentos $2M_{k+2} = (k+1)M_k$ integrando por partes.
7. (Papel) Calculá $\Delta e^{-\kappa r}$ en $\mathbb R^3$ para $r > 0$ con la fórmula radial
   $\Delta f = f'' + \tfrac{2}{r}f'$, y verificá
   $He^{-\kappa r} = -\tfrac{\kappa^2}{2}e^{-\kappa r}$.
8. (Papel) Mostrá que $\int_{r<1} r^{-2}\,d^3x$ es finita pero $\int_{r<1} r^{-4}\,d^3x$ no.
   ¿Qué dice esto sobre un potencial $1/r^2$?
9. Obtené $p_2^{(1)}$ con la recurrencia. ¿Cuántos nodos radiales fuera
   del origen tiene el estado $3s$?
10. Si un detector registra la energía $-\kappa^2/18$, ¿cuántos estados
    espaciales independientes son compatibles con el resultado? ¿Cuántos tienen $\ell=1$?
11. Recuperá los nueve estados del tercer nivel por el conteo cartesiano.
    ¿Qué relación hace redundante agregar $r^2$ a la lista de monomios?
12. Explicá por qué la existencia del continuo a $\kappa$ fijo es compatible
    con la completitud de las sturmianas a escala fija.
