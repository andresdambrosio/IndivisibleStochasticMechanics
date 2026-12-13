# 18. Computación cuántica, del qubit a Shor

> Código: `IndivisibleStochasticMechanics/Quantum/Circuit.lean`,
> `Quantum/CircuitReadout.lean`, `Examples/DoubleHadamard.lean`,
> `Examples/CircuitGates.lean`, `Examples/BellCircuit.lean`,
> `Quantum/AdaptiveCircuit.lean`, `Examples/DeutschJozsa.lean`,
> `Examples/Grover.lean`, `Examples/Period.lean`,
> `Examples/FourierCircuit.lean`, `Examples/ModularCircuit.lean`,
> `Examples/FourierPeaks.lean`, `Examples/OrderFinding.lean`,
> `Examples/ShorReduction.lean`, `Examples/Shor.lean` y `Examples/Simulation.lean`

Te doy un bit, $0$ o $1$. Lo preparás en un qubit y aplicás dos veces la misma
compuerta. Si leés el qubit al final, recuperás el bit con certeza. Si lo leés
también a mitad de camino, acertás al final solo la mitad de las veces. ¿Cómo
puede la segunda compuerta recuperar una diferencia que parecía haber desaparecido?

## Dos formas de hacer el experimento

Usamos la compuerta de Hadamard del [capítulo 11](11-composite-systems.md)
([Nielsen y Chuang, caps. 1 y 4](https://doi.org/10.1017/CBO9780511976667)).
Acá $H$ es una compuerta. En el [capítulo 6](06-indivisible-qubit.md)
usábamos la misma letra para el hamiltoniano.

$$H=\frac{1}{\sqrt{2}}\begin{pmatrix}1&1\\1&-1\end{pmatrix},
\qquad H^2=I.$$

La primera compuerta produce $(|0\rangle+|1\rangle)/\sqrt{2}$ si entra $0$
y $(|0\rangle-|1\rangle)/\sqrt{2}$ si entra $1$. Medir en la base de
configuraciones da las mismas probabilidades en ambos casos. El signo relativo
es distinto. La segunda Hadamard convierte esa diferencia en una lectura.

Seguí las dos amplitudes que llevan de $0$ a $1$. Si no hay registro
intermedio, se suman antes de calcular la probabilidad,

$$P(1\mid 0)=|H_{10}H_{00}+H_{11}H_{10}|^2
=\left|\tfrac12-\tfrac12\right|^2=0.$$

Si un aparato registra el bit intermedio en dos estados distinguibles, al
ignorar el puntero quedan dos probabilidades que se suman. Es la regla que
demostramos en el [capítulo 10](10-collapse-and-decoherence.md).

$$P_{\mathrm{med}}(1\mid 0)=|\tfrac12|^2+|-\tfrac12|^2=\tfrac12.$$

| Protocolo | Probabilidad final de 0 si entra 0 | Probabilidad final de 0 si entra 1 |
|---|---:|---:|
| Dos Hadamard sin registro | 1 | 0 |
| Registro ideal intermedio, lectura descartada | 1/2 | 1/2 |
| Sortear un bit según las probabilidades de cada compuerta | 1/2 | 1/2 |

En el [capítulo 1](01-motivation.md) la evolución sin medición intercambiaba
las entradas. Acá las devuelve intactas. En ambos casos, las probabilidades
intermedias por sí solas perdieron una distinción que reaparece al final.

## ¿Podría funcionar otra regla estocástica?

Escribí $B(U)_{ij}=|U_{ij}|^2$. La [correspondencia de Barandes](https://arxiv.org/abs/2302.10778)
aplicada a las compuertas acumuladas da tres matrices,

$$\Gamma_0=I,\qquad \Gamma_1=B(H)=J=\frac12
\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad \Gamma_2=B(HH)=I.$$

Probar que $J^2=J$ descarta la simulación compuerta por compuerta. Para
descartar **cualquier** regla sobre el bit intermedio, fijate en las columnas.
En $\Delta J$ son iguales para toda matriz $\Delta$. En $I$ son distintas.
Por eso ninguna regla común a las dos entradas puede satisfacer $\Delta J=I$.
Si te permitieran recordar el bit inicial, podrías devolverlo directamente.
Ese simulador tendría memoria adicional.

## Del circuito al proceso

En Lean una lista guarda las compuertas en el orden de ejecución. Después de
$k$ pasos la primera compuerta actúa a la derecha del producto,

$$U_0=I,\qquad U_k=G_k\cdots G_1,\qquad \Gamma_k=B(U_k).$$

Para usar el reloj real del [capítulo 4](04-indivisible-processes.md)
mantenemos fijo cada producto hasta el siguiente entero y el último para
siempre. Es una convención para estudiar los cortes entre compuertas.
La dinámica dentro de una compuerta queda fuera de este modelo.
`Circuit.division_iff` prueba que basta verificar las factorizaciones en
los cortes enteros posteriores. Cada corte puede usar su propia matriz.

## Cuánto falla la mejor simulación

Aplicá una Hadamard a cada uno de $n$ qubits en paralelo. Repetí la capa.
Hay $N=2^n$ entradas posibles. Por la regla del producto del capítulo 11,
después de la primera capa todas las columnas son uniformes. La segunda
capa devuelve la entrada completa.

Calculemos el [defecto de división](10-collapse-and-decoherence.md) en el
corte entre capas. Cualquier procesamiento del registro intermedio da una
misma distribución $q$ para todas las entradas. Si la entrada era $j$, el
resultado correcto está concentrado en $j$. La distancia de variación total
es la probabilidad de errar,

$$d_{\mathrm{TV}}(\delta_j,q)=\tfrac12\left(1-q_j+\sum_{i\ne j}q_i\right)=1-q_j.$$

Alguna coordenada de $q$ vale a lo sumo $1/N$. Por tanto, el peor error es
al menos $1-1/N$. Dejar la distribución uniforme alcanza esa cota. Entre
las capas basta la identidad y después de la segunda nada cambia. Esto
resuelve también el supremo sobre todos los tiempos posteriores,

$$\boxed{\delta(1)=1-\frac{1}{2^n}}.$$

Para un qubit el defecto es $1/2$. Para diez ya es $1023/1024$. Sin embargo,
un simulador que conoce este circuito puede devolver la entrada sin calcular
amplitudes. **Un defecto cercano a uno es compatible con una simulación
clásica sencilla.** La dificultad de simular circuitos generales sigue abierta.
Para comparar, [Aaronson y Gottesman](https://arxiv.org/abs/quant-ph/0406196)
estudian simulación eficiente para toda una familia de circuitos estabilizadores.

## Una fase que se vuelve visible

Insertá entre las Hadamard una compuerta que cambia la fase de $|1\rangle$.

$$P_\theta=\operatorname{diag}(1,e^{i\theta}),\qquad B(P_\theta)=I.$$

Si entra $0$, justo antes de la segunda Hadamard seguís teniendo mitad y
mitad para cualquier ángulo. Seguí ahora las amplitudes hasta el final.

$$\frac{|0\rangle+e^{i\theta}|1\rangle}{\sqrt2}
\xrightarrow{H}
\frac{1+e^{i\theta}}{2}|0\rangle+
\frac{1-e^{i\theta}}{2}|1\rangle.$$

$$P(0\mid 0)=\left|\frac{1+e^{i\theta}}2\right|^2
=\frac{1+\cos\theta}{2}.$$

Si un aparato registra el bit en la base de configuraciones justo antes de
la última $H$, cada alternativa da $0$ con probabilidad $1/2$. Al descartar
el registro desaparece la dependencia con el ángulo.

| Ángulo | Retorno sin registro | Retorno con registro |
|---|---:|---:|
| $0$ | 1 | 1/2 |
| $\pi/2$ | 1/2 | 1/2 |
| $\pi$ | 0 | 1/2 |

En particular, $P_\pi=Z$ y $HZH=X$. La fase cambia el circuito que devuelve
el bit por uno que lo invierte. Conocer las tres matrices de probabilidades
de las compuertas por separado no alcanza para distinguir esos circuitos.

## ¿Qué pasa si leés solo parte del registro?

Para aplicar una compuerta a un qubit, separá su etiqueta del resto de la
cadena. La compuerta actúa sobre ese bit y deja los demás intactos. Podés
hacer lo mismo con dos posiciones distintas, aunque estén lejos entre sí.

Prepará la entrada visible $j$ y los qubits auxiliares en $0$. Llamá $U$ al
primer bloque, que incluye la preparación, y $W$ al segundo. Para obtener
la probabilidad de leer $i$, sumá sobre las salidas auxiliares $e$.

$$P(i\mid j)=\sum_e |(WU)_{(i,e),(j,0)}|^2.$$

¿Cuándo da lo mismo multiplicar las matrices de probabilidades de los dos
bloques? Para esta entrada y esta salida, exactamente cuando la interferencia
total del [capítulo 6](06-indivisible-qubit.md) se anula al sumar,

$$\sum_e \big[B(WU)-B(W)B(U)\big]_{(i,e),(j,0)}=0.$$

El producto usa los registros **completos** en el corte. Descartar los
auxiliares antes de aplicar $W$ podría perder información que $W$ utiliza.
La suma puede anularse incluso si algunos términos son distintos de cero.

## El par de Bell visto de a un bit

Volvamos al [capítulo 11](11-composite-systems.md). Aplicá $H$ al primer
bit y después CNOT, que invierte el segundo si el primero vale $1$.

$$|00\rangle \xrightarrow{H\otimes I}
\frac{|00\rangle+|10\rangle}{\sqrt2}
\xrightarrow{\mathrm{CNOT}}
\frac{|00\rangle+|11\rangle}{\sqrt2}.$$

Para leer ambos bits en la base $Z$, leelos directamente. Para leerlos
en la base $X$, aplicá primero $H$ a cada uno. La marca ✓ indica que justo
después de CNOT un aparato registró ambos bits en $Z$ y descartamos su lectura.

| Base final | Registro intermedio | 00 | 01 | 10 | 11 |
|---|---|---:|---:|---:|---:|
| Z | — | 1/2 | 0 | 0 | 1/2 |
| Z | ✓ | 1/2 | 0 | 0 | 1/2 |
| X | — | 1/2 | 0 | 0 | 1/2 |
| X | ✓ | 1/4 | 1/4 | 1/4 | 1/4 |

En la base $X$, ¿qué cambia si mirás solo el primer bit? Para obtener
$0$ sumás las columnas $00$ y $01$. Sin registro ganás $1/4$ en la primera
y perdés $1/4$ en la segunda. El resultado sigue siendo $1/2$. Para detectar
el efecto del registro, compará los dos bits. Sin registro siempre coinciden
y con registro coinciden la mitad de las veces.

## Cuando la operación siguiente depende de lo que leíste

Prepará $|+\rangle$, medí en la base de configuraciones y aplicá $X$ solo si
leíste $1$. Al final siempre obtenés $0$. Si conservás el registro, distinguís
dos historias de probabilidad $1/2$ cada una. Si lo borrás, queda una única
salida segura. ¿Qué pasaría si borraras el registro *antes* de decidir si aplicás $X$?

Usamos la descripción por operadores de Kraus de
[Nielsen y Chuang, caps. 2 y 8](https://doi.org/10.1017/CBO9780511976667).
En cada nodo elegimos una familia con $\sum_a K_a^\dagger K_a=I$.
El resultado $a$ selecciona el próximo nodo. Una compuerta unitaria es el
caso con una sola rama. Para el registro completo $r$, multiplicá los
operadores de esa rama en orden de aplicación, con el primero a la derecha.

$$P(r,i\mid j)=|(K_r)_{ij}|^2,\qquad
P(i\mid j)=\sum_r P(r,i\mid j).$$

En `Quantum/AdaptiveCircuit`, `Plan.evolve_eq` demuestra por inducción que
actualizar la matriz de densidad sin normalizar en cada nodo da
$K_r\rho K_r^\dagger$. Así conservamos el peso de la rama incluso cuando es
cero. `Plan.complete` prueba la normalización y `Plan.joint` da la primera
igualdad. Si varios índices representan un mismo resultado visible, sumá sus
probabilidades. La fórmula se refiere a registros producidos físicamente.

## Deutsch–Jozsa en una consulta

Te prometen que $f$ es constante o que vale $1$ en exactamente la mitad de
las $N=2^n$ entradas, con $n\ge1$. Usá el oráculo de fase
$O_f|x\rangle=(-1)^{f(x)}|x\rangle$. Prepará la cadena de ceros, aplicá una
capa de Hadamard, consultá una vez y deshacé la capa. Siguiendo a
[Cleve y colaboradores](https://arxiv.org/abs/quant-ph/9708016), la amplitud
de volver a la cadena inicial es

$$\frac1N\sum_x(-1)^{f(x)}.$$

Si $f$ es constante, vale $1$ o $-1$. Si está balanceada, se anula.
`Examples/DeutschJozsa` prueba que las probabilidades en $\Gamma_3$ son
respectivamente $1$ y $0$. Contamos una invocación del oráculo de fase.
Con consultas clásicas de valores, $N/2$ respuestas iguales todavía admiten
ambas promesas. Una más decide el caso en el peor escenario determinista.
Si aceptás error, con $q$ muestras independientes y uniformes la probabilidad
de que una función balanceada parezca constante es $2^{1-q}$ para $q\ge1$.

## Grover a mano

Buscamos una entrada marcada entre $N$ cadenas, de las cuales $M$ están
marcadas, con $0<M<N$. En el algoritmo de
[Grover](https://arxiv.org/abs/quant-ph/9605043), una consulta invierte el
signo de las amplitudes marcadas. Después reflejamos todas las amplitudes
alrededor de su media, $w_i\mapsto 2\bar w-w_i$.

Probá con cuatro entradas y una marca en $10$.

| Paso | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| Preparación uniforme | 1/2 | 1/2 | 1/2 | 1/2 |
| Oráculo | 1/2 | 1/2 | −1/2 | 1/2 |
| Reflexión | 0 | 0 | 1 | 0 |

Después del oráculo la media es $1/4$. Para $10$, la amplitud final es
$2(1/4)-(-1/2)=1$. Si registrás la cadena completa justo después del
oráculo, las cuatro alternativas quedan con peso $1/4$. Al ignorar ese
registro, cualquier continuación unitaria conserva la distribución uniforme
porque cada fila de $B(U)$ suma uno. El éxito baja de $1$ a $1/4$.

Para generalizar, medí las amplitudes en unidades de $1/\sqrt N$ y llamá
$a,b$ a los valores marcado y sin marcar. Escribí $p=M/N=\sin^2\theta$,
con $0<\theta<\pi/2$. La media tras la consulta es $\mu=-pa+(1-p)b$.
Una ronda transforma $(a,b)$ en $(2\mu+a,2\mu-b)$. Al sustituir
$(a,b)=(\sin\alpha/\sin\theta,\cos\alpha/\cos\theta)$, la ronda suma
$2\theta$ a $\alpha$. Partimos de $\alpha=\theta$. Al sumar los cuadrados
sobre las $M$ salidas marcadas obtenemos

$$P_k=p\,a_k^2=\sin^2((2k+1)\theta).$$

`Examples/Grover` prueba la reducción desde el vector completo y esta ley
en `marked`. Elegí $k=\lfloor\pi/(4\theta)\rfloor$. El ángulo final queda
a lo sumo a $\theta$ del primer máximo, así que el éxito es al menos $1-p$.
Para una marca, $\sin\theta=1/\sqrt N\le\theta$, y bastan a lo sumo
$(\pi/4)\sqrt N$ consultas. La cuenta excluye el costo de construir el oráculo.

## De los picos de Fourier a un factor

En la búsqueda de período de [Shor](https://arxiv.org/abs/quant-ph/9508027),
supongamos que, tras leer el segundo registro, quedan $m$ entradas
equiprobables $a+jr$ en el primero, todas dentro de $0,\ldots,N-1$.
Para una raíz primitiva $\zeta$ de orden $N$, la probabilidad del índice $k$ es

$$P(k)=\frac1{Nm}\left|\zeta^{ak}\sum_{j=0}^{m-1}(\zeta^{rk})^j\right|^2.$$

Si $N=rm$, la suma geométrica se anula salvo en los múltiplos de $m$,
donde $P(k)=1/r$. Por ejemplo, para $N=16$ y $r=4$ obtenés $0,4,8,12$.
La lectura $8$ da $8/16=1/2$ y pierde el denominador $4$. Incluso con
picos exactos podés necesitar repetir.

`Examples/Period` verifica la suma de Fourier recursiva por índices pares
e impares y los picos exactos. Para otros tamaños, `aligned` garantiza
$P(k)\ge m/(4N)$ si cada término de la suma tiene parte real al menos
$1/2$. `factor` verifica el paso clásico para un módulo $D$. Si
$x^2\equiv1\pmod D$ y $x\not\equiv\pm1\pmod D$, entonces
$\gcd(D,x-1)$ es un divisor propio mayor que uno. Por ejemplo, para
$D=15$, $2$ tiene orden $4$ y $x=2^{4/2}=4$ da el factor $3$.

¿Qué pasa si el período no divide a $N$? Escribí $\zeta^{rk}=e^{i\delta}$.
Si $m|\delta|\le\pi$, `near_bin` da $P(k)\ge4m/(\pi^2N)$ al acotar el
módulo de la suma geométrica con el seno. Para una fracción reducida $q$
de denominador $d$, si $N>d^2$ y $|k/N-q|\le1/(2N)$, el teorema de
Legendre asegura que $q$ aparece entre los convergentes de $k/N$.
`recover` usa esa prueba de Mathlib para recuperar $d$. Solo cuando el
numerador original es coprimo con $r$ tenemos $d=r$.

## Shor cuando los picos caen entre dos casillas

Probá con $D=21$ y base $a=2$. Las potencias módulo $21$ dan
$1,2,4,8,16,11,1,\ldots$ El **orden** es $r=6$, el menor exponente
positivo que nos devuelve al uno. Con diez qubits en el registro del exponente,
$N=1024$ y el primer
pico después de cero cae en $1024/6=170{,}66\ldots$ ¿Qué podés hacer con
una lectura entera como $171$?

Los primeros convergentes de $171/1024$ son $0$, $1/5$ y $1/6$.
Probá los denominadores. $2^5$ deja resto $11$ y $2^6$ deja resto $1$.
Con $r=6$ calculás $\gcd(21,2^3-1)=7$. El teorema `twenty_one` verifica
esa lectura concreta. Todavía hay que justificar por qué una lectura útil
es suficientemente probable y cómo elegir la base sin conocer los factores.

### El circuito de Fourier y el orden de los cables

Seguimos a [Shor, sección 4](https://arxiv.org/pdf/quant-ph/9508027#page=13)
y a [Cleve, Ekert, Macchiavello y Mosca, secciones 4 a 6](https://arxiv.org/pdf/quant-ph/9708016#page=8).
Ahora $d$ denota la cantidad de bits de $D$, $n=2d$ y $N=2^n>D^2$.
El cable cero lleva el bit menos significativo. Con signo positivo, la
transformada cuántica de Fourier (QFT) tiene entradas

$$F_{kj}=\frac{1}{\sqrt N}\exp(2\pi i jk/N).$$

Para ver cómo se arma, escribí la entrada como $j=b+2u$ y la salida como
$k=v+(N/2)c$, con $b,c$ bits. Si $\zeta_N=e^{2\pi i/N}$, entonces

$$\zeta_N^{jk}=(-1)^{bc}\,\zeta_N^{bv}\,\zeta_{N/2}^{uv}.$$

Primero aplicá la transformada más chica a los bits altos de la entrada.
Cada bit de $v$ aporta una fase controlada por ese bit y por $b$. Finalmente,
un Hadamard produce el signo $(-1)^{bc}$ y el factor $1/\sqrt2$.
El bit $c$ sale en el cable bajo y tiene peso $N/2$. Por eso al terminar
la recursión invertimos el orden de los cables. `qft_eq` verifica cada
entrada de la matriz resultante.

### Por qué hay que limpiar el registro auxiliar

La actualización clásica de `modPow_eq`, $y\mapsto y^2a^b$, puede perder información.
En el circuito de [exponenciación modular de Shor](https://arxiv.org/pdf/quant-ph/9508027#page=8)
precalculamos por cuadrados sucesivos las constantes $c_i=a^{2^i}\bmod D$.
Si el bit $i$ del exponente vale uno, multiplicamos por $c_i$. Como
$\gcd(a,D)=1$, cada constante tiene inversa. Para una de ellas hacemos

$$(y,0)\longmapsto(y,cy)\longmapsto(cy,y)
\longmapsto(cy,y-c^{-1}cy)=(cy,0)\pmod D.$$

La primera operación suma $cy$ al segundo registro. Se implementa sumando
$c\,2^j$ por cada bit activo de $y$. La última usa el mismo mecanismo
con $-c^{-1}$. La suma y el intercambio son permutaciones incluso si el
auxiliar empieza en otro valor. Al devolverlo a cero evitamos que guarde
una pista adicional sobre el exponente.

### Cuándo se suman las amplitudes

Partí de la superposición uniforme y de los residuos $(1,0)$. Después de la
exponenciación y la QFT, la amplitud conjunta del resultado $k$ y del
residuo $y$ es

$$A_y(k)=\frac1N\sum_{\substack{0\le j<N\\ a^j\equiv y\pmod D}}
e^{2\pi i jk/N},\qquad P(k)=\sum_y|A_y(k)|^2.$$

`prob_eq` deduce esta ley de `Circuit.readout`. Los exponentes que dan
el mismo residuo interfieren. Los residuos distintos se suman como
alternativas distinguibles. Si medís **todos los registros en la base computacional** justo antes de
la QFT y descartás el resultado, cada columna de la QFT da $1/N$ y la
salida queda uniforme. En cambio, si $N\ge4D$, la lectura coherente
satisface $P(0)>1/N$. Los teoremas `recorded` y `peak_above_uniform`
permiten distinguir los dos experimentos con una sola estadística.
El cero sirve para esta comparación aunque por sí solo no revele el orden.

En el lenguaje de ISM, multiplicar las matrices estocásticas de las dos
etapas predice el experimento con registro intermedio. Para el experimento
coherente, primero componé las dos unitarias y recién entonces tomá los
módulos al cuadrado. Medir solo el residuo y olvidar el resultado también
conserva $P(k)$, porque esa medición distingue valores de $y$ y deja
intacta la interferencia entre exponentes con el mismo $y$.

### Una garantía para cualquier período

Fijá $0\le s<r$ y elegí el entero $k$ más cercano a $Ns/r$, redondeando
los empates hacia arriba. Para estimar la masa de esa casilla, multiplicá
cada $A_{a^h}(k)$ por $e^{-2\pi i hs/r}$ para $0\le h<r$.
Como $a^j=a^h$ módulo $D$ exactamente cuando $j\equiv h\pmod r$,

$$\sum_{h=0}^{r-1} e^{-2\pi i hs/r} A_{a^h}(k)
=\frac1N\sum_{j=0}^{N-1}e^{ij\delta},
\qquad \delta=2\pi(k/N-s/r).$$

Por Cauchy–Schwarz el módulo al cuadrado de la izquierda es a lo sumo
$rP(k)$. A la derecha, $N|\delta|\le\pi$, así que la cota del seno
da un módulo de al menos $2/\pi$. Por lo tanto

$$P(k)\ge\frac{4}{\pi^2r}.$$

Estos $r$ índices son distintos porque $N>r$. En los $\varphi(r)$ casos
con $\gcd(s,r)=1$, Legendre recupera el denominador completo. Cada dos
pasos de Euclides el denominador restante se reduce al menos a la mitad.
Alcanza con los primeros $2n+2$ convergentes, calculados con aritmética
racional. Conservá el menor denominador positivo $u\le D$ que pase
$a^u\equiv1\pmod D$. Si $r$ está en la lista, ningún candidato menor pasa.

La fórmula de Euler da $r/\varphi(r)=\prod_{p\mid r}p/(p-1)$ sobre los
primos distintos. El primo número $j$ de esa lista ordenada es al menos
$j+1$. Por eso el producto se acota por el producto telescópico de
$(j+1)/j$. Hay a lo sumo $d$ primos porque $r\le D\le 2^d$. Concluimos

$$\Pr(\widehat r=r)\ge \frac{4\varphi(r)}{\pi^2r}
\ge\frac{4}{\pi^2(d+1)}.$$

### De un orden correcto a un divisor propio

Para un entero compuesto $D>2$, probá primero el divisor $2$ y las raíces
enteras de índices $2$ a $d$. Verificá siempre que $1<g<D$ y $g\mid D$.
Esto cubre los pares y las potencias de un primo. Si todavía no apareció
un factor, $D$ es impar y admite una descomposición en dos factores
coprimos mayores que dos.

¿Por qué sirve al menos la mitad de las bases invertibles? Sea $2t$ el
exponente del grupo de unidades, el mínimo exponente positivo común que
lleva todas las bases al uno. Es par porque el grupo contiene $-1$.
Por minimalidad, alguna base elevada a $t$ difiere de uno. Por el teorema
chino del resto podemos conservar una componente donde difiere y poner
uno en la otra. Así obtenemos $b$ con $b^t\ne\pm1$. Si $a^t=\pm1$,
entonces $(ba)^t\ne\pm1$. Multiplicar por $b$ es una permutación.

Para una base con $a^t\ne\pm1$, el orden $r$ divide $2t$ y no divide
$t$. Entonces $r$ es par, $r/2$ divide $t$ y $a^{r/2}$ tampoco puede
ser $\pm1$. Su cuadrado vale uno y el paso del máximo común divisor
funciona. El algoritmo nunca necesita conocer $t$, $b$ o la descomposición
de $D$. Son herramientas de la demostración.

Sorteá $d$ bits. Por simplicidad contamos como fallas los números fuera
de rango y los que carecen de inversa. Incluso así, la probabilidad de
obtener una unidad es $\varphi(D)/2^d\ge 1/[2(d+1)]$. Al multiplicar
por $1/2$ y por la cota de recuperación del orden obtenemos

$$p_{\rm intento}\ge \frac1{\pi^2(d+1)^2}.$$

Con $16(d+1)^2L$ intentos independientes, la probabilidad de no obtener
un divisor propio es a lo sumo $e^{-L}$. Por ejemplo, $L=5$ garantiza
menos del uno por ciento de fallas. Es una cota conservadora.

### Qué costo estamos contando

| Operación | Cantidad por ejecución del circuito |
|---|---:|
| Hadamards de preparación | $2d$ |
| Inicializar el residuo y multiplicar bajo control | $1+2d(2d+1)$ |
| Hadamards y fases de Fourier, más una inversión de cables | $d(2d+1)+1$ |
| Total cuántico | $6d^2+5d+2$ |

Contamos una suma modular controlada, un intercambio controlado y la
permutación final como una operación cada uno. Las rotaciones son exactas.
El presupuesto clásico incluye los bits aleatorios, las tablas de potencias,
los pasos de Euclides, las pruebas de exponentes y los máximos comunes
divisores. Una raíz entera o una inversión modular cuenta como una operación
aritmética. Para acotar el trabajo podemos recalcular cada convergente desde
cero. El costo por intento queda acotado por $32(d+1)^2$. Incluida la
preparación clásica, `total_cost` da

$$2d+3+512L(d+1)^4.$$

El objetivo es **un divisor propio**. La descomposición recursiva en primos,
la síntesis de las operaciones aritméticas en puertas elementales y la
tolerancia al ruido quedan fuera de esta cuenta. Tampoco se deduce que
sea barato calcular clásicamente la tabla estocástica del circuito.

El algoritmo es de [Shor](https://arxiv.org/abs/quant-ph/9508027).
La formalización, el argumento de emparejar bases, las cotas conservadoras
y la comparación con el registro intermedio son el desarrollo de este capítulo.

## ¿Qué precisión tiene una simulación?

Para el qubit del [capítulo 6](06-indivisible-qubit.md), repetir $r$ veces
$U(t)$ da exactamente $U(rt)$. Con $H=\sum_{\ell=1}^L H_\ell$, los términos
pueden no conmutar. Siguiendo la fórmula de producto de
[Lloyd](https://doi.org/10.1126/science.273.5278.1073), tomá $r>0$ pasos de
duración $t=T/r$ y usá $V(t)=\prod_\ell e^{-itH_\ell}$.
Sea $S=\sum_\ell\|H_\ell\|$ en norma de operador.

En `Examples/Simulation` obtenemos una cota explícita. Si $2|T|S\le r$,

$$\operatorname{colTV}(B(U(T)),B(V(t)^r))
\le \frac{5L(|T|S)^2}{r}.$$

El resto de la exponencial es cuadrático en el paso. Al repetir, la
unitariedad permite sumar los errores. Finalmente, Cauchy–Schwarz acota
la distancia de variación total de cada columna por el error en norma de
operador. Para tolerancia $\varepsilon>0$, exigí además
$r\varepsilon\ge5L(|T|S)^2$. `precision` prueba esa garantía.
Contamos $rL$ exponenciales exactas. Si cada término actúa sobre a lo sumo
$q$ qubits, cada exponencial tiene ese mismo alcance. Descomponerla en
compuertas elementales requiere una cuenta adicional.

Las demostraciones en Lean y la cota conservadora con constante $5$ son
el desarrollo de este proyecto.

## Qué quedó verificado

- `ISM.Circuit.prefixMatrix_append` y `process_nat` dan el orden del producto
  y las probabilidades de cada prefijo de un circuito unitario finito.
- En `ISM.DoubleHadamard`, `coherent`, `gatewise`, `no_factor` y `not_division`
  demuestran la diferencia entre los dos cálculos. `measured` prueba que
  cualquier aparato ideal en esta base convierte el corte en evento de división
  y deja uniforme la distribución final del qubit.
- `ISM.Circuit.flat_return_defect` cubre cualquier primera compuerta que dé
  probabilidades uniformes seguida por su inversa, en dimensión finita no nula.
  `ISM.DoubleHadamard.layers_defect` lo aplica a las dos capas. La aplicación
  al defecto y las pruebas en Lean son el trabajo de este capítulo.
- `ISM.CircuitGates.phase_readout` y `phase_recorded` cubren cualquier ángulo.
- `ISM.Circuit.readout_exact_iff` da el criterio de lectura parcial.
- `ISM.BellCircuit.output`, `recorded`, `first_bit` y `first_bit_recorded`
  dan las distribuciones conjuntas y marginales.
- En `ISM.Shor`, `qft_eq`, `clean` y `prob_eq` conectan las compuertas
  con la ley de lectura. `peak` y `find_order` cubren períodos arbitrarios.
  `checked` verifica el divisor devuelto, `shor` acota la probabilidad
  de falla y `total_cost` acota el presupuesto de operaciones.

## Ejercicios

1. Repetí el cálculo de las dos amplitudes para la entrada $1$ y la salida $0$.
2. Para dos qubits, elegí $q=(1/2,1/4,1/4,0)$. ¿Qué entrada da el peor error?
   ¿Qué ganás al reemplazar $q$ por la distribución uniforme?
3. Para $\theta=\pi/3$, calculá la probabilidad de salida $1$ con y sin
   registro si entra $0$. ¿Podés distinguir $\theta$ de $-\theta$ con esta lectura?
4. En Deutsch–Jozsa, calculá la amplitud si tres de cuatro entradas dan $1$.
   ¿Qué hipótesis falla?
5. Repetí Grover con dos marcas entre cuatro entradas. ¿Mejora la primera ronda?
6. Para $N=16$ y $r=4$, ¿qué lecturas recuperan el denominador completo?
7. Tomá $L=2$, $S=3$, $T=1$ y $\varepsilon=0.1$. ¿Cuántos pasos y
   exponenciales garantiza la cota? ¿Qué cambia si los términos conmutan?
8. Para $D=21$ y $a=2$, probá las lecturas $853$ y $512$ sobre $1024$.
   ¿En cuál recuperás el orden completo? ¿Qué pasa en la otra?
9. Compará la cota de $P(0)$ para ese circuito con $1/1024$. ¿Por qué
   medir solo el residuo deja intacta la suma de amplitudes dentro de cada clase?
