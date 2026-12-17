# 19. Física discreta desde primeros principios y la prueba de Bell

> Código en `IndivisibleStochasticMechanics/Examples/IntegerWalk.lean`.
> [Experimento reproducible en Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/integer_walk.py).

Imaginá tres detectores en un anillo. Preparás dos veces el mismo sitio. Si leés
ahora, ambas preparaciones encienden el detector 0 con certeza. Si esperás un paso,
una enciende el 1 con certeza y la otra el 2. ¿Qué dato sobrevivió al primer instante?

En el [capítulo 13](13-what-a-process-remembers.md#un-bit-antes-de-fourier)
vimos que una fase relativa puede quedar invisible en la distribución presente.
Acá ensayamos el camino inverso. Vamos a **postular una regla local con enteros**
y averiguar qué pesos puede usar un detector. El modelo resulta ser la caminata
de Hadamard estudiada por [Nayak y Vishwanath](https://arxiv.org/abs/quant-ph/0010117),
con contorno periódico. La elección de hipótesis para esta prueba y la
formalización son del proyecto.

## Lo que ponemos a mano

1. El espacio es un anillo de $N\ge 1$ sitios. El tiempo avanza en pasos
   simultáneos. Cada sitio recibe dos enteros con signo, $a,b$. Son datos
   del cálculo. Su interpretación como entidades físicas queda abierta.
2. En cada sitio mezclamos los dos canales con la misma regla lineal
   $(a,b)\mapsto(a+b,a+s b)$, donde $s\in\{-1,1\}$. Mandamos la primera
   salida al vecino de la derecha y la segunda al de la izquierda.
   Fijamos tres signos y la magnitud de los cuatro coeficientes.
3. Los canales aportan pesos que se suman. La misma función $w$ sirve en
   todos los sitios, $w(z)\ge 0$, $w(0)=0$ y $w(1)=1$. Usamos los pesos
   relativos para las probabilidades de detección. Exigimos un factor global
   $g$ independiente de lo que entra en el mezclador.

$$
w(a+b)+w(a+s b)=g\,[w(a)+w(b)] \quad (a,b\in\mathbb Z).
$$

¿Por qué pedir ese balance local? Si el total de un paquete dependiera de
su mezcla interna, al normalizar cambiaría el peso relativo de otro paquete
lejano, aunque todavía no pudieran encontrarse. Es una hipótesis física
fuerte. También elegimos sumar pesos de canales y sumar enteros con signo
cuando varias contribuciones llegan al mismo canal.

## Lo que queda determinado

**Teorema** (`ISM.IntegerWalk.rigidity`). Bajo esas hipótesis, necesariamente

$$
s=-1,\qquad g=2,\qquad w(z)=z^2.
$$

Probá primero $(1,0)$. Las dos salidas valen 1, así que $g=2$. Con $s=1$,
la entrada $(1,-1)$ daría dos ceros, imposible porque $2[1+w(-1)]\ge 2$.
Con $s=-1$, la entrada $(0,b)$ muestra que $w(-b)=w(b)$. Finalmente,
poné $b=1$ y despejá

$$
w(a+1)=2w(a)-w(a-1)+2.
$$

Desde 0 y 1 obtenés 4, 9, 16… La inducción da el cuadrado en todos los
naturales y la simetría lo extiende a los enteros. La identidad
$(a+b)^2+(a-b)^2=2(a^2+b^2)$ comprueba que la solución funciona.

Ese es el alcance de la deducción. La lectura proporcional al peso y la
forma lineal del mezclador ya estaban en los postulados. La prueba deja
abierta la regla de Born para preparaciones y mediciones generales.

## Qué ve el detector

Llamá $R_x,L_x$ a los dos enteros del sitio $x$. Un paso da

$$
R'_x=R_{x-1}+L_{x-1},\qquad L'_x=R_{x+1}-L_{x+1}.
$$

Los índices se toman módulo $N$. El transporte permuta los canales, así
que el peso total $W=\sum_x(R_x^2+L_x^2)$ se duplica en cada paso. Para
$W_0>0$ la probabilidad de posición es

$$
P_t(x)=\frac{R_x(t)^2+L_x(t)^2}{2^t W_0}.
$$

Lean verifica el crecimiento del peso, la normalización y el alcance de
las dependencias (`double`, `total`, `law`, `cone`). Si dos estados coinciden
a distancia de hasta $t$ sitios de $x$, sus dos enteros en $x$ coinciden
después de $t$ pasos. Para comparar probabilidades locales también hay que
igualar el peso inicial total.

Volvamos a los tres detectores. En el sitio 0 poné $(1,1)$ o $(1,-1)$,
con ceros en los demás. Hasta los pesos de los canales por separado
coinciden. El primer par produce $(2,0)$, el segundo $(0,2)$. Tras el
transporte obtenés la tabla que verifica `interference`.

| Preparación | Ley inicial sobre los sitios 0, 1, 2 | Tras un paso |
|---|---|---|
| $(1,1)$ | $(1,0,0)$ | $(0,1,0)$ |
| $(1,-1)$ | $(1,0,0)$ | $(0,0,1)$ |

Cada columna de tiempo corresponde a un ensayo con lectura terminal.
Probalo con `python3 scripts/integer_walk.py --sitios 3 --pasos 1`.

## La memoria de dos sistemas

> Código en `IndivisibleStochasticMechanics/Examples/IntegerBell.lean`.
> [Experimento con fracciones exactas](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/integer_bell.py).

Dos laboratorios reciben un sistema cada uno. Cada laboratorio elige entre
leer sus dos canales directamente (ajuste 0) o aplicar primero el mezclador
de suma y resta (ajuste 1). Leemos los puertos antes del transporte.
Vamos a buscar una diferencia que **solo se revela al comparar los registros**.

### Una hipótesis de composición

Postulamos cuatro enteros con signo, uno por par de puertos. Para preparar
dos entradas independientes multiplicamos sus componentes. Para hacerlas
interactuar en la fuente, intercambiamos los dos elementos de la segunda fila
y cambiamos el signo del que queda a la derecha. Con entradas $(1,1)$ y
$(p,q)$ obtenemos

$$
\begin{pmatrix}p&q\\p&q\end{pmatrix}
\longrightarrow
M(p,q)=\begin{pmatrix}p&q\\q&-p\end{pmatrix}.
$$

El intercambio conserva la suma de cuadrados (`prepare`, `couple_total`).
La fuente se fija antes de elegir los ajustes $x,y$, independientes de la
preparación. Para cada ensayo usamos una copia nueva. Si $x=1$, Alicia
mezcla las dos entradas de **cada columna**. Si $y=1$, Bruno mezcla las
dos entradas de **cada fila**. Llamemos $C$ al resultado y $W>0$ a la
suma de los cuatro cuadrados iniciales. Proponemos la regla conjunta

$$
P(i,j\mid x,y)=\frac{C_{ij}^2}{2^{x+y}W}.
$$

Los dos órdenes de cálculo dan la misma tabla (`commute`). Cada mezcla
duplica el peso total, así que las probabilidades suman uno (`law`).
Sin el acoplamiento, una entrada producto sigue dando probabilidades
producto (`product`).

**Por qué no se puede enviar un mensaje.** Cuando Bruno mezcla una fila,
la suma de sus dos cuadrados se duplica y el denominador también. Por eso
la probabilidad que ve Alicia para esa fila queda igual. El mismo argumento
vale para las columnas. Lean verifica ambas marginales para cualquier tabla
inicial no nula (`alice`, `bob`). En la familia $M(p,q)$ cada lado siempre
ve 50/50 (`uniform`).

Probá $M(1,1)$ y $M(1,-1)$. Con lectura directa en ambos lados salen
los cuatro pares con probabilidad $1/4$ en los dos casos. Si solo Bruno
mezcla, en el primer caso los resultados siempre coinciden y en el segundo
siempre difieren (`sign_memory`). El dato que faltaba es **el signo relativo
en la tabla conjunta**. Esto identifica dónde se guarda en el cálculo.
La prueba deja abierta la cuestión de qué lo sostiene físicamente en dos
laboratorios separados.

### La prueba de Bell

Asigná $+1$ al puerto 0 y $-1$ al 1. La correlación $E_{xy}$ es la
probabilidad de coincidir menos la de diferir. Usamos la combinación de
[Clauser, Horne, Shimony y Holt](https://doi.org/10.1103/PhysRevLett.23.880)
del [capítulo 11](11-composite-systems.md),

$$
S=E_{00}+E_{01}+E_{10}-E_{11}.
$$

Con $M(5,2)$ obtenemos las siguientes probabilidades exactas (`tables`).
Cada fila es un experimento alternativo.

| $xy$ | $P(00)$ | $P(01)$ | $P(10)$ | $P(11)$ | $E_{xy}$ |
|---|---:|---:|---:|---:|---:|
| 00 | 25/58 | 4/58 | 4/58 | 25/58 | 21/29 |
| 01 | 49/116 | 9/116 | 9/116 | 49/116 | 20/29 |
| 10 | 49/116 | 9/116 | 9/116 | 49/116 | 20/29 |
| 11 | 4/58 | 25/58 | 25/58 | 4/58 | −21/29 |

Por ejemplo, en la segunda fila Bruno transforma $(5,2)$ en $(7,3)$
y $(2,-5)$ en $(-3,7)$. De ahí salen los cuadrados 49 y 9. En total,

$$
S=\frac{21+20+20+21}{29}=\frac{82}{29}\approx 2.827586.
$$

Supongamos que los dos aparatos llevan instrucciones compartidas $\lambda$
con una distribución $\mu$ independiente de los ajustes y, dadas esas
instrucciones, responden por separado. Eso exigiría

$$
P(i,j\mid x,y)=\sum_\lambda \mu(\lambda) A(i\mid x,\lambda) B(j\mid y,\lambda).
$$

Las medias locales quedan entre $-1$ y $1$. Para una misma $\mu$ en los
cuatro experimentos se deduce $|S|\le 2$ por [Bell y CHSH](https://arxiv.org/abs/1303.2849)
(`classical_bound`, variable oculta finita). Nuestra tabla lo viola
(`witness`, `no_local`). Las operaciones actúan sobre índices separados,
pero la regla calcula una **probabilidad conjunta**. Falta un mecanismo
que produzca los dos registros distantes en cada ensayo. No señalizar y
factorizar en el sentido de Bell son exigencias distintas.

### Por qué aparece la raíz de dos

Para una fuente cualquiera con filas $(a,b)$ y $(c,d)$, escribí
$u=a-d$ y $v=b+c$. Al desarrollar las cuatro lecturas (`score`) queda

$$
S=\frac{u^2+2uv-v^2}{W},\qquad
2W-u^2-v^2=(a+d)^2+(b-c)^2.
$$

La identidad que cierra la cuenta es

$$
(u^2+2uv-v^2)^2+(u^2-2uv-v^2)^2=2(u^2+v^2)^2.
$$

Como el segundo cuadrado es no negativo, $|S|\le 2\sqrt2$.
Es la [cota de Tsirelson](https://doi.org/10.1007/BF00417500).
En este modelo el resultado de cada preparación finita es racional, de modo
que la desigualdad es estricta (`strict`).

¿Podría haber una cota menor? Empezá con $(1,0)$ y generá sucesivas
**preparaciones** mediante $(p,q)\mapsto(2p+q,p)$. La cantidad
$p^2-2pq-q^2$ cambia de signo en cada paso. Su cuadrado sigue valiendo 1.
Por eso, en esta sucesión (`seeds_spec`, `gap`),

$$
8-S^2=\frac{4}{(p^2+q^2)^2}.
$$

| $(p,q)$ | $S$ | $8-S^2$ |
|---|---:|---:|
| $(1,0)$ | 2 | 4 |
| $(2,1)$ | 14/5 | 4/25 |
| $(5,2)$ | 82/29 | 4/841 |
| $(12,5)$ | 478/169 | 4/28561 |

El denominador crece sin límite. **El supremo es exactamente $2\sqrt2$**
(`sharp`). Podés reproducir la tercera fila con
`python3 scripts/integer_bell.py 5 2`.

### Qué explica la regla y qué presupone

La no señalización por sí sola también admite una
[caja de Popescu y Rohrlich](https://doi.org/10.1007/BF02058098).
Dale probabilidad $1/2$ a cada par con $i+j=xy\pmod 2$. Cada lado ve
50/50, pero las correlaciones son $1,1,1,-1$ y $S=4$ (`pr_uniform`,
`pr_score`). Esa caja queda excluida tanto por el cálculo anterior como
por la cota cuántica del capítulo 11 (`pr_excluded`).

La construcción y la demostración aritmética son el ejercicio de este
proyecto. Al normalizar los cuatro enteros por $\sqrt W$ recuperamos
amplitudes reales de dos qubits y las mediciones $Z,X$. Hemos supuesto
la composición por pares, la mezcla lineal y el peso cuadrático conjunto.
Queda por deducir esa composición de principios físicos independientes.

También aportamos la proporción inicial $p:q$. Repetir la mezcla original
sobre $(1,0)$ antes de este acoplamiento solo produce entradas con un canal
vacío o canales iguales. En ese protocolo $|S|\le 2$ (`from_basis`).
La recurrencia de la tabla elige fuentes distintas y no representa la
evolución libre de una de ellas. Además, cuatro enteros de tamaño creciente
cuestan cada vez más bits. Una tabla densa con dos puertos por sistema
tendría $2^k$ entradas para $k$ sistemas.

## Tres sitios y tres pasos

> Etapa III.6.3. Código en `IndivisibleStochasticMechanics/Examples/WalkSource.lean`.
> [Experimento reproducible](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/walk_source.py).

¿De dónde sale una entrada desigual como $(2,1)$? Si repetís el mezclador
en un sitio aislado empezando en $(1,0)$, obtenés $(1,1)$, luego $(2,0)$,
luego $(2,2)$ y así sucesivamente. En el anillo pueden llegar dos enteros
**de vecinos distintos**. Vamos a usar ese transporte para preparar la fuente.

### Preparar y contar todos los sitios

Elegí el tamaño del anillo $N$ y la duración $t$ antes del ensayo. Poné
$(1,0)$ en el origen y ceros en los demás sitios. Aplicá la caminata de
[Nayak y Vishwanath](https://arxiv.org/abs/quant-ph/0010117) en su versión
entera de este capítulo. En cada sitio $z$ queda un par $(p_z,q_z)$.
El peso total es $2^t$ (`budget`).

Prepará el otro puerto doble con la misma mezcla, $(1,0)\mapsto(1,1)$.
Aplicá el intercambio con signo de la sección anterior en cada sitio.
Así obtenés un bloque $M(p_z,q_z)$ por sitio (`block_eq`). Solo entonces
se eligen los ajustes, independientes de la fuente. Conservamos el sitio
como etiqueta auxiliar. Los mezcladores de lectura actúan dentro de cada
bloque y nunca mezclan sitios diferentes.

Sea $C_z$ el bloque después de aplicar los ajustes $x,y$. El detector
registra los puertos $i,j$ e ignora el sitio. **Sumamos los cuadrados**,

$$
P_t(i,j\mid x,y)=\frac{\sum_z C_z(i,j)^2}{2^{t+1+x+y}}.
$$

El factor adicional 2 viene de preparar $(1,1)$ y los otros dos posibles
factores de 2 vienen de los ajustes. Sumar los enteros antes de elevarlos
al cuadrado describiría otro experimento, con interferencia entre sitios.
La regla elegida equivale a promediar las tablas de cada sitio con pesos

$$
\pi_z=\frac{p_z^2+q_z^2}{2^t}.
$$

Esos pesos suman uno y son independientes de los ajustes. Un sitio vacío
aporta cero. Lean verifica la equivalencia y la normalización
(`split_site`, `site_law`, `law`). Para cualquier $N\ge1$ y cualquier $t$,
cada observador ve 50/50, elija lo que elija el otro (`uniform`).

### El primer cruce del límite clásico

Cada fila corresponde a una preparación nueva que termina en el paso indicado.

| Paso | Sitio 0 | Sitio 1 | Sitio 2 | $S$ |
|---:|---|---|---|---:|
| 0 | $(1,0)$ | $(0,0)$ | $(0,0)$ | 2 |
| 1 | $(0,0)$ | $(1,0)$ | $(0,1)$ | 0 |
| 2 | $(1,1)$ | $(0,-1)$ | $(1,0)$ | 1 |
| 3 | $(1,1)$ | $(2,1)$ | $(-1,0)$ | 5/2 |

Seguí el sitio 1 en el último paso. Desde el sitio 0 recibe la suma
$1+1=2$ y desde el sitio 2 recibe la diferencia $1-0=1$. Aparece la
proporción buscada. Si eligiéramos solo ese sitio, obtendríamos $S=14/5$.
En el ensayo completo los pesos son $2/8,5/8,1/8$. Los otros dos sitios
tienen $S=2$, de modo que el promedio da

$$
S=\frac28\,2+\frac58\,\frac{14}{5}+\frac18\,2=\frac52.
$$

Podés verificarlo directamente en las dieciséis probabilidades
(`three_steps`, `evolution`, `counts`, `tables`).

| $xy$ | $P(00)$ | $P(01)$ | $P(10)$ | $P(11)$ | $E_{xy}$ |
|---|---:|---:|---:|---:|---:|
| 00 | 3/8 | 1/8 | 1/8 | 3/8 | 1/2 |
| 01 | 7/16 | 1/16 | 1/16 | 7/16 | 3/4 |
| 10 | 7/16 | 1/16 | 1/16 | 7/16 | 3/4 |
| 11 | 1/8 | 3/8 | 3/8 | 1/8 | −1/2 |

### Cuándo alcanza el transporte

Al promediar la expresión de CHSH de cada bloque se simplifican los
denominadores. Para la combinación de signos elegida vale

$$
S=2+\frac{4}{2^t}\sum_z q_z(p_z-q_z).
$$

Por lo tanto, $S>2$ si y solo si la suma es positiva (`score`,
`violation_iff`). Un bloque favorable puede quedar compensado por otros.
El promedio respeta la cota de Tsirelson (`tsirelson`).

**Tres sitios y tres pasos son el mínimo para obtener $|S|>2$ en este
protocolo** (`first_violation`). Hay dos razones.

1. En un anillo de uno o dos sitios los dos vecinos coinciden. Cada par
   proviene de un único mezclador. Tener un canal vacío o dos canales de
   igual magnitud se conserva para siempre (`small_ring`).
2. En cualquier anillo, hasta el segundo paso inclusive, cada sitio tiene
   esa misma propiedad (`early`). El primer paso reparte dos unidades.
   Si se separan, en el segundo paso cada canal recibe a lo sumo una unidad
   en valor absoluto.

En ambos casos cada bloque con peso positivo cumple $|S|\le2$ y el promedio
también. El mínimo depende del pulso inicial, la caminata, el acoplamiento
y las lecturas especificadas.

### Recursos y alcance físico

En el ejemplo usamos seis canales enteros durante tres pasos, con nueve
mezclas de dos entradas y tres desplazamientos simultáneos. Al incorporar
el segundo sistema hay doce entradas conjuntas. Los denominadores antes
de simplificar son 16, 32 y 64. Se conservan todos los ensayos. En general
cada entero de la caminata satisface $|p_z|,|q_z|\le\sqrt{2^t}$
(`channel_bound`). Una implementación directa usa $2Nt$ sumas o restas
en la caminata y $O(N(t+1))$ bits de trabajo. Probalo desde la raíz con
`python3 scripts/walk_source.py --sitios 3 --pasos 3`.

La construcción y la prueba del mínimo son el desarrollo de este proyecto.
El transporte explica cómo se genera el desequilibrio. El acoplamiento y
la regla de lectura conjunta siguen postulados. La posición auxiliar
etiqueta bloques que ya pueden violar [CHSH](https://doi.org/10.1103/PhysRevLett.23.880).
Por eso promediar sobre ella no equivale a factorizar las respuestas de
dos aparatos locales (`no_local`). La caminata ocurre **en la fuente**.
Ahora vamos a seguir el viaje de los dos sistemas.

## Dos anillos y un registro

> Etapa III.6.4.A. Código en `IndivisibleStochasticMechanics/Examples/BellFlight.lean`.
> [Experimento con fracciones exactas](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/bell_flight.py).

Alicia y Bruno reciben los dos sistemas de la fuente de tres sitios.
Cada uno anota ceros y unos. Al comparar las listas quieren averiguar si
durante el viaje quedó una copia del canal de entrada de Bruno. ¿Qué tienen
que medir? ¿Importa cuánto se alejaron?

### Separar los sistemas

Alineamos dos anillos de $L$ sitios con un origen común. En ese origen
emitimos cada bloque $M(p_z,q_z)$. La etiqueta $z$ recuerda de qué sitio
de la preparación proviene el bloque. Durante el viaje queda como índice
interno. Las posiciones nuevas son $a$ y $b$. En cada paso los dos canales
de Alicia avanzan juntos un sitio hacia la izquierda y los dos de Bruno
uno hacia la derecha. Después de $k$ pasos están en

$$
(a,b)=(-k,k)\pmod L.
$$

Con $L=17$ y $k=4$ llegan a 13 y 4. El arco más corto mide ocho sitios.
En general mide $2k$ mientras $4k\le L$ (`location`, `distance`). Después
pueden volver a acercarse. El traslado solo permuta las posiciones.
Al sumar los cuadrados sobre todas ellas, las 16 probabilidades de los
puertos se conservan para cualquier duración del viaje y cualquier
preparación de la caminata (`preserve`). Para alcanzar al menos $D$ sitios
de separación con $S=5/2$ basta tomar $k=D$ y $L=4D+1$ (`far_apart`).

### Un bit que cambia lo que podemos predecir

Agregá un bit $h$ de Bruno, inicialmente cero. Al salir, para cada canal
de entrada $j$ aplicá $h\mapsto h\oplus j$, donde $\oplus$ es suma módulo
dos. Cada entrada conserva su valor con signo. Si $j=1$ cambia de casillero.
Los ajustes se eligen después, con independencia de la preparación.
Sumamos los cuadrados sobre $z,a,b,h$ sin descartar ensayos. Para $t$ pasos
de preparación el divisor sigue siendo $2^{t+1+x+y}$. Las operaciones de
los dos laboratorios conmutan (`order_independent`).

Mirá una fila $(u,v)$ justo antes de la mezcla de Bruno. Sin copia,
los pesos de salida son $(u+v)^2$ y $(u-v)^2$. Con la copia quedan dos
filas distinguibles, $(u,0)$ y $(0,v)$. Al mezclar cada una y sumar los
cuadrados, **ambos puertos pesan $u^2+v^2$**. Los términos cruzados
$\pm 2uv$ desaparecen de la lectura. Es el mecanismo de pérdida de
interferencia por un registro distinguible que estudia
[Zurek](https://arxiv.org/abs/quant-ph/0105127) y que vimos en el
[capítulo 10](10-collapse-and-decoherence.md).

Si Bruno vuelve a aplicar la misma operación antes de mezclar, recupera
el estado inicial del bit y la tabla completa (`reverse_record`, `recover`).
Esto requiere controlar la única copia. Ignorar el dato o borrar una lista
después de medir no realiza esa operación.

| Tratamiento del bit | $E_{00}$ | $E_{01}$ | $E_{10}$ | $E_{11}$ | $S$ |
|---|---:|---:|---:|---:|---:|
| Sin copia | $1/2$ | $3/4$ | $3/4$ | $-1/2$ | $5/2$ |
| Copia conservada e ignorada | $1/2$ | $0$ | $3/4$ | $0$ | $5/4$ |
| Copia deshecha antes de mezclar | $1/2$ | $3/4$ | $3/4$ | $-1/2$ | $5/2$ |

Cada laboratorio ve 50/50 en los tres casos (`uniform`). Si Bruno lee
directamente, incluso al comparar ambas listas obtienen la misma tabla
para cualquiera de los ajustes de Alicia. **La prueba que distingue las
historias** es que Alicia lea directamente y Bruno mezcle. La frecuencia
esperada del par $(0,0)$ pasa de $7/16$ a $1/4$ con la copia (`memory`).
Para detectarlo tienen que comparar resultados. Alicia por sí sola no
puede averiguar qué hizo Bruno.

### ¿Cuántos registros bastan?

En cada ensayo, un sorteo independiente de la fuente y los ajustes decide
si se hace y conserva la copia, con probabilidad $r$. Promediamos todos los
ensayos. Para esta fuente y estas cuatro lecturas, la combinación de
[Clauser, Horne, Shimony y Holt](https://doi.org/10.1103/PhysRevLett.23.880)
vale

$$
S(r)=(1-r)\frac52+r\frac54=\frac52-\frac54r.
$$

Para $r<2/5$ se supera la cota local. ¿Qué ocurre a partir de $2/5$?
Que una sola desigualdad se cumpla deja abierta la pregunta. Podemos
contestarla construyendo **las 16 probabilidades** con respuestas locales.

1. La fuente comparte dos bits independientes $s,c$, con $P(s=0)=5/8$
   y $c$ equiprobable. Alicia devuelve $c\oplus(xs)$.
2. Bruno devuelve $c$ con probabilidad $(1+m_{ys})/2$ y el bit opuesto
   en caso contrario. Las filas de la matriz corresponden a $y$ y las
   columnas a $s$.

$$
m=\begin{pmatrix}
1 & -1/3\\
(1-r)/5 & 5(1-r)/3
\end{pmatrix}.
$$

En el umbral, la entrada inferior derecha vale uno. Por debajo lo supera
y exigiría una probabilidad mayor que uno. Para $2/5\le r\le1$ todas las
respuestas son válidas. Por ejemplo, para $x=y=0$ la correlación es
$5/8-(3/8)/3=1/2$. Lean comprueba cada probabilidad (`local_formula`) y
prueba que existe una factorización local con variable compartida finita
e independiente de los ajustes **si y solo si** $r\ge2/5$ (`local_iff`).
Con copia en todos los ensayos alcanza un bit compartido para cualquier
preparación de la caminata (`local_record`). El umbral del 40 % es específico
de este protocolo. Tampoco implica que haya desaparecido toda interferencia.

### ¿Dónde quedó la memoria?

En el cálculo, la información que falta en las dos distribuciones
individuales está en cómo se combinan las entradas con signo y el registro.
Una tabla completa reserva $8NL^2$ enteros para $N$ etiquetas, dos
posiciones, el bit y cuatro pares de canales. Durante este viaje hay a lo
sumo $4N$ entradas no nulas antes de la lectura. Es un costo de simulación.
No determina cuánta memoria física lleva cada sistema.

La distancia puede crecer mientras la tabla permanece idéntica. A distancia
fija, cambiar el registro cambia la tabla. Así, **estas correlaciones por
sí solas no determinan la distancia**. El cálculo tampoco decide entre una
relación física y un estado conjunto más fundamental. Postulamos los anillos,
el reloj y la composición. Falta explicar cómo se producen los resultados
en cada laboratorio. El próximo control será comparar una fuente común
con dos fuentes preparadas de manera independiente.

El protocolo y su demostración en Lean son trabajo de este proyecto.
Probalo con `python3 scripts/bell_flight.py --largo 17 --pasos 4 --registro 2/5`.
Cambiá el último valor a `39/100` y `41/100` para cruzar el umbral.

## ¿Qué falta para unificar?

Si dividís cada canal por $\sqrt{W_t}$, el mezclador pasa a ser
$\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$. Recuperamos una
caminata cuántica conocida. El cálculo usa enteros que pueden crecer
sin límite. El anillo y el reloj son parte del modelo. Todavía tenemos
que explicar por qué la naturaleza elegiría esos ingredientes.

- **Composición.** En los dos anillos postulamos una fuente común y una
  regla conjunta. Falta derivar o poner a prueba esa regla en una red con
  dos fuentes independientes y registros separados.
- **Materia y relatividad.** Buscamos una familia con un límite controlado
  de bajas energías. [D’Ariano y Perinotti](https://arxiv.org/abs/1306.1934)
  obtienen Dirac en un régimen de un autómata que supone unitariedad.
  Habría que justificar cada hipótesis, cuantificar el error en detectores,
  incorporar interacciones y buscar señales de un sistema de referencia preferido.
- **Gravedad.** Una partícula sobre una métrica dada, como en
  [Arrighi, Facchini y Forets](https://arxiv.org/abs/1505.07023), es un primer
  control. Una geometría dinámica exige especificar cómo la materia modifica
  las relaciones causales y cómo estas afectan a la materia. Habría que
  recuperar, entre otras cosas, el [reloj del capítulo 17](17-gravity.md)
  y el límite de campo débil con la misma ley.

Una desviación que desaparece al refinar la malla puede ser un error numérico.
Para hablar de física nueva necesitamos una escala física fijada de forma
independiente y una predicción que permita descartar el modelo.

## Ejercicios

1. Quitá la no negatividad. Verificá que $s=1$, $g=2$ y $w(z)=z$
   satisfacen el balance. ¿Por qué falla la interpretación probabilística?
2. Empezá con $(1,1)$ en el sitio 0 de un anillo de siete sitios. Calculá
   $P_4(2)$ y compará con descartar los signos en cada paso.
3. Si la regla fuese $(a,b)\mapsto(a,b)$, ¿qué pesos admitiría? ¿Qué nos
   dice esto sobre el papel del mezclador en el teorema?
4. Calculá las tablas de $M(1,1)$ y $M(1,-1)$ para los ajustes 00 y 01.
   ¿Qué información obtenés si solo tenés acceso al registro de Alicia?
5. Mostrá que para $M(p,q)$ con $p>q>0$ se cumple $S>2$. ¿Qué parte
   de la preparación queda por justificar si solo disponés del mezclador original?
6. En el tercer paso, calculá la contribución de cada sitio a la suma
   de `violation_iff`. ¿Qué cambiaría si promediaras los tres sitios por igual?
7. Ejecutá el experimento con dos sitios y diez pasos. Explicá por qué
   prolongar el tiempo de preparación nunca basta en ese anillo.
8. Para $L=8$, compará los viajes de dos y cuatro pasos. ¿Podés inferir la
   separación a partir del valor de $S$?
9. Para $r=2/5$, calculá $P(0,0\mid 0,1)$ con los bits compartidos y con
   la mezcla de ensayos. ¿Qué información sigue faltando si solo ves una lista?
