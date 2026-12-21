# 20. Reconstruir la geometría con pulsos

> Etapa III.6.4.C. [Pruebas en Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/PulseGeometry.lean)
> y [experimento en Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/pulse_geometry.py).

Te entregan seis cajas numeradas. Cada una tiene un emisor, un detector
y un reloj. Los cables están ocultos y los relojes marcan horas distintas.
¿Podés dibujar un mapa de las conexiones usando solo las respuestas a
pulsos que vos elegís cuándo y dónde emitir?

En el [capítulo 19](19-integer-walk.md#dos-anillos-y-un-registro) una
misma correlación de Bell sobrevivía a distintas separaciones. Ahora
vamos a intervenir. Buscamos una distancia concreta, **el menor número
de pasos en que una señal puede ir de una caja a otra**. Un número de
caja identifica un aparato. No dice nada sobre su posición.

## Probá dos redes ocultas

Empezá en el sitio 0 con registro de los caminos. Mové el control de
tiempo. Cada fila muestra la probabilidad de detectar el pulso en ese
sitio después del número de pasos elegido. El denominador común permite
comparar los conteos. Probá estas dos modificaciones por separado.

1. Mantené el emisor en 0, quitá el registro y mirá el retorno al sitio 0
   en el cuarto paso.
2. Volvé a registrar los caminos, emití desde el sitio 4 y mirá el sitio 1
   después de un solo paso.

{{#include ../pulse-lab.html}}

| Experimento | Red A | Red B |
|---|---:|---:|
| De 0 a 0 en cuatro pasos, con registro | $3/16$ | $3/16$ |
| De 0 a 0 en cuatro pasos, sin registro | $1/16$ | $5/16$ |
| De 4 a 1 en un paso, con registro | $1/2$ | $0$ |

Hay una sorpresa en la primera prueba. Con registro y emisor en 0,
**los seis detectores dan las mismas distribuciones en ambas redes para
todo tiempo**, incluso más allá del último paso del control (`blind`).
Cambiar la intervención nos enseña algo que esperar más tiempo jamás
revelaría.

## Qué pusimos en las cajas

Cada sitio tiene dos salidas. Las conexiones de cada tipo forman una
permutación de los sitios. Un enlace tarda un paso. Los mapas $p(y),q(y)$
indican de dónde llega cada entrada del receptor $y$. Son incógnitas
para quien experimenta. La tabla siguiente revela los **destinos** de
cada emisor, es decir, las permutaciones inversas.

| Emisor | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Primera salida, A y B | 1 | 0 | 3 | 2 | 5 | 4 |
| Segunda salida, A | 2 | 4 | 5 | 0 | 1 | 3 |
| Segunda salida, B | 2 | 4 | 5 | 0 | 3 | 1 |

En A, los dos vecinos a los que envía el sitio 1 pueden devolverle un
pulso en un paso. En B ningún sitio tiene esa propiedad. Ningún cambio
de nombres convierte una red en la otra (`different`).

**Sin registro** usamos el mezclador de la [caminata entera](19-integer-walk.md).
Partimos de $(1,0)$ en el emisor y ceros en el resto. En cada paso,

$$
u'_{y}=u_{p(y)}+v_{p(y)},\qquad
v'_{y}=u_{q(y)}-v_{q(y)}.
$$

Después de $t$ pasos, la probabilidad en $y$ es $(u_y^2+v_y^2)/2^t$.
Para las traslaciones de un anillo recuperamos exactamente la regla del
capítulo anterior (`ring_step`). Los signos explican por qué las redes
se distinguen en el cuarto paso aunque los pesos coincidan hasta el
tercero (`coherent`, `return_probabilities`).

**Con registro** cada paso deja una etiqueta nueva del canal recorrido.
Como explican [Brun, Carteret y Ambainis](https://arxiv.org/abs/quant-ph/0208195),
registrar las alternativas permite distinguir las historias. Sumamos sus
cuadrados por separado y conservamos todos los ensayos. Cada historia se
divide en dos con igual peso (`recorded_step`). Si $n_t(y)$ cuenta los
caminos desde el emisor hasta $y$ en exactamente $t$ pasos,

$$
n_{t+1}(y)=n_t(p(y))+n_t(q(y)),\qquad P_t(y)=n_t(y)/2^t.
$$

Al emitir desde 0, el primer conteo es $(0,1,1,0,0,0)$. En ambas redes
se conservan las igualdades $n_t(1)=n_t(2)$ y $n_t(3)=n_t(4)=n_t(5)$.
Intercambiar los destinos de las salidas de 4 y 5 mueve cantidades
iguales. Esa es la razón de la coincidencia para siempre (`invariant`).

## Cuándo una llegada mide distancia

Con registro, $P_t(y)>0$ equivale a que exista un camino de longitud
$t$ (`support`). Sea $d(x,y)$ el primer tiempo con probabilidad positiva
al emitir desde $x$. En una red donde todo sitio puede alcanzar a cualquier
otro, Lean prueba (`first`, `zero`, `triangle`, `neighbor`) que

- $d(x,y)=0$ exactamente cuando $x=y$.
- $d(x,z)\le d(x,y)+d(y,z)$ porque podemos concatenar recorridos.
- Entre sitios distintos, $d(x,y)=1$ exactamente cuando hay un enlace
  de $x$ a $y$.

La ida y la vuelta pueden durar tiempos distintos. Con todos los emisores
y detectores recuperamos la adyacencia dirigida entre sitios distintos.
La distancia por sí sola deja fuera el nombre del puerto, las conexiones
duplicadas y los bucles de un sitio consigo mismo. Este es un caso de
[reconstrucción de grafos mediante distancias](https://arxiv.org/abs/1402.4037).

**Primer tiempo posible** significa que la distribución asigna peso
positivo a ese instante. En un ensayo podemos llegar más tarde.
El peso en el primer instante es al menos $2^{-d}$ (`first_bound`).
Si repetimos $m$ veces la medición al tiempo $d$ en preparaciones
independientes, la probabilidad de no observar ninguna llegada es a lo
sumo $(1-2^{-d})^m$. Un cero observado en una muestra finita no certifica
que falte un camino.

Sin registro, ninguna señal llega antes de lo que permiten las conexiones
(`cone`), pero dos caminos mínimos pueden cancelarse. En la red C del
[experimento](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/pulse_geometry.py)
hay dos caminos de tres pasos de 0 a 3. Sus amplitudes llegan al mismo
puerto con signos opuestos. A tiempo 3 la probabilidad es $2/8$ con
registro y cero sin él. La primera respuesta coherente aparece a tiempo
4 (`cancellation`). La interferencia puede distinguir redes y también
ocultar el camino más corto.

## Relojes que marcan horas distintas

Suponé que todos los relojes avanzan al mismo ritmo. El reloj de $x$
marca $t+o_x$ en el paso $t$, con un desfase entero fijo y desconocido.
Al restar la marca de emisión de la marca de primera llegada obtenemos

$$
T_{xy}=d(x,y)+o_y-o_x.
$$

Por ejemplo, si el trayecto tarda un paso y el receptor atrasa dos,
obtenemos $-1$. Sumar ida y vuelta cancela los desfases (`echo`). Si
las distancias son simétricas, la mitad de esa suma ya da la distancia.
Para redes dirigidas necesitamos más información. La ambigüedad entre
demoras y desfases es central en el análisis de
[Freris, Graham y Kumar](https://cs.nyu.edu/~apanda/classes/sp25/papers/time-sync-limits.pdf).

**La condición que resuelve la ambigüedad en nuestro modelo** es que todos
los enlaces tardan un paso y tenemos acceso a todos los sitios de una red
fuertemente conectada. Probemos cualquier calibración candidata $f$.
Entre sitios distintos debe respetar el mínimo de un paso,

$$
f_y-f_x\le T_{xy}-1.
$$

En cada enlace real el lado derecho vale exactamente $o_y-o_x$. Sumemos
las desigualdades a lo largo de un camino de $x$ a $y$. Los términos
intermedios se cancelan y queda $f_y-f_x\le o_y-o_x$. Un camino de
regreso da la desigualdad inversa. Por lo tanto **toda calibración
admisible recupera los mismos desfases relativos** (`unique_offset`).

Para calcularlos sin conocer los enlaces, usá cada par ordenado distinto
como una restricción de peso $T_{xy}-1$. Empezá con todos los $f$ en
cero y actualizá $f_y$ al menor valor entre $f_y$ y $f_x+T_{xy}-1$.
El programa usa [Bellman–Ford](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/2430d7903a5529451d80c17f89a41fe8_MIT6_006S20_lec12.pdf)
y fija $f_0=0$ restando una constante al final. Recuperamos
$d(x,y)=T_{xy}+f_x-f_y$ y los enlaces entre sitios distintos
(`recover`, `recover_edge`).

### Un límite que podemos comprobar

Dejá visibles solo dos terminales. En A elegí 0 y 2, con relojes
sincronizados. En B elegí 0 y 3, con el segundo reloj atrasado un paso.

| Red | Ida real | Vuelta real | Ida registrada | Vuelta registrada |
|---|---:|---:|---:|---:|
| A | 1 | 2 | 1 | 2 |
| B | 2 | 1 | 1 | 2 |

Las marcas de primera llegada disponibles son idénticas (`hidden`).
Faltan las restricciones de las estaciones intermedias. Esta igualdad
se refiere a los tiempos de primera llegada. Otras mediciones podrían
separar las redes.

## Qué podemos decir sobre causalidad

Si un aparato puede guardar una señal y esperar, un evento en $x$ al
tiempo $s$ puede influir en otro en $y$ al tiempo $t$ cuando
$d(x,y)\le t-s$. La relación es reflexiva, transitiva y antisimétrica
(`causal_refl`, `causal_trans`, `causal_antisymm`). Para decidirla bastan
las marcas locales $S=s+o_x$ y $U=t+o_y$,

$$
(x,s)\preceq(y,t)\quad\Longleftrightarrow\quad T_{xy}\le U-S.
$$

Esto permite ordenar eventos **antes de sincronizar los relojes**
(`local_order`). Expresa la posibilidad de transmitir una señal. Establecer
qué causó un resultado concreto exigiría conocer las intervenciones reales.

La reconstrucción, los contraejemplos y las pruebas en Lean son trabajo
de este proyecto. Postulamos sitios, dos rutas por sitio, duración unitaria,
un ritmo común y operaciones de registro. Recuperamos una geometría de
recorridos. Siguen abiertas la procedencia de esos enlaces y del reloj,
la dimensión espacial y la dinámica gravitatoria del
[capítulo 17](17-gravity.md).

## Relojes a distintos ritmos

> Etapa III.6.4.D. [Pruebas en Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/AffineTiming.lean)
> y [experimento con fracciones exactas](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/affine_timing.py).

Mandás un pulso cuando tu reloj marca 0 y otro cuando marca 1. El
receptor anota 6 y 8. ¿Su reloj avanza el doble de rápido o el segundo
pulso tardó más? Para responder hay que distinguir dos cosas. Los viajes
de ida y vuelta pueden tardar tiempos diferentes. Además, la demora de
una misma ruta podría cambiar entre emisiones. Empecemos con demoras
**distintas pero estables**.

### Dos emisiones por par

Seguimos el modelo de relojes afines de [Freris, Graham y Kumar (2011)](https://cs.nyu.edu/~apanda/classes/sp25/papers/time-sync-limits.pdf).
El reloj del sitio $x$ marca $C_x(t)=a_x(t+b_x)$. Su ritmo $a_x$ es
positivo y su desfase $b_x$ está expresado en unidades del tiempo de
referencia. La demora mínima dirigida $d_{xy}$ sigue siendo un número
entero de pasos. Los tiempos de emisión y las lecturas pueden ser
racionales. Suponemos acceso a las primeras respuestas posibles, igual
que en la sección anterior.

Si emitís cuando el reloj de $x$ marca $s$, el reloj de $y$ indica
a la primera llegada (`send`)

$$
F_{xy}(s)=a_y\left(\frac{s}{a_x}+d_{xy}+b_y-b_x\right).
$$

Restá dos llegadas y dividí por la diferencia entre las marcas de
emisión. Para $s_1\ne s_2$ queda

$$
\frac{F_{xy}(s_2)-F_{xy}(s_1)}{s_2-s_1}=\frac{a_y}{a_x}.
$$

Así se obtiene el **ritmo relativo**. Dos muestras exactas por par
permiten predecir todas las demás (`slope`, `two_samples`). Elegir un
reloj de referencia $r$ fija la unidad de tiempo. Dividí $F_{xy}(0)$
por el ritmo relativo $a_y/a_r$ y llamá al resultado $T_{xy}$. Ahora

$$
T_{xy}=a_r(d_{xy}+b_y-b_x).
$$

Dos modelos dan exactamente las mismas respuestas si y solo si coinciden
sus ritmos relativos y todos estos $T_{xy}$ (`same_data`). El modelo de
enlaces unitarios se recupera con ritmos iguales a uno y las distancias
de la caminata (`unit_response`).

### Cinco viajes indistinguibles

El reloj A marca $t$ y el de B marca $2(t+3-n)$. La ida de A a B
dura $n$ pasos y la vuelta $6-n$, con $n$ entre 1 y 5. Cada dirección
se prueba en un ensayo separado, con la misma marca local de emisión
$s$. Mantené la compensación activada y mové solo la demora de ida.
Después desactivala y repetí.

{{#include ../clock-lab.html}}

Con compensación se obtiene siempre

$$
F_{AB}(s)=2s+6,\qquad F_{BA}(s)=s/2+3.
$$

Para $s=2$ los receptores anotan 10 y 4. Incluso con todos los sitios
visibles, ninguna cantidad de emisiones distingue estos cinco repartos
(`ambiguous`). El tiempo total sí queda determinado. Al sumar
$T_{xy}+T_{yx}$ se cancelan los desfases (`echo`). Si una medición
independiente garantiza simetría, la mitad de esa suma da cada viaje.
Si conocés una demora de ida por otro medio, también podés despejar el
desfase relativo (`symmetric_delay`, `offset_from_delay`).

Todavía podemos decidir si un evento **podría influir** en otro. Si el
emisor marca $s$ y el receptor marca $u$ en el evento de interés,
basta comprobar $F_{xy}(s)\le u$, permitiendo esperar (`local_order`).
Para el pulso que sale de A a las 2, un evento en B a las 9 queda fuera
de alcance y uno a las 10 ya está al alcance en los cinco modelos.

### Qué conexiones son indispensables

Sumemos una tercera estación C. Para saber si una conexión de A a B es
indispensable, compará la llegada más temprana con la llegada que se
obtendría obligando al pulso a pasar por C. Suponemos reenvío inmediato.
Ambas lecturas pertenecen al reloj B, así que podemos restarlas sin
sincronizar ningún reloj (`relay_gap`),

$$
F_{CB}(F_{AC}(s))-F_{AB}(s)
=a_B(d_{AC}+d_{CB}-d_{AB}).
$$

- Si la diferencia vale cero, existe un recorrido mínimo por C.
- Si es positiva **para toda estación intermedia**, hace falta un enlace
  de A a B en cualquier red con esos tiempos mínimos y esos mismos sitios.

Este criterio adapta la realización mínima de [Goldman (1966)](https://nvlpubs.nist.gov/nistpubs/jres/70B/jresv70Bn2p153_A1b.pdf)
a relojes locales. Cuando una ruta mínima admite una parada intermedia,
podemos dividirla en dos rutas estrictamente más cortas. Como las demoras
son enteras positivas entre sitios distintos, la división termina.
Los enlaces indispensables bastan para reproducir todos los mínimos
(`core_realizes`). Se pueden agregar enlaces que empaten o pierdan frente
al mínimo sin cambiar las primeras llegadas (`realization_iff`).

En el [experimento](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/affine_timing.py)
hay un ciclo A → C → B → A con demoras 1, 2 y 3. Los relojes de A, B y C
avanzan a ritmos $1,2,3/2$ y tienen desfase cero. Emitimos desde A cuando
marca 2.

| Destino | Primera lectura | Con parada obligatoria | Conclusión |
|---|---:|---:|---|
| B | $10$ | $10$ por C | El enlace A → B es opcional |
| C | $9/2$ | $27/2$ por B | El enlace A → C es indispensable |

Si hubiera estaciones ocultas, lo que llamamos enlace podría contener
varios tramos. Incluso con acceso completo recuperamos la estructura
mínima y dejamos abierta la existencia de cables redundantes.

Hay otra comprobación que elimina los desfases. Sumá las marcas
normalizadas $T$ alrededor de un triángulo y restá la suma del recorrido
inverso. Si el resultado es distinto de cero, ninguna corrección de
desfases explica por sí sola la asimetría. Si se anula en todos los
triángulos que pasan por una referencia común, la diferencia entre las
dos direcciones se puede escribir como una diferencia de valores locales
(`circulation_eq`, `potential_iff`).

### Cuando la demora cambia entre pulsos

Volvé al ejemplo de los dos relojes. Ahora ambos marcan $t$. Para
emisiones con $0\le s\le4$, asigná a la ida una demora $6+s$ y a la
vuelta $3-s/2$. Ambas duran al menos una unidad. Al sumar cada demora
a la emisión $s$, vuelven a aparecer $2s+6$ y $s/2+3$ (`mimic`).

Por lo tanto, **hasta la inferencia del ritmo relativo depende de la
estabilidad del viaje**. El contraejemplo permite demoras racionales
que varían con la emisión y compara únicamente esa ventana. Una tercera
muestra fuera de la recta refutaría el modelo afín estable. Encontrar
más puntos sobre la recta dentro de la ventana deja abiertas las dos
explicaciones.

El proyecto aporta la combinación de estos resultados en Lean y los
ejemplos reproducibles. Hasta acá dimos por supuestos los relojes y la propagación. Construyamos
ahora un aparato que produzca sus propias marcas en la grilla de pasos.

## Un reloj de cuatro sitios

> [Pruebas en Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/WalkClock.lean) · [Experimento exacto](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/walk_clock.py)

Prepará el anillo del [capítulo 19](19-integer-walk.md) con cuatro sitios
y una sola entrada $(1,0)$ en el origen. El detector pregunta si el paquete
está en el sitio 0, sin distinguir sus dos canales. Cada sí produce un clic.
Un contador empieza en cero y suma uno por cada clic que consigue guardar.

**¿Cada cuánto marca?** Avanzá ocho pasos varias veces. Después elegí medir
cada cuatro pasos y repetí. Cambiar un control inicia una corrida nueva.
La eficiencia es la probabilidad de guardar un clic. El simulador reinicia
el paquete tras cada clic, incluso si se pierde la marca.

{{#include ../walk-clock-lab.html}}

### Qué cambia al mirar

En la primera columna de probabilidades, cada fila termina una corrida
libre distinta. En las otras dos inspeccionamos el origen después de
cada paso. Usamos un registro perfecto.

| Paso | Presencia libre | Clic en ese paso | Primer clic en ese paso |
|---:|---:|---:|---:|
| 2 | $1/2$ | $1/2$ | $1/2$ |
| 4 | $0$ | $1/2$ | $1/4$ |
| 6 | $1/2$ | $1/2$ | $1/8$ |
| 8 | $1$ | $1/2$ | $1/16$ |

En el paso 4, incluso si ignoramos la respuesta del paso 2 y omitimos
el reinicio, la probabilidad pasa de cero a un medio. La medición separó
dos ramas que antes podían interferir (`disturbance`). Aplicamos la
[recurrencia con mediciones de Bourgain y colaboradores](https://arxiv.org/abs/1302.7286)
al subespacio de los dos canales del origen.

Para verlo a mano, empezá con $(a,b)$ en 0 o en 2. Un paso solo alcanza
sitios impares. Dos pasos dejan $(a-b,a+b)$ en el sitio de partida y
$(a+b,b-a)$ en el opuesto. Cada par pesa $2(a^2+b^2)$, la mitad del
total. Si el detector responde que no, borrá los dos canales del origen.
Solo queda el paquete en 2. Si responde que sí, podés conservar el par
en 0 o volver a preparar $(1,0)$. En ambos casos vuelve a valer el argumento
(`split`, `negative`, `again` y `half`).

El primer clic en $2k$ exige $k-1$ resultados negativos en los pasos pares
y luego uno positivo. Por lo tanto, para $k\ge1$,

$$P(T=2k)=2^{-k},\qquad E[T]=4,\qquad \operatorname{Var}(T)=8.$$

Si solo inspeccionamos cada cuatro pasos, el paquete llega intacto
al sitio opuesto con ambas amplitudes multiplicadas por cuatro (`transfer`).
En el paso 4 está en 2 y en el 8 vuelve a 0. Ambas lecturas son seguras
(`strobe`). Se repite el ciclo. Esa regularidad tiene un costo. Alguien
debe programar las inspecciones contando hasta cuatro.

La transferencia en cuatro pasos con la moneda de Hadamard figura en la
[tabla 2 de Yalçınkaya y Gedik](https://arxiv.org/pdf/1407.0689#page=10).

### Del contador al tiempo

Supongamos que, después de medir, el registro guarda cada clic de manera
independiente con probabilidad $\eta$. Perder la marca deja intacta la
perturbación de la medida. Si el detector directamente se apaga, hay que
cambiar la dinámica. Sea $C$ el contador tras $2n$ pasos con inspección
en cada paso. Cada bloque aporta una marca con probabilidad $p=\eta/2$.
La función generadora permite leer la probabilidad de $j$ marcas como el
coeficiente de $z^j$,

$$E[z^C]=(1-p+pz)^n,\qquad P(C=0)=(1-p)^n.$$

Con $\eta=0$ el contador queda en cero. Para $\eta>0$ podemos estimar el
tiempo transcurrido en pasos externos mediante $\hat t=4C/\eta$.
Como $E[C]=np$ y $\operatorname{Var}(C)=np(1-p)$, la media de $\hat t$
es $2n$ y la raíz de su error cuadrático medio, dividida por $2n$,
es $\sqrt{(1-p)/(np)}$ para $n>0$. Por ejemplo, en 200 pasos con registro
perfecto esperamos 50 marcas y el error típico es de 20 pasos. Para una
lectura en un paso impar queda además un paso sin contar.

Al inspeccionar cada cuatro pasos usamos $8C/\eta$. En cada grupo
completo de ocho pasos hay un clic seguro que se registra con probabilidad
$\eta$. La estimación es insesgada en los múltiplos de ocho. Entre ellos
el contador por sí solo no distingue qué fracción del ciclo pasó.

El contador necesita distinguir $n+1$ valores posibles. El reinicio activo
reemplaza dos amplitudes por el pulso inicial tras cada clic, en promedio
$n/2$ veces, aun con pérdidas. Suponemos que no consume pasos. Podemos
evitarlo conservando la rama medida sin cambiar la ley del contador.
No hemos modelado la energía del aparato ni deducido el paso externo.

En `ISM.WalkClock`, Lean verifica la ley de espera (`waiting`), la función
generadora con y sin reinicio (`count_law`) y el silencio (`silent`).
Los momentos y el error se deducen acá en papel. El protocolo del anillo,
la comparación y su formalización son aportes del proyecto.

Probá `python3 scripts/walk_clock.py --eficiencia 4/5 --pasos 16`.
Repetí con `--sin-reinicio` y después con `--intervalo 4`. El programa
propaga por separado las ramas con fracciones exactas.

## Marcas independientes y memoria de posición

> III.6.4.H · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockMemory.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_memory.py)

El registro de un reloj puede dar la misma estadística en dos preparaciones.
¿Podría otra medición decirnos cuál usamos? En este anillo basta mirar un
paso después de la primera inspección par.

**Qué sabe el registro.** Siguiendo la distinción entre mecanismo y registro
de [Silva, Nurgalieva y Wilming](https://arxiv.org/abs/2306.01829), anotá
un bit por bloque de dos pasos. La medición pregunta si estamos en 0.
Un clic se guarda con probabilidad $\eta$, independientemente de lo demás.
Para cualquier paquete localizado en 0 o 2 y cualquier secuencia de bits,

$$
\Pr(B_1=b_1,\ldots,B_n=b_n)
=\prod_{k=1}^n p^{b_k}(1-p)^{1-b_k}.
$$

Acá $p=\eta/2$. Las secuencias 101 y 110 pesan lo mismo, $p^2(1-p)$.
El contador binomial por sí solo no prueba esta igualdad. Después de cada
rama física vuelve a quedar un paquete localizado, incluso si se perdió el
clic. Así la probabilidad de la próxima marca siempre es $p$, con o sin
reinicio activo (`independent`). Los incrementos son independientes y el
contador acumulado es una cadena de Markov.

La inducción vale más allá del anillo. Tomá un conjunto de estados cerrado
bajo las ramas de peso positivo. Para **todos** los inicios en ese conjunto,
la ley conjunta es el mismo producto si y solo si el peso total de cada
símbolo es constante en el conjunto. La necesidad se ve en secuencias de
longitud uno. Para la suficiencia sumá sobre las ramas internas del primer
símbolo, que dan la misma ley para el resto (`product_iff`). Si solo observás
un estado inicial, la necesidad sobre todo el conjunto deja de seguirse.

**Qué sabe la posición.** Prepará el canal $(1,0)$ en 0 o en 2. Sin
reinicio, medí posición en el paso 2 y descartá el resultado. En ese paso
solo hay dos sitios posibles, así que la pregunta binaria del reloj alcanza.
Hacé la lectura final en corridas separadas. Para comparar, repetí sin la
medición del paso 2.

| Inicio | Paso 2 | Paso 3 tras medir | Paso 4 tras medir | Paso 4 libre |
|---|---|---|---|---|
| 0 | mitad en 0 y 2 | 1 seguro | mitad en 0 y 2 | 2 seguro |
| 2 | mitad en 0 y 2 | 3 seguro | mitad en 0 y 2 | 0 seguro |

El criterio de [Barandes](https://arxiv.org/abs/2302.10778) exige para
cada tiempo posterior una matriz estocástica $K_t$ común a ambas columnas
tal que $\Gamma_t=K_t\Gamma_2$. Las columnas de posición coinciden en 2.
Una matriz aplicada a ambas conserva esa igualdad. La última columna de la
tabla descarta la división libre (`free_failure`). Tras medir, el paso 3
ya descarta la división aunque el paso 4 por sí solo admita factorización.

El detalle está dentro de cada sitio. Desde 0, los pares sin normalizar en
0 y 2 son $(1,1)$ y $(1,-1)$. Desde 2 se intercambian. La proyección separa
los sitios y conserva el signo relativo dentro de cada par. Al mezclar
otra vez, ambas ramas van a 1 en la primera preparación y a 3 en la segunda.

**Graduar el detector.** En el paso 2 medí solo posición con probabilidad
$r$ y distinguí también el canal con probabilidad $1-r$. Descartá todos
los resultados. Esta elección cambia la intervención física. La eficiencia
$\eta$ solo cambia lo que anotamos. Al resolver los canales quedan cuatro
alternativas de peso $1/4$ para ambos inicios, con el mismo estado en cada
rama salvo signo global. Para la prueba de estar en 1 al paso 3,

$$
\Pr(X_3=1\mid X_0=0)=\frac{1+r}{2},\qquad
\Pr(X_3=1\mid X_0=2)=\frac{1-r}{2}.
$$

Por eso **el corte divide todas las leyes posteriores de posición libre
para estas dos preparaciones si y solo si $r=0$** (`division`). En ese
caso basta repetir la distribución común en cada columna de $K_t$. Para
$r>0$ las probabilidades difieren en $r$. Si solo disponés de la distribución
de posición del corte, tu mejor predicción común es $1/2$, con error
absoluto máximo $r/2$ (`minimax`). Por ejemplo, con $r=1/2$ tenés que
predecir $3/4$ y $1/4$ usando el mismo número.

**Alcance.** [Didi y Barkai](https://arxiv.org/abs/2108.13047) estudian
caminatas inducidas por medición. [Taranto y colaboradores](https://arxiv.org/abs/1805.11341)
explican cómo importa el instrumento. [Taranto, Elliott y Milz](https://arxiv.org/abs/2204.08298)
dan ejemplos de memoria oculta con estadísticas markovianas. Acá solo
exigimos independencia para un detector fijo. Incluso un simulador clásico
puede emitir bits independientes y guardar el inicio en otro bit para
responder la prueba del paso 3. El ejemplo separa dos predicciones y deja
abierta la cuestión de qué modelo reproduce todas las intervenciones.
La grilla de pasos sigue siendo externa.

Ejecutá `python3 scripts/clock_memory.py`. El programa propaga las ramas
con fracciones exactas y verifica 18 360 probabilidades de secuencias de
hasta ocho bloques. La prueba por inducción cubre cualquier longitud.

## Ocho estados clásicos

> III.6.4.I · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockAlphabet.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_alphabet.py)

Un bit alcanzaba para recordar cuál de dos sitios usamos al inicio.
Ahora el experimentador elige la pregunta **después** de que el simulador
guarda su estado. ¿Cuánto tiene que guardar si también puede preguntarnos
por el canal?

**Reglas.** Prepará un paquete en 0 o 2 con uno de los cuatro pares de
la tabla. Un factor común distinto de cero no cambia las probabilidades.
Podés terminar ahora o repetir bloques de dos pasos. Al final de cada
bloque medí el sitio y, si querés, también el canal. La consulta final
pregunta por el sitio actual, el canal actual o el sitio tras un paso más.
Cada consulta se ensaya en una corrida distinta.

| Par | Etiqueta | Canal cero $z$ | Vecino derecho $x$ |
|---|---|---:|---:|
| $(1,0)$ | $Z_0$ | 1 | 1/2 |
| $(1,1)$ | $X_+$ | 1/2 | 1 |
| $(0,1)$ | $Z_1$ | 0 | 1/2 |
| $(1,-1)$ | $X_-$ | 1/2 | 0 |

Para un par $(a,b)$ las dos columnas valen $a^2/(a^2+b^2)$ y
$(a+b)^2/[2(a^2+b^2)]$. A la derecha de 0 está 1 y a la derecha de 2
está 3. El simulador puede sortear qué etiqueta guarda y cómo responde.
Toda información que conecta ambas operaciones debe pasar por esa
etiqueta. No recibe gratis la preparación, los resultados anteriores
ni una semilla compartida.

**Por qué siete fallan.** Basta permitir la consulta inmediata. Una
etiqueta usada con probabilidad positiva en el sitio 0 debe responder
0 con certeza a la consulta de posición. El sitio 2 requiere etiquetas
distintas. Fijemos uno de los dos sitios.

Cada etiqueta clásica da un punto $(z,x)$ del cuadrado unidad. El promedio
de esos puntos debe dar la fila correspondiente de la tabla. Para $Z_0$,
un promedio de 1 en $z$ obliga a que cada etiqueta usada tenga $z=1$.
Como el promedio de $x$ es $1/2$, al menos una tiene $x<1$. Repitiendo el
argumento en orden alrededor del cuadrado, cada fila exige una etiqueta
en su lado, con una esquina excluida.

$$
\begin{array}{c|cc}
Z_0 & z=1 & x<1\\
X_+ & x=1 & z>0\\
Z_1 & z=0 & x>0\\
X_- & x=0 & z<1
\end{array}
$$

Los cuatro conjuntos son disjuntos. Hacen falta cuatro etiquetas por sitio
incluso si se usan probabilidades reales arbitrarias (`witness`, `lower`).
Es una prueba por soportes relacionada con la técnica de *fooling sets*
de [Fiorini y colaboradores](https://arxiv.org/abs/1111.0444).

**Cómo alcanzar ocho.** Guardá el sitio y la fila. Al terminar un bloque,
elegí cada sitio con probabilidad $1/2$. Si el paquete quedó en el mismo
sitio, avanzá una fila en orden circular. Si cambió, retrocedé una.
Si se mide también el canal, usá $z$ de la nueva fila para sortear
el canal cero y reemplazá la fila por $Z_0$ o $Z_1$ según el resultado.

Por ejemplo, desde $(0,Z_0)$, quedarse en 0 deja $X_+$ y cambiar a 2
deja $X_-$. Un paso extra lleva a 1 en ambos casos. Si resolvés también
el canal, el paso extra se reparte por igual entre 1 y 3. El simulador
solo necesita la fila actual para hacer el cálculo.

Las ocho preparaciones se alcanzan desde los dos inicios originales
condicionando por el resultado del primer bloque (`reachable`). En Lean,
`minimum` fija el mínimo para las consultas inmediatas y `path_law` prueba
que el mismo alfabeto reproduce la probabilidad conjunta de cualquier
historia finita y su prueba final. Cada historia especifica qué se midió.
El programa `python3 scripts/clock_alphabet.py` compara 32 576 probabilidades
terminales en 8144 historias de hasta cuatro bloques con fracciones exactas.

**Qué estamos contando.** Son tres bits de almacenamiento fijo si incluimos
el sitio y dos si se informa por separado (`public_site`). Es el costo de
estas pruebas exactas. Para generar solo marcas independientes alcanza
una moneda con el sesgo correcto. Tampoco estamos contando comunicación
con [azar compartido](https://arxiv.org/abs/2207.02244). Por ejemplo,
para las dos consultas internas inmediatas, con un bit justo compartido
$h$ alcanza transmitir $m$ y responder $m$ para el canal y $m\oplus h$
para el vecino derecho. Elegí $m$ para fijar la respuesta que debe ser
segura. La otra queda equiprobable. En nuestro modelo, conservar $h$
también cuesta memoria.

## Memoria y precisión

> III.6.4.J · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockError.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_error.py)

Si tolerás un error de diez puntos porcentuales, ¿podés eliminar una
de las cuatro etiquetas internas? Todavía no. Con once puntos ya podés.

El sitio es conocido. Preparamos una de las cuatro filas anteriores,
guardamos una etiqueta y recién entonces elegimos una consulta inmediata.
Puede ser el canal cero o el vecino derecho después de un paso. Permitimos
azar privado al escribir y al leer. Toda la información compartida pasa
por la etiqueta. Medimos el mayor error absoluto de probabilidad entre
las cuatro preparaciones y las dos consultas.

| Etiquetas | Bits de longitud fija | Menor error máximo |
|---:|---:|---:|
| 1 | 0 | $1/2$ |
| 2 | 1 | $1/4$ |
| 3 | 2 | $(5-\sqrt{17})/8 \approx 0{,}109612$ |
| 4 | 2 | $0$ |

Tres etiquetas ahorran un estado. Para ahorrar un bit entero hay que
aceptar al menos 25 puntos porcentuales de error. El resultado se refiere
a una consulta. Ahora vamos a encadenar mediciones.

{{#include ../clock-error-lab.html}}

**El problema geométrico.** Cada etiqueta es un punto $(z,x)$ del
cuadrado unidad. Las probabilidades de guardarla permiten mezclar puntos.
Con tres etiquetas obtenemos un triángulo. Para lograr error a lo sumo
$e$, el triángulo debe tocar los cuatro cuadrados de semilado $e$ centrados
en los puntos medios de los lados. Esta variante de la geometría del
[rango no negativo](https://arxiv.org/abs/1404.3240) permite elegir un
punto distinto de cada cuadrado, uno por preparación.

Una etiqueta en el centro da error $1/2$, inevitable al aproximar 0 y 1
con un solo valor. Con dos, mezclá $(0,0)$ y $(1,1)$ para dar $1/4$ o
$3/4$ en ambas consultas. Ninguna recta mejora el error. Proyectá sobre
una normal $(u,v)$ a la recta. Las respuestas proyectadas coinciden y los
objetivos extremos distan $\max(|u|,|v|)$. El error en la proyección es
a lo sumo $e(|u|+|v|)$ por objetivo, así que $e\ge1/4$. Con cuatro etiquetas
usá los puntos medios directamente.

**El triángulo óptimo.** Llamemos

$$
d=\frac{5-\sqrt{17}}8,\qquad t=\frac12-d,\qquad q=\frac12-2d,\qquad qt=d.
$$

Elegí $A=(0,0)$, $B=(1,q)$ y $C=(q,1)$. Para aproximar $(1/2,0)$
guardá $B$ con probabilidad $t$ y $A$ el resto. Sale $(t,d)$.
Para $(1,1/2)$ guardá $C$ con probabilidad $d/(1-q)$ y $B$ el resto.
Sale $(1-d,t)$. Intercambiá las coordenadas para los otros dos casos.

**Por qué ningún triángulo mejora esta cifra.** Supongamos error
estrictamente menor que $d$. En cada dirección, algún vértice debe
superar la proyección del objetivo extremo menos $d(|u|+|v|)$. Como
$d<1/4$, ese umbral queda por delante del centro. Podemos prolongar los
vértices radialmente hasta el borde sin perder esos testigos.

Dos vértices estarán en lados paralelos o en un mismo lado. En el
segundo caso, reemplazalos por los extremos del lado. Girando y reflejando
el cuadrado, quedan $(0,a),(1,b),(c,h)$ con el tercero encima de la
recta que une los dos primeros. Acá $a,b,c,h$ pertenecen a $[0,1]$.

La base tiene altura $a(1-z)+bz$. Cerca del objetivo inferior, tanto
$z$ como $1-z$ superan $t$. La altura debe ser menor que $d$, luego
$t(a+b)<d$ y $a+b<q$. Para el objetivo izquierdo necesitamos $z<d$ y
$x>t$. Todo el triángulo satisface $c(x-a)\le(1-a)z$, pues los tres
vértices lo cumplen. Por lo tanto

$$
c(t-a)<d(1-a),\qquad (c-q)(t-a)<a(q-d).
$$

Como $t-a>d$, esto implica $dc<dq+a(q-d)$, también si $c<q$.
Por simetría $d(1-c)<dq+b(q-d)$. Sumando y usando $a+b<q$ resulta

$$
d<2dq+(a+b)(q-d)<2dq+q(q-d)=d.
$$

Es una contradicción. En `ISM.ClockError`, `one`, `two`, `three` y
`four` prueban los mínimos. `python3 scripts/clock_error.py` comprueba
las mezclas con aritmética exacta en $\mathbb Q(\sqrt{17})$.

## Cuándo se acumula el error

> III.6.4.K · [Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockSequence.lean) · [Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_sequence.py)

¿Qué pasa si empezás con un error de 25 puntos porcentuales y seguís
midiendo? En el mismo anillo, después de cuatro ciclos el error del registro
puede ser 25 o casi 68,36 puntos. La diferencia está en cuándo comprimís.

**Dos maneras de comparar.** El sitio inicial y el historial observado
son públicos. Solo cobramos la etiqueta inicial, con azar privado. En cada
bloque de dos pasos medimos el sitio. Según el resultado podemos medir
también el canal, continuar o terminar con una de las consultas anteriores.

- Para el **registro completo** compará las probabilidades de un mismo
  evento, por ejemplo, «algún canal contradijo la predicción ideal».
  El máximo sobre los eventos es la [distancia de variación total](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=63).
- Para el **futuro condicionado** fijá una historia con probabilidad
  positiva en ambos modelos y compará lo que predicen a partir de ahí.
  Si un modelo da probabilidad cero a la historia, la discrepancia
  cuenta en el registro y esa condicional queda indefinida.

**Una sola compresión.** Escribí $(z,x)$ para las probabilidades de canal
cero y vecino derecho. Cada resultado de sitio tiene probabilidad $1/2$.
La tabla de las cuatro filas da estas reglas para las respuestas.

| Observación | Nuevo par |
|---|---|
| Mismo sitio | $(1-x,z)$ |
| Cambio de sitio | $(x,1-z)$ |
| Canal cero | $(1,1/2)$ |
| Canal uno | $(0,1/2)$ |

Las primeras dos reglas intercambian las coordenadas y complementan una.
Conservan exactamente el mayor error de las dos consultas. Si resolvés el
canal, ambos predictores pasan al mismo par para ese resultado. El error
de las predicciones futuras cae a cero. La probabilidad asignada a la
historia pasada puede seguir siendo distinta.

Estas reglas sirven también para los puntos del cuadrado que usa el
simulador. No hace falta interpretar esos puntos como estados físicos.
El lector puede reconstruir la transformación a partir del registro.

**Por qué el registro entero respeta la cota.** Marcá las hojas de un
árbol finito de decisiones que forman el evento de interés. Al medir el
sitio, su probabilidad es el promedio de las dos continuaciones. Al medir
el canal es $zA+(1-z)B$, donde $A,B$ son las probabilidades de éxito desde
las dos preparaciones conocidas. La diferencia entre dos predictores en
este nodo es $|z-z'|\,|A-B|\le |z-z'|$. Por inducción, ningún evento
supera el error inicial. Además la probabilidad del evento depende de
forma afín del par inicial. Sortear etiquetas da el mismo resultado
que usar su promedio para calcular la ley conjunta.

Las consultas inmediatas siguen permitidas. Por eso los cuatro mínimos
anteriores son **exactamente los mismos** para el peor protocolo finito,
aunque el experimentador elija qué hacer según lo observado. Este resultado
deja fuera el costo de guardar o consultar el historial.

**Qué cambia al comprimir de nuevo.** Arrancá en $Z_0$ o $Z_1$. Un ciclo
consta de dos bloques, cuatro pasos. Medí el sitio en ambos bloques y
resolvé el canal solo al final. Si el sitio final coincide con el inicial
del ciclo, el canal ideal se invierte. Si difieren, se conserva. Probalo
aplicando dos veces las primeras filas de la tabla.

Tras cada lectura, el canal conocido permite continuar exactamente.
En la segunda estrategia volvé a codificar el canal con azar nuevo y
usá solo la etiqueta resultante para predecir el ciclo siguiente. Es una
pérdida deliberada. El registro se conserva
para evaluar ambas estrategias. Cada par de sitios es equiprobable y el
canal contradice la regla ideal con probabilidad $e$, el error de esa
codificación para cualquiera de los dos estados de base.

El proceso ideal nunca se contradice. En cada historia compatible de
$k\ge1$ ciclos, la segunda estrategia asigna la masa ideal multiplicada
por $(1-e)^k$. El resto de la masa cae en historias imposibles para el
modelo ideal. Así, el evento «al menos una contradicción» alcanza la
distancia total entre los registros.

$$
D_{\rm una}(k)=e,\qquad D_{\rm repetida}(k)=1-(1-e)^k.
$$

{{#include ../clock-sequence-lab.html}}

Con dos etiquetas, $e=1/4$. Después de cuatro ciclos la segunda distancia
es $175/256$. Aun así, en una historia compatible el próximo ciclo tiene
error $1/4$ si volvés a comprimir y cero si aprovechás el canal observado.
La acumulación corresponde a esta política. El reloj por sí solo no la exige.

En `ISM.ClockSequence`, `sequential_iff` prueba la equivalencia para los
árboles, `bridge` y `from_packet` conectan las ramas con la caminata,
y `conditional` y `remaining` tratan el futuro. `repeated_bound` y
`repeated_sharp` prueban la cota exacta para los indicadores independientes
de contradicción. El paso a la ley completa se dedujo arriba.
`python3 scripts/clock_sequence.py` compara 960 leyes conjuntas y 24 480
predicciones condicionadas, y enumera el ejemplo de dos etiquetas hasta
cuatro ciclos.

## Leer B cuando marca A

> [Pruebas en Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/ClockPair.lean) · [Experimento](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/clock_pair.py)

Calibrá con $m$ marcas de A. Si durante ellas B avanzó $X$ marcas,
¿cuánto avanzará en las próximas $k$? Fijá $k$ antes de mirar. La
predicción es $kX/m$. Pulsá **Leer B** para revelar un avance nuevo.
Podés repetir la prueba conservando la calibración o volver a calibrar.
La predicción solo usa los tres números $m,X,k$.

{{#include ../clock-pair-lab.html}}

### El costo de esperar a A

Tomamos dos anillos independientes, ambos con inspección en cada paso.
Comparten la grilla de pasos, que el predictor no ve. Por cada bloque de
dos pasos, las probabilidades de marca son $p=\eta_A/2>0$ y $b=\eta_B/2$.
Actualizamos los dos contadores antes de leer, así que una coincidencia
cuenta. Suponemos eficiencias constantes, pérdidas independientes y
lecturas simultáneas sin perturbación adicional.

El primer registro de A en el bloque $n$ tiene probabilidad $p(1-p)^{n-1}$.
En esos $n$ bloques, la [función generadora](https://www.randomservices.org/random/expect/Generating.html)
del avance de B es $h(z)^n$, con $h(z)=1-b+bz$. Promediando sobre la
espera y sumando la serie geométrica obtenemos

$$G(z)=\sum_{n=1}^\infty p(1-p)^{n-1}h(z)^n
=\frac{p\,h(z)}{1-(1-p)h(z)}.$$

Tras cada marca, la ley condicional del próximo bloque sigue siendo
la misma en ambas ramas del detector. Los intervalos sucesivos son
independientes. El avance $Y$ de B en $k$ intervalos tiene generadora
$G(z)^k$. Por intervalo, la media y la varianza son

$$\mu=G'(1)=\frac bp,\qquad
v=G''(1)+\mu-\mu^2=\frac{b(1-b)}p+\frac{(1-p)b^2}{p^2}.$$

El simulador usa $p=1/4$ y $b=1/2$. En 256 bloques fijos, B tiene
media 128 y varianza 64. Al detenernos en la marca 64 de A, la duración
media sigue siendo 256 bloques. La media de B sigue en 128, pero su
varianza sube a 256. El segundo término de $v$ mide esa incertidumbre.

### Cuánto puede fallar la predicción

La calibración y la prueba ocupan ventanas disjuntas. Sus incrementos
independientes tienen varianzas $mv$ y $kv$. Al restar la predicción,
la media se cancela. Para $m>0$, $k$ prefijado y $d>0$,

$$E[(Y-kX/m)^2]=v(k+k^2/m),\qquad
P(|Y-kX/m|\ge d)\le\frac{v(k+k^2/m)}{d^2}.$$

Con $m=256$ y $k=64$ el error cuadrático medio es 320. Su raíz es
17,89 marcas. Corré `python3 scripts/clock_pair.py`. Con semilla 42,
$X=498$ da una predicción de $124{,}5$ y la lectura es 138. Podés
repetir solo el cálculo con `--observado 498`.

¿Y si desconocés los ritmos? Para $m>16$ hay un radio conservador que
solo usa registros. Escribí $s=\mu+1/2$. Como $v=\mu+(1-2p)\mu^2\le s^2$,
la [desigualdad de Chebyshev](https://www.randomservices.org/random/expect/Variance.html)
da $|X/m-\mu|\le4s/\sqrt m$ y $|Y-kX/m|\le4s\sqrt{k+k^2/m}$, cada
una salvo con probabilidad a lo sumo $1/16$. Despejá $s$ en la primera
y reemplazalo en la segunda. Con probabilidad al menos $7/8$,

$$|Y-kX/m|\le
\frac{4(X/m+1/2)\sqrt{k+k^2/m}}{1-4/\sqrt m}.$$

En el ejemplo el radio es 116,65 marcas. La garantía se refiere a
repetir la calibración y la prueba juntas. Si fijás una sola calibración,
todas las predicciones posteriores comparten su error.

### Cuando el enlace imita otro ritmo

Ahora A envía un mensaje numerado por marca y B lee al recibirlo.
Tomá $0<r\le p$. A la demora del mensaje anterior sumale cero con
probabilidad $r/p$ o, en caso contrario, una espera geométrica independiente
de parámetro $r$, de al menos un bloque. La demora empieza en cero antes
del primer mensaje. Los mensajes conservan el orden y la demora puede
crecer sin límite.

Sea $W_p(x)=px/[1-(1-p)x]$ la generadora de una espera de A.
Multiplicar por la generadora del aumento de demora da

$$W_p(x)\left[\frac rp+\left(1-\frac rp\right)W_r(x)\right]=W_r(x).$$

Cada intervalo de llegada tiene exactamente la ley de una emisión más
lenta si $r<p$. Los incrementos son independientes, así que coincide la
ley de toda la secuencia. Al sustituir $x=h(z)$ coinciden también las
lecturas de B. Por ejemplo, una fuente con $p=1/2$ y esta demora puede
imitar a otra con $r=1/4$ y entrega inmediata. Para distinguirlas hace
falta información adicional, como un límite conocido de demora o un
registro independiente de las emisiones.

En `ISM.ClockPair`, `stopped` suma las leyes del primer reloj y del
segundo bajo independencia. Lean verifica las derivadas, la identidad
de varianza, el error dados los momentos centrados (`risk`), la cota
de cola (`tail`) y la identidad de demoras (`mimic`). La interpretación
probabilística, la independencia entre ventanas y la cobertura conjunta
se justifican aquí en papel. El experimento exacto conserva la masa de
las esperas sin resolver al truncar en 24 bloques.

[El eco entre dos marcas](13-what-a-process-remembers.md#el-eco-entre-dos-marcas) usa la primera marca para intervenir en otra sonda y la segunda para leerla.

## Para experimentar

Ejecutá `python3 scripts/pulse_geometry.py --red A` desde la raíz del
proyecto. El programa entrega solo las marcas al algoritmo de
reconstrucción y compara el mapa obtenido con los cables conocidos.

1. Cambiá a `--red B --origen 4 --pasos 1`. ¿Qué enlace detectaste?
2. Probá `--red C --origen 0 --pasos 4` y explicá la cancelación en 3.
3. Sumá siete a todos los desfases con `--relojes 7 10 5 12 8 3`.
   ¿Qué cantidades permanecen iguales?
4. Si un enlace pudiera tardar dos pasos, ¿en qué línea de la prueba de
   calibración dejarías de poder garantizar la igualdad?
5. Ejecutá `python3 scripts/affine_timing.py --ida 2 --salida 2`. Repetí
   con `--ida 5`. ¿Qué tendría que saber B por otro medio para distinguirlos?
6. Agregá al ciclo un enlace A → B de duración 4 y después uno de duración
   1. ¿En qué caso cambian los tiempos mínimos?
