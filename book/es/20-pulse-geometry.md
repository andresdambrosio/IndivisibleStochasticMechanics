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
