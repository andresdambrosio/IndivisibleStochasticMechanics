# ¿Podemos calcular sin función de onda?

Lean verifica los cinco ensayos de [III.0](ROADMAP.md#iii0-predicting-from-experiments) y los primeros modelos de [III.6](ROADMAP.md#iii6-discrete-physics-from-first-principles). Quedan abiertos el origen de la regla de composición, el límite de grilla de III.5 y el origen de la geometría.

## Prioridades del programa

El [mapa de investigación](book/es/roadmap.md) reúne lo demostrado y las
preguntas abiertas de las cinco etapas. Esta nota desarrolla los modelos
que sustentan el plan. El [roadmap técnico](ROADMAP.md) conserva la lista
de tareas, sus dependencias y los criterios de cierre.

**Predicción con intervención.** Para la fuente del [capítulo 17](book/es/17-gravity.md),
[un predictor](book/es/13-what-a-process-remembers.md#cuatro-controles)
reproduce las cuatro acciones. Lean verifica qué correlación se pierde
al guardar solo las marginales y cuánto influyen los errores de calibración.
El cálculo independiente con amplitudes se puede repetir con
`python3 scripts/four_controls.py`.

**Primer reloj físico en el modelo.** El [anillo de cuatro sitios](book/es/20-pulse-geometry.md#un-reloj-de-cuatro-sitios)
marca en promedio cada cuatro pasos si medimos en cada paso. Si medimos
cada cuatro, marca cada ocho sin dispersión. El calendario es externo.
[Dos relojes](book/es/20-pulse-geometry.md#leer-b-cuando-marca-a)
permiten predecir el avance de B con una calibración de conteos. Una
demora acumulada puede imitar exactamente otro ritmo. En el
[eco entre dos marcas](book/es/13-what-a-process-remembers.md#el-eco-entre-dos-marcas)
el retorno baja del 100 % al 52 % solo por la variación de las esperas en
el ejemplo. Repetir la primera duración recupera el eco con signo persistente.
Queda estudiar una fuente que cambie durante la espera.

**¿Qué conserva el reloj?** En [el anillo](book/es/20-pulse-geometry.md#marcas-independientes-y-memoria-de-posición)
las marcas son independientes. Una prueba entre dos inspecciones distingue
los puntos de partida incluso después de medir la posición. Un bit clásico
alcanza para reproducir esa distinción. Antes de proponer un artículo hay
que comparar un conjunto común de intervenciones con los modelos de
[memoria oculta de Taranto, Elliott y Milz](https://arxiv.org/abs/2204.08298).

**Costo exacto.** Para [ocho preparaciones](book/es/20-pulse-geometry.md#ocho-estados-clásicos)
y una consulta elegida después de codificar, el mínimo es ocho estados
clásicos. Se cuentan el sitio y la información interna. La prueba permite
azar privado. Con sitio conocido, [dos consultas inmediatas](book/es/20-pulse-geometry.md#memoria-y-precisión)
tienen errores máximos óptimos de 50, 25, aproximadamente 10,96 y 0 puntos
porcentuales con una a cuatro etiquetas internas. Con [una sola compresión inicial](book/es/20-pulse-geometry.md#cuándo-se-acumula-el-error)
y registro público, estos límites valen para protocolos finitos adaptativos.
Resolver el canal elimina el error futuro en historias compatibles. Volver
a comprimir después de cada ciclo puede acumular error en el registro.
Falta contar la memoria necesaria cuando el historial deja de ser gratuito.

**Después, composición y escala.** La misma exigencia de predicción se
traslada a la red de Bell y al circuito de Fourier. El límite continuo
tiene un control independiente en III.5. Una hipótesis de unificación
deberá explicar los enlaces, la dinámica de la materia y su efecto sobre
la geometría con parámetros comunes.

## Objetivo

La etapa III empieza con un cálculo basado en probabilidades de experimentos. El programa debe poder recibir una preparación y una secuencia de controles que nunca se haya ensayado entera, y devolver la distribución de la lectura final. Se admite una calibración finita cuyo costo se contabiliza. Una tabla que contenga la respuesta para cada secuencia posible elude el problema.

Conviene evaluar por separado cuatro logros.

1. **Cálculo autónomo.** Inicializar, actualizar y predecir sin consultar amplitudes, estados de densidad, operadores unitarios ni una dilatación. Se permite usar Hilbert en un teorema externo que compruebe la equivalencia.
2. **Información necesaria.** Determinar qué diferencias entre preparaciones puede detectar cualquiera de los controles permitidos. Si las variables nuevas reconstruyen toda la información cuántica pertinente, seguimos teniendo una representación equivalente.
3. **Costo.** Comparar almacenamiento en bits, trabajo, calibración y precisión a igual error. Un número real exacto puede contener información ilimitada.
4. **Física nueva.** Especificar una ley adicional y un experimento que la distinga del modelo de referencia. Este objetivo es independiente de los tres anteriores.

[Barandes](https://arxiv.org/abs/2602.01043) trata la función de onda como parte de una representación. Generar las predicciones directamente constituye una pregunta adicional. Hay antecedentes en [estados predictivos](https://papers.neurips.cc/paper/1983-predictive-representations-of-state.pdf) y en [tomografía de compuertas](https://arxiv.org/abs/1310.4492). El interés para ISM reside en conectar su actualización con la indivisibilidad, las intervenciones y el costo de la memoria. La prioridad científica de cualquier resultado requiere revisión bibliográfica específica.

## III.0 · Primer experimento

El repositorio ya tiene un contraejemplo a la propuesta de usar solo el historial de Γ. En `Examples/FieldReversal`, dos campos iniciales opuestos producen las mismas probabilidades hasta π/4. Tras aplicar la misma evolución restante, a π/2 una preparación vuelve al origen y la otra cambia de configuración. El historial de controles sí es diferente. `Quantum/Memory` establece qué información distingue todas las continuaciones unitarias posibles. Restringir los controles permite descartar parte de esa información.

En preparaciones idénticas pero separadas definamos dos números.

- $p$ es la probabilidad de leer cero ahora.
- $q$ es la probabilidad de leer cero después de un cuarto de vuelta de referencia.

Son experimentos alternativos. No presuponemos una distribución conjunta de ambas lecturas. Definamos $z=2p-1$, $y=2q-1$ y el dominio $z^2+y^2\leq 1$. Proponemos la actualización

$$
z'=cz+sy,\qquad y'=-sz+cy,\qquad c^2+s^2=1.
$$

Las nuevas probabilidades son $(1+z')/2$ y $(1+y')/2$. El dominio se conserva porque $z'^2+y'^2=z^2+y^2$. La lectura en la base de configuración con resultado descartado se modela por $(p,q)\mapsto(p,1/2)$. `forget_law` demuestra que esta regla da la mezcla de los dos futuros condicionados. `reference_run` verifica su acuerdo con la eliminación de las entradas fuera de la diagonal en la matriz de referencia.

| Preparación inicial | Primer control | Antes del control final | Probabilidad final de cero con un cuarto de vuelta positivo |
|---|---|---|---|
| $(1,1/2)$ | cuarto de vuelta positivo | $(1/2,0)$ | 0 |
| $(1,1/2)$ | cuarto de vuelta negativo | $(1/2,1)$ | 1 |
| cualquiera de las dos ramas | medir y olvidar tras el primer control | $(1/2,1/2)$ | 1/2 |

Para estos controles, exigir que un predictor distinga ambas preparaciones es indispensable. La regla propuesta reproduce dos coordenadas de Bloch. Tiene coeficientes con signo y conserva una geometría euclídea. Queda por derivar sus restricciones a partir de hipótesis operacionales.

### Resultados verificados

- [Experiment](IndivisibleStochasticMechanics/Stochastic/Experiment.lean) identifica las preparaciones con iguales predicciones para todas las secuencias finitas y demuestra que los controles preservan esa equivalencia.
- [PredictiveQubit](IndivisibleStochasticMechanics/Examples/PredictiveQubit.lean) demuestra que dos pruebas bastan y que ninguna prueba fija de lectura binaria distingue todo el disco. Se cuentan ajustes experimentales con probabilidades exactas. La cantidad de repeticiones y la precisión son problemas separados.
- [PredictiveComparison](IndivisibleStochasticMechanics/Examples/PredictiveComparison.lean) comprueba el acuerdo con la evolución cuántica para toda secuencia de giros sobre el mismo eje, mediciones en la base con resultado descartado y reinicios. Al permitir unitarias arbitrarias aparece un par que las dos pruebas no distinguen.

## Costo de la memoria de Markov verificado en Lean

Partimos de $(p,q)=(1,1/2)$ y repetimos el giro $c=3/5$, $s=4/5$. Cada $p_k$ es una probabilidad de cero obtenida en un experimento con $k$ giros y una única medición final. Los primeros valores son $1,4/5,9/25,4/125,49/625$.

> Para $K\ge 1$, el mínimo número de estados de una cadena de Markov homogénea que reproduce esas $K$ probabilidades exactas desde $k=0$ satisface $K-1\le m_{\min}(K)\le K$. Se fijan la distribución inicial $a$, la matriz $M$ y la lectura $b$ para todos los tiempos.

La [prueba espectral](IndivisibleStochasticMechanics/Stochastic/Peripheral.lean) sigue el enfoque de [Wolf y Pérez-García](https://arxiv.org/abs/0901.2542). De dos lecturas centradas sucesivas se recupera una potencia de $(3+4i)/5$. Con $m+2$ probabilidades, Cayley–Hamilton fuerza a ese número a ser raíz del polinomio característico de $M$. Tiene módulo uno y ninguna potencia positiva igual a uno, lo cual contradice `stochastic_period`.

[MarkovMemory](IndivisibleStochasticMechanics/Examples/MarkovMemory.lean) contiene `markov_bound`, `no_finite_markov` y `clock`. Para la cota superior hay que cargar $K$ respuestas en un reloj cíclico. Permitir un reloj externo o una lectura distinta en cada paso cambiaría el modelo.

[MarkovPrecision](IndivisibleStochasticMechanics/Examples/MarkovPrecision.lean) separa tres costos.

- Para cada $m$ y lecturas en $[0,1]$ existe un error positivo inevitable en al menos uno de los primeros $m+2$ tiempos. Falta una estimación numérica del margen en función de $m$.
- La fracción reducida para $p_k$ tiene denominador $5^k$. Los dos numeradores centrados y el denominador se actualizan exactamente con magnitudes de hasta $3k+1$ bits cada una.
- La preparación y el giro especificados no requieren ajuste. Para una calibración inicial con error máximo $\eta$ en cada probabilidad y un error local máximo $u$ en cada coordenada centrada, el error de lectura hasta el paso $K$ está acotado por $2\eta+Ku$.

El conteo de estados no prueba una ventaja de tiempo de cómputo ni una cota lineal en bits para almacenar el índice. Los registros secuenciales con ruido que estudian [Fanizza, Lumbreras y Winter](https://arxiv.org/abs/2209.11225) plantean otro problema.

## De un qubit al circuito de Fourier

En la implementación de [Shor](https://arxiv.org/abs/quant-ph/9508027) con módulo 15, base 2 y 256 exponentes, comparamos dos entradas de prueba de la primera capa de Hadamard, 0 y 128. La segunda cambia el signo en la mitad superior de la superposición. La distribución completa antes de Fourier sigue siendo la misma porque las compuertas modulares son permutaciones. El orden es 4.

- Para la entrada 0, los únicos resultados posibles son 0, 64, 128 y 192.
- Para la entrada 128, al emparejar $j$ con $j+128$ en cada clase de residuos aparece el factor $1-(-1)^k$. Todos los resultados pares se anulan.

Una regla estocástica común aplicada a la misma distribución intermedia da la misma salida para ambas entradas. Como las salidas correctas tienen distancia de variación total 1, la desigualdad triangular exige un error de al menos 1/2 en una de ellas. La mezcla equiprobable de las dos salidas alcanza esa cota para el par. Esto no es una cota de complejidad para factorizar. La ejecución estándar de Shor usa la entrada 0.

El [control reproducible](scripts/check_predictive_memory.py) verifica con aritmética exacta dos protocolos del qubit, la recurrencia para 101 tiempos y los soportes del ejemplo de Fourier. La verificación de Fourier usa la referencia de fases mediante aritmética polinómica. En [FourierMemory](IndivisibleStochasticMechanics/Examples/FourierMemory.lean) Lean generaliza la prueba a $N=2^{n+1}$ cuando el orden divide $N/2$. Para las entradas 0 y $N/2$, una etiqueta determinista adicional basta si y solo si las distingue. Un bit permite elegir la ley correspondiente. El predictor autónomo compuesto sigue abierto.

## III.5 · Del modelo discreto a los detectores

El capítulo 16 ya incluye la completitud de las sturmianas de Coulomb y el espectro de hidrógeno en `Hydrogen.Model.spectrum`. Falta responder otra pregunta. ¿Una regla sobre una grilla finita produce las mismas probabilidades observables al refinar la grilla?

Empezaría con una partícula libre en un anillo y dos modos que interfieren. Mantendría fijos la preparación física, las ventanas del detector y el intervalo temporal. Acotaría el error de variación total separando malla, paso temporal, truncamiento de energía y precisión. [Nakamura y Tadano](https://arxiv.org/abs/1903.10656) ofrecen un antecedente de convergencia de operadores en una red. La recuperación de probabilidades del detector a partir de una regla predictiva requiere su propia prueba.

La hipótesis de un espaciado fundamental necesitaría una ley independiente que fijase la escala. La dependencia de la discretización elegida es una primera explicación que habría que descartar antes de atribuir una discrepancia a nueva física. Mantendría las pruebas de Bell y causalidad antes de proponer un acoplamiento gravitatorio.

## III.6 · ¿Puede una sola regla discreta generar materia y geometría?

El [capítulo 19](book/es/19-integer-walk.md) empieza en un anillo. La mezcla local
$(a+b,a+s b)$ con $s=±1$, un peso no negativo por canal normalizado en 0 y 1
y un factor de escala común obligan a elegir $s=-1$ y $w(z)=z^2$.
La demostración es condicional. Al normalizar recuperamos una
[caminata de Hadamard](https://arxiv.org/abs/quant-ph/0010117).
Podés reproducir la interferencia con `python3 scripts/integer_walk.py --sitios 3 --pasos 1`.

### La primera prueba de composición

En [dos sistemas de dos canales](book/es/19-integer-walk.md#la-memoria-de-dos-sistemas)
postulamos una tabla de cuatro enteros con signo. Un intercambio con signo
en la fuente acopla dos vectores producto. Cada lado elige entre leer y
mezclar. Los dos órdenes de operación coinciden, las marginales son
independientes del ajuste remoto y sin acoplar recuperamos el producto.
Dos preparaciones con idénticas probabilidades directas y todas las
marginales iguales pueden tener correlaciones opuestas después de una mezcla.

Con la fuente de filas $(5,2)$ y $(2,-5)$ obtenemos $S=82/29$.
La [factorización de Bell con ajustes independientes](https://arxiv.org/abs/1303.2849)
implica $|S|\le 2$. El modelo calcula una ley conjunta que viola esa cota.
En [IntegerBell](IndivisibleStochasticMechanics/Examples/IntegerBell.lean)
Lean prueba que $2\sqrt2$ es el supremo y que ninguna tabla entera finita
lo alcanza. El cálculo se reproduce con `python3 scripts/integer_bell.py 5 2`.

La normalización recupera dos qubits con amplitudes reales. La tabla
conjunta y la proporción inicial son hipótesis. Si solo repetimos el
mezclador original sobre $(1,0)$ para preparar la segunda entrada del
acoplamiento, el protocolo nunca supera 2.

### III.6.3 · Generar la fuente mediante transporte

En [tres sitios y tres pasos](book/es/19-integer-walk.md#tres-sitios-y-tres-pasos)
partimos de un único canal ocupado. El transporte reúne la suma de un
vecino y la diferencia del otro. Aparecen los pares $(1,1)$, $(2,1)$ y
$(-1,0)$. Aplicamos el mismo acoplamiento en cada sitio y sumamos los
pesos de los puertos sobre todos los sitios. El promedio con pesos
$2/8,5/8,1/8$ da $S=5/2$, con marginales uniformes y sin seleccionar ensayos.

[WalkSource](IndivisibleStochasticMechanics/Examples/WalkSource.lean)
prueba que ese tamaño y esa duración son los mínimos para superar 2 en
valor absoluto con este protocolo. El [experimento](scripts/walk_source.py)
reproduce las dieciséis probabilidades con fracciones exactas. Generamos
el desequilibrio inicial. Seguimos postulando la composición por pares y
el intercambio con signo.

### III.6.4.A · Separación y memoria

En [dos anillos y un registro](book/es/19-integer-walk.md#dos-anillos-y-un-registro)
separamos los sistemas sin cambiar las 16 probabilidades. A igual distancia,
una copia distinguible del canal de Bruno que se conserva y se ignora cambia
$S$ de $5/2$ a $5/4$. Deshacer la única copia antes de mezclar recupera
la tabla. Si se registra una fracción aleatoria $r$ de los ensayos,
[BellFlight](IndivisibleStochasticMechanics/Examples/BellFlight.lean) prueba
que para esta fuente y estos ajustes hay un modelo local de Bell con variable
compartida finita exactamente cuando $r\ge 2/5$. El [experimento](scripts/bell_flight.py)
comprueba también las respuestas locales en el umbral.

### III.6.4.B · Dos fuentes y una memoria compartida

En [la red del capítulo 19](book/es/19-integer-walk.md#dos-fuentes-y-una-memoria-compartida)
cada par de laboratorios observa una distribución uniforme. Al juntar los
tres registros, la prueba de [Branciard y colaboradores](https://arxiv.org/abs/1112.4502)
da $6/5$ frente al límite bilocal de 1. Una causa común reproduce las 64
probabilidades sin enviar mensajes. Con fuentes clásicas independientes y
respuestas locales, la tabla admite una simulación finita exactamente a partir
de una probabilidad de reemplazo de los dos bits centrales de $11/36$.

[BellNetwork](IndivisibleStochasticMechanics/Examples/BellNetwork.lean)
muestra también que dos ternas de enteros bastan para cada predicción.
Una inversión de signo conserva todos los pesos de entrada y cambia la
probabilidad de cuatro ceros de $43/400$ a $1/16$. La intervención revela
qué información hace falta para predecir. Identificar su soporte físico
requiere derivar la composición y explicar cómo se generan registros
separados. El [experimento](scripts/bell_network.py) compara las tres
descripciones conservando todos los resultados.

### III.6.4.C · Reconstruir la geometría con pulsos

El [capítulo 20](book/es/20-pulse-geometry.md) pregunta qué podemos inferir
sin coordenadas. Un pulso con registro de caminos permite medir la distancia
dirigida como primer tiempo con probabilidad positiva. Con enlaces de un paso,
ritmo común y acceso a cada sitio de una red fuertemente conectada, las marcas
de emisión y llegada fijan los desfases relativos y la adyacencia entre sitios
distintos. Si podemos esperar, también determinan un orden causal entre eventos.

[PulseGeometry](IndivisibleStochasticMechanics/Examples/PulseGeometry.lean)
exhibe dos redes distintas que un solo emisor con registro no distingue
a ningún tiempo. Sin registro, la probabilidad de retorno en cuatro pasos
es $1/16$ en una y $5/16$ en la otra. Otra red muestra cómo la interferencia
puede ocultar los caminos más cortos. Con estaciones ocultas incluso los
tiempos de ida y vuelta pueden admitir distintas distancias dirigidas.
El [experimento](scripts/pulse_geometry.py) reconstruye la red a partir de
las marcas y contrasta el resultado con los cables conocidos.

### III.6.4.D · Relojes a distintos ritmos

En el [capítulo 20](book/es/20-pulse-geometry.md#relojes-a-distintos-ritmos)
permitimos demoras diferentes pero estables y relojes afines. Dos muestras
exactas por par ordenado permiten identificar ritmos relativos y decidir si
un evento puede influir en otro. Las demoras individuales quedan ambiguas.
Un viaje de seis pasos admite cinco repartos enteros positivos con idénticas
lecturas. Si la demora cambia entre pulsos puede imitar un ritmo distinto.

[AffineTiming](IndivisibleStochasticMechanics/Examples/AffineTiming.lean)
combina los relojes de [Freris y colaboradores](https://cs.nyu.edu/~apanda/classes/sp25/papers/time-sync-limits.pdf)
con la realización mínima de [Goldman](https://nvlpubs.nist.gov/nistpubs/jres/70B/jresv70Bn2p153_A1b.pdf).
Obligar al pulso a pasar por una tercera estación permite reconocer los
enlaces indispensables comparando llegadas en un mismo reloj. El
[experimento](scripts/affine_timing.py) recupera la red mínima sobre las
estaciones observadas. Puede haber cables redundantes y estaciones ocultas.

La prueba de reloj propuesta en paralelo usa la misma regla que transporta
los pulsos. Hay que explicar cómo se registra cada ciclo, qué cuesta repetirlo
y cuándo sus lecturas justifican el modelo afín. También queda por explicar
de dónde provienen los enlaces.

El programa de unificación debe explicar también por qué aparecen los canales,
los signos y el reloj. Primero hay que recuperar una dinámica relativista
con error controlado y campos que interactúan. Después la misma regla debe
hacer que la materia afecte a la geometría y viceversa. El primer control
será el corrimiento de los relojes del capítulo 17. Una prueba más exigente
será recuperar las ecuaciones de Einstein con fuentes. El [plan completo](ROADMAP.md#iii6-discrete-physics-from-first-principles)
incluye controles de simetría y una predicción que pueda refutar la regla.
