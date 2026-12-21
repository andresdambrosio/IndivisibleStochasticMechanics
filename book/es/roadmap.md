# Mapa de investigación

**¿Puede una misma regla discreta predecir resultados, componer sistemas
independientes y generar los relojes y la geometría con que los medimos?**

Podemos representar los experimentos estudiados mediante procesos
estocásticos. Para un qubit con controles restringidos también podemos
calcular el futuro a partir de dos probabilidades. Todavía usamos reglas
adicionales para combinar sistemas y para propagar señales. La
prioridad es averiguar cuáles de esas reglas podemos deducir y cómo
detectar que falta información.

Este mapa agrega los cuatro controles y el reloj a la [revisión del proyecto](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/tree/88074d43dc75d7f8ff4bc84f39b3e5e71782bd7c)
tras III.6.4.D. El [plan técnico](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md)
conserva las tareas y las referencias por etapa. La [propuesta en español](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/PROPUESTA.md)
desarrolla las hipótesis y los cálculos.

## Qué demostramos y qué falta

### I y II · La correspondencia y sus pruebas físicas

Se completaron los 25 hitos principales de I y los 73 de II. El conteo
excluye subtareas y asuntos trasladados. El alcance de cada prueba importa
más que la cantidad de casillas marcadas.

| Resultado verificado | Límite de la conclusión |
|---|---|
| [Correspondencia de Barandes](08-stochastic-quantum-theorem.md). En dimensión finita, toda matriz estocástica admite una realización unitaria con entorno. Para una matriz de tamaño $N$, un entorno de $N$ estados alcanza y es necesario en el peor caso. | Fijamos la preparación del entorno. Las transiciones desde el instante inicial dejan abiertas las correlaciones entre tiempos y las respuestas a intervenciones. |
| [Medición](09-measurement-and-born-rule.md), [decoherencia](10-collapse-and-decoherence.md) y [sistemas compuestos](11-composite-systems.md). Hay modelos de aparatos, registros, eventos de división, ausencia de señalización y cotas de Bell. | La construcción usa una regla de composición. Queda por explicar el mecanismo físico que produce registros separados. |
| [Partículas idénticas](14-identical-particles.md), [operadores](15-infinite-dimensions.md) y [continuo](16-processes-on-a-continuum.md). Oscilador, partícula libre, completitud de las sturmianas de Coulomb y espectro del hidrógeno con multiplicidad espacial $n^2$ en los niveles ligados. | La parte topológica del intercambio, la continuidad absoluta de la parte continua del espectro y el límite de una regla discreta siguen siendo preguntas diferentes. |
| [Circuitos](18-quantum-computing.md). Lecturas parciales y adaptativas, Deutsch–Jozsa, Grover, Fourier y Shor para hallar un divisor propio. | El costo usa las operaciones especificadas en el capítulo. Falta comparar simuladores a igual precisión, con preparación, calibración y muestreo incluidos. |

### III y V · De la representación a la predicción

| Pregunta | Evidencia y próxima prueba |
|---|---|
| ¿Qué recuerda el proceso? | En el [capítulo 13](13-what-a-process-remembers.md), dos historias de campos dan la misma familia de probabilidades hasta un corte y distintos resultados tras la misma continuación. Con futuros arbitrarios hay que conservar los estados condicionados. Con controles restringidos puede bastar menos. |
| ¿Cuánto cuesta esa memoria? | Los cinco ensayos de [III.0](13-what-a-process-remembers.md) incluyen el predictor de dos pruebas y la cota de al menos $K-1$ estados para $K$ probabilidades exactas de una rotación específica con una cadena de Markov homogénea y lectura fija. Falta una comparación en bits y tiempo a error fijo. |
| ¿Qué pasa al componer? | En dos entradas de prueba del circuito de Fourier, la distribución intermedia completa coincide y las salidas tienen soportes disjuntos. El error óptimo común en variación total es $1/2$. Un bit selecciona entre esas dos leyes si ya las conocemos. Generarlas mediante una actualización común sigue abierto. |
| ¿Dónde reside la información? | En el [capítulo 19](19-integer-walk.md), tres sitios y tres pasos dan CHSH $5/2$. En otra prueba, dos fuentes dan $6/5$ frente a la cota bilocal 1. Dos ternas por consulta reproducen el cálculo conjunto. Todavía dependen de los ajustes y resultados consultados. |
| ¿Qué geometría revelan los pulsos? | El [capítulo 20](20-pulse-geometry.md) recupera distancias con enlaces unitarios y acceso completo. Con relojes afines y demoras estables distintas se identifican ritmos relativos, posibilidad de influencia y conexiones indispensables. Los tiempos de ida pueden seguir ambiguos. Los enlaces y los relojes son supuestos. |

El bit usado para representar amplitudes complejas con números reales en el capítulo 12, el bit que distingue las dos pruebas de Fourier
y el registro de un canal del capítulo 19 cumplen funciones diferentes.
Antes de identificar dos descripciones hay que igualar los controles,
los datos compartidos y el costo de producir cada salida.

### La pregunta común

El predictor del qubit presupone un conjunto de estados y una regla de
rotación. La red de Bell presupone cómo se combinan dos fuentes. El mapa
de pulsos presupone rutas y relojes. Cada modelo da predicciones exactas
dentro de su dominio. **La prueba decisiva es usar una misma preparación,
una misma regla de actualización y una misma descripción de los registros
cuando cambiamos el control.** Si para cada cambio hay que introducir de
nuevo la respuesta buscada, el modelo todavía no es autónomo.

En la etapa V también queremos determinar si se puede prescindir de la
estructura compleja. Escribir las ecuaciones con números reales puede
conservar toda la información de las fases. Para evaluar esa hipótesis
hay que identificar las operaciones admitidas y cualquier recurso compartido.

## Un experimento, cuatro controles

**Modelo verificado.** Usamos las [dos historias del capítulo 17](17-gravity.md#dos-historias-que-un-reloj-podría-distinguir).
Una fuente clásica empieza con signo positivo o negativo con igual
probabilidad. Mantiene el signo con probabilidad $q$ y lo cambia con
probabilidad $1-q$. En cada intervalo imprime sobre una sonda una fase
relativa $+\alpha$ o $-\alpha$ según el signo. La sonda empieza en
$|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$. La pregunta final es si vuelve
a ese estado. El control intermedio actúa solo sobre la sonda.

Lean demuestra las cuatro leyes de la tabla. Combinamos la idea de [eco de Hahn](https://doi.org/10.1103/PhysRev.80.580)
con la comparación de intervenciones de [Pollock y colaboradores](https://arxiv.org/abs/1801.09811).

| Acción entre intervalos | Probabilidad de retorno | Si $\alpha=\pi/4$ y $q=1$ |
|---|---:|---:|
| Dejar evolucionar | $1-q\sin^2\alpha$ | $1/2$ |
| Intercambiar los dos niveles mediante $X$ | $1-(1-q)\sin^2\alpha$ | $1$ |
| Medir en la base $0,1$ y descartar el resultado | $1/2$ | $1/2$ |
| Volver a preparar la sonda en $\lvert+\rangle$ | $\cos^2(\alpha/2)$ | $(2+\sqrt2)/4$ |

El intercambio invierte el signo de la fase acumulada en el primer
intervalo. Las historias que antes sumaban sus fases ahora las cancelan.
En cada intervalo por separado la fuente sigue dando 50/50. Con $q=0$
se invierten los dos primeros resultados del ejemplo. Con $q=1/2$ ambos
coinciden. Si $\sin\alpha=0$, ninguna de estas lecturas determina $q$.

El [capítulo 13](13-what-a-process-remembers.md#cuatro-controles) deduce la
actualización, la correlación perdida y las cotas de error. La fuente es clásica.

[El eco entre dos marcas](13-what-a-process-remembers.md#el-eco-entre-dos-marcas) compara cuatro controles con esperas independientes y repetidas.

[Marcas independientes y memoria de posición](20-pulse-geometry.md#marcas-independientes-y-memoria-de-posición) muestra que un registro sin memoria puede coexistir con un corte que no divide la ley de posición. Un bit clásico explica la prueba entre dos marcas.

[Ocho estados clásicos](20-pulse-geometry.md#ocho-estados-clásicos) determina el costo de un conjunto más amplio de pruebas. Con el sitio conocido hacen falta cuatro estados internos. [Memoria y precisión](20-pulse-geometry.md#memoria-y-precisión) calcula el error óptimo de las dos consultas inmediatas. [Cuándo se acumula el error](20-pulse-geometry.md#cuándo-se-acumula-el-error) distingue una codificación inicial de la compresión repetida. Falta cobrar el costo del registro.

## Cómo seguimos

1. **Variar el signo durante la espera.** ¿Podemos separar la memoria
   de una fuente autónoma de la incertidumbre del reloj?
2. **Extender la predicción a dos sistemas.** Exigir una regla que
   genere las 64 probabilidades de la red de Bell y prediga un ajuste
   adicional elegido antes de calibrar. Comparar datos por pareja,
   estado conjunto y representación real con un bit compartido. Auditar
   la independencia de las fuentes. Una prueba sensible a fases
   complejas deberá ir más allá de las lecturas reales actuales.
3. **Medir el costo computacional.** Generar las distribuciones de
   prueba de Fourier desde el circuito. Comparar con permutaciones,
   pares de Hadamard que se cancelan y circuitos de Clifford. Separar
   calcular una probabilidad de producir muestras. Un defecto de
   división grande también aparece en circuitos fáciles de simular.
4. **Recuperar la materia.** En paralelo, fijar dos modos en un anillo,
   ventanas de detección y tiempo físico. Acotar cómo cambian las
   probabilidades al refinar la grilla. Separar malla, truncamiento,
   preparación y redondeo. Pasar al oscilador y al hidrógeno cuando
   exista una cota transferible. Quedan por recuperar las interacciones,
   los campos y el límite relativista común.
5. **Poner a prueba una ley nueva.** Podemos empezar ya con el
   [reloj en geometría fija](17-gravity.md), siguiendo a
   [Zych y colaboradores](https://arxiv.org/abs/1105.4531). Para avanzar
   hacia la unificación hace falta una ley que haga que la materia
   modifique la geometría y que esta afecte a la materia. Exigir
   conservación, consistencia causal, límite de campo débil y una
   diferencia medible con parámetros fijados de antemano. Si desaparece
   al refinar la grilla o la reproduce el ruido calibrado, registrar
   exactamente qué alternativas siguen siendo indistinguibles.

## IV · Cómo controlar la evidencia

En `baa026d` había 1.035 declaraciones pendientes de revisión
humana en [TRUSTED.md](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/TRUSTED.md).
Lean verifica las consecuencias de las definiciones. Revisar que esas
definiciones representen la pregunta física es otra tarea. Empezar por
el proceso, la dilatación, la división, el predictor, la independencia
de las fuentes y los relojes. Mantener la réplica externa, la
documentación y los aportes a Mathlib en paralelo.

El [plan completo](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md)
también conserva los problemas de entornos mínimos, homogeneidad temporal,
termodinámica, teoría de campos, topología, libertad de representación y
localidad causal. El orden de trabajo es una propuesta del proyecto.
Una demostración de imposibilidad o de equivalencia bajo hipótesis precisas
también puede cerrar una pregunta.
