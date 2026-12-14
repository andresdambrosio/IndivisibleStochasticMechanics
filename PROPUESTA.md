# ¿Podemos calcular sin función de onda?

Esta propuesta desarrolla las etapas [III.0](ROADMAP.md#iii0-predicting-from-experiments) y [III.5](ROADMAP.md#iii5-from-a-grid-to-detector-probabilities) del plan de investigación. Lean ya verifica los primeros tres hitos de III.0 para los controles del qubit.
La cota de memoria de Markov, el ejemplo compuesto y el límite de grilla siguen abiertos.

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

## Próximo teorema para Lean

Fijemos $c=3/5,\ s=4/5$, preparación $(1,1/2)$ y lectura solo al final de cada ensayo. Sea $p_k$ la probabilidad después de $k$ pasos. Para $K$ valores exactos, desde $k=0$ hasta $K-1$, propongo demostrar la siguiente cota.

> Si $p_k=b^\top M^k a$ para esos valores, donde $a$ es una distribución fija, $M$ es una única matriz estocástica por columnas con $m$ estados y $0\le b_i\le1$ es una lectura fija, entonces $m\ge K-1$.

**Bosquejo matemático pendiente de Lean.** La señal centrada $z_k=2p_k-1$ satisface $z_{k+2}=(6/5)z_{k+1}-z_k$ con $z_0=1,z_1=3/5$. Para el modelo de Markov, la señal centrada es $(2b-\mathbf 1)^\top M^k a$. Cayley–Hamilton le da una recurrencia mónica de orden $m$. El producto de ambos polinomios anula la diferencia de las señales. Coincidir en los primeros $m+2$ términos forzaría la igualdad para siempre.

El polinomio mínimo de la primera sucesión real es $X^2-(6/5)X+1$. Es irreducible sobre los reales y la sucesión es no nula. Por lo tanto, la igualdad perpetua obligaría a que las raíces $(3\pm4i)/5$ fueran autovalores de $M$. Los autovalores de módulo uno de una matriz estocástica finita son raíces de la unidad, por la descomposición en clases y Perron–Frobenius. Aquí la suma de las dos raíces es $6/5$, un racional no entero, imposible para una suma de raíces de la unidad. Luego $K<m+2$.

Un reloj de $K$ estados con una lectura precargada por estado proporciona una cota superior para ese horizonte. El número de estados difiere del número de bits y también del costo de especificar la lectura. La cota inferior exacta deja abierta la aproximación con ruido, los modelos con reloj externo y las leyes con memoria no markoviana. Véanse [Wolf y Pérez-García](https://arxiv.org/abs/0901.2542) y [Fanizza, Lumbreras y Winter](https://arxiv.org/abs/2209.11225).

## De un qubit al circuito de Fourier

En la implementación de Shor con módulo 15, base 2 y 256 exponentes, comparar dos entradas de prueba de la primera capa de Hadamard, 0 y 128. La segunda cambia el signo en la mitad superior de la superposición. La distribución completa antes de Fourier sigue siendo la misma porque las compuertas modulares son permutaciones. El orden es 4.

- Para la entrada 0, los únicos resultados posibles son 0, 64, 128 y 192.
- Para la entrada 128, al emparejar $j$ con $j+128$ en cada clase de residuos aparece el factor $1-(-1)^k$. Todos los resultados pares se anulan.

Una regla estocástica común aplicada a la misma distribución intermedia da la misma salida para ambas entradas. Como las salidas correctas tienen distancia de variación total 1, la desigualdad triangular exige un error de al menos 1/2 en una de ellas. La mezcla equiprobable de las dos salidas alcanza esa cota para el par. Esto no es una cota de complejidad para factorizar. La ejecución estándar de Shor usa la entrada 0.

El [control reproducible](scripts/check_predictive_memory.py) verifica con aritmética exacta dos protocolos del qubit, la recurrencia para 101 tiempos y los soportes del ejemplo de Fourier. La verificación de Fourier usa la referencia de fases mediante aritmética polinómica. Las pruebas generales y el predictor autónomo compuesto siguen abiertos.

## III.5 · Del modelo discreto a los detectores

El capítulo 16 ya incluye la completitud de las sturmianas de Coulomb y el espectro de hidrógeno en `Hydrogen.Model.spectrum`. Falta responder otra pregunta. ¿Una regla sobre una grilla finita produce las mismas probabilidades observables al refinar la grilla?

Empezaría con una partícula libre en un anillo y dos modos que interfieren. Mantendría fijos la preparación física, las ventanas del detector y el intervalo temporal. Acotaría el error de variación total separando malla, paso temporal, truncamiento de energía y precisión. [Nakamura y Tadano](https://arxiv.org/abs/1903.10656) ofrecen un antecedente de convergencia de operadores en una red. La recuperación de probabilidades del detector a partir de una regla predictiva requiere su propia prueba.

La hipótesis de un espaciado fundamental necesitaría una ley independiente que fijase la escala. La dependencia de la discretización elegida es una primera explicación que habría que descartar antes de atribuir una discrepancia a nueva física. Mantendría las pruebas de Bell y causalidad antes de proponer un acoplamiento gravitatorio.
