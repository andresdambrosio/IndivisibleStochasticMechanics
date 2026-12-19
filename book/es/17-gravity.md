# 17. Cómo buscar física nueva con un reloj cuántico

> 🚧 Lean verifica los registros del [capítulo 10](10-collapse-and-decoherence.md)
> y la ley de retorno de la fuente clásica de dos signos en el
> [capítulo 13](13-what-a-process-remembers.md#cuatro-controles).
> El [reloj discreto](20-pulse-geometry.md#un-reloj-de-cuatro-sitios) usa pasos externos.
> Queda por vincular sus marcas con el tiempo propio y acoplar materia y geometría.

Imaginá que preparás un átomo que puede recorrer dos caminos y volver al mismo
detector. Mantenés un camino más alto que el otro durante un tiempo. El átomo lleva
un reloj. Al reunir los caminos, ¿podrías averiguar por cuál pasó mirando la hora?

La pregunta tiene una segunda parte. Si el reloj nos da información sobre el
camino, ¿qué les pasa a las franjas de interferencia aunque nadie mire la hora?

Vamos a separar dos problemas. Primero damos por conocida la geometría del
espacio-tiempo y calculamos qué registra el detector. Después preguntamos cómo
determinar esa geometría si la propia materia que estamos describiendo la modifica.
El segundo problema es el que nos acerca a la unificación.

## Cuánto tiempo pasó por cada camino

El **tiempo propio** es el que acumularía un reloj ideal a lo largo de su
trayectoria. Dos relojes que parten juntos y vuelven a encontrarse pueden
discrepar. Llamemos $\tau_a$ y $\tau_b$ a sus lecturas y
$\Delta\tau=\tau_b-\tau_a$ a la diferencia.

En un campo débil y aproximadamente uniforme, si el brazo $b$ se mantiene
$\Delta h$ más alto durante un intervalo $T$ y podemos despreciar las diferencias
de movimiento y los trayectos de entrada y salida, la contribución de esa espera es

$$\Delta\tau \simeq \frac{g\,\Delta h}{c^2}T.$$

Acá $g$ es la aceleración gravitatoria local y $c$ la velocidad de la luz.
Con un metro de desnivel durante un segundo son apenas $1{,}1\times10^{-16}$
segundos. En un experimento real hay que calcular las trayectorias y especificar
cuándo arranca el reloj. [Roura](https://arxiv.org/abs/1810.06744) explica por
qué esa distinción importa en interferómetros de átomos en caída libre.

## Un reloj de dos niveles

Sigamos la propuesta de [Zych, Costa, Pikovski y Brukner](https://arxiv.org/abs/1105.4531).
Usamos dos niveles internos del átomo separados por una energía $\hbar\omega$.
El reloj marca la hora mediante la fase relativa entre ellos. Si lo iniciamos en
una superposición de igual peso, después de un tiempo propio $\tau$ su estado es

$$|c(\tau)\rangle=\frac{|0\rangle+e^{-i\omega\tau}|1\rangle}{\sqrt{2}}.$$

Los estados del reloj en cada brazo hacen el trabajo de los dos registros del
capítulo 10. Su producto interno es

$$s=\langle c(\tau_a)|c(\tau_b)\rangle
=\frac{1+e^{-i\omega\Delta\tau}}{2}
=e^{-i\omega\Delta\tau/2}\cos(\omega\Delta\tau/2).$$

Para leer el efecto, variá una fase $\phi$ en uno de los brazos. Incluimos
en $\phi$ las demás fases del recorrido. En un interferómetro balanceado ideal,
la amplitud en la salida $+$ es el vector
$(|c(\tau_a)\rangle+e^{i\phi}|c(\tau_b)\rangle)/2$.
Al calcular su norma al cuadrado obtenemos la probabilidad de un clic,

$$P_+(\phi)=\frac{1+\operatorname{Re}(e^{i\phi}s)}{2}.$$

El máximo y el mínimo al barrer $\phi$ son $(1+|s|)/2$ y $(1-|s|)/2$.
Así podemos medir la **visibilidad** contando clics,

$$V=\frac{P_{\max}-P_{\min}}{P_{\max}+P_{\min}}
=|s|=\left|\cos(\omega\Delta\tau/2)\right|.$$

| Diferencia de fase del reloj | ¿Se distinguen los caminos por la hora? | Visibilidad |
|---|---|---|
| Cero | Ambos relojes marcan lo mismo | 1 |
| Media vuelta | Las lecturas son ortogonales | 0 |
| Una vuelta entera | Los relojes vuelven a coincidir | 1 |

La última fila da una pista experimental. Al aumentar la diferencia de tiempo
propio, **las franjas pueden volver**. El reloj es periódico. Una vuelta entera
borra la distinción que permitía hacer media vuelta. Las filas comparan corridas
con distintas duraciones y sin otros registros del camino. Una foto guardada
a mitad de la corrida cambiaría el experimento.

Hay un control experimental para esta idea. [Margalit y colaboradores](https://arxiv.org/abs/1505.05765)
hicieron que las dos partes de un reloj atómico avanzaran a ritmos distintos para
**simular** una diferencia de tiempo propio. [Zhou y colaboradores](https://arxiv.org/abs/1802.09235)
estudiaron cómo se relacionan el contraste y la posibilidad de distinguir los
caminos. Podemos calibrar así la respuesta del reloj antes de preguntarnos cuánto
del desfase se debe a la gravedad.

## Qué aporta la descripción estocástica

En el [capítulo 13](13-what-a-process-remembers.md) vimos que dos preparaciones
pueden tener las mismas probabilidades de configuración y futuros distintos.
Acá las poblaciones de los dos niveles del reloj siempre son mitad y mitad.
Sin embargo, el contraste cae y luego se recupera. La fase
relativa importa para predecir la próxima lectura.

En Lean, el ejemplo de registros reales del capítulo 10 da
$\text{divisionDefect}=|\cos\theta|/2$ para **esa familia de evoluciones**.
En nuestro montaje, al compensar la fase de $s$ y elegir el máximo, podemos
reproducir la misma probabilidad final con $\cos\theta=|s|$. ¿Alcanza eso
para identificar el defecto de división con $V/2$? Una sola salida en un
instante no alcanza. El defecto compara todas las columnas y todos los tiempos
posteriores del proceso. El primer objetivo formal es precisar qué hipótesis
sobre la evolución posterior permiten extender esa igualdad.

Hasta acá, un cálculo cuántico con geometría fija reproduce la tabla completa.
Observar el retorno de las franjas confirmaría una predicción de ese modelo.
¿Qué tendría que cambiar para que las teorías dieran respuestas diferentes?

## Cuando la materia también determina la geometría

En relatividad general, la materia y la energía contribuyen a determinar la
geometría. A su vez, la geometría determina los tiempos propios de los relojes.
A esta influencia de la materia sobre el fondo la llamamos **retroacción**.
Si una masa puede ocupar dos posiciones, ¿qué usamos como fuente del campo
que siente un reloj cercano?

Una posibilidad estudiada en gravedad semiclásica es usar el valor esperado
del tensor de energía y momento. La gravedad estocástica de
[Hu y Verdaguer](https://arxiv.org/abs/0802.0658) incorpora también fluctuaciones
de esa fuente. El nombre compartido puede confundir. En la formulación de
Barandes, la [correspondencia estocástico-cuántica](https://arxiv.org/abs/2309.03085)
nos da probabilidades de transición y deja por especificar cómo se acopla la
materia a la geometría.

Exploremos una hipótesis. Si usáramos la configuración efectiva de la masa como
fuente, ¿alcanzaría conocer su distribución en cada instante? El siguiente
ejemplo didáctico del curso permite aislar exactamente qué dato falta.

### Dos historias que un reloj podría distinguir

Dividí la espera en dos intervalos. En cada uno, una fuente puede estar a la
izquierda o a la derecha con igual probabilidad, dada la misma preparación.
Supongamos que un reloj de prueba acumula una fase adicional $+\alpha$ o
$-\alpha$ según el lado, medida respecto de una referencia. Ignoramos el
movimiento entre posiciones. Comparamos dos leyes para la historia de la fuente.

| Ley | Historias equiprobables | Fase total del reloj |
|---|---|---|
| A. La fuente permanece | izquierda–izquierda o derecha–derecha | $+2\alpha$ o $-2\alpha$ |
| B. La fuente cambia de lado | izquierda–derecha o derecha–izquierda | $0$ en ambos casos |

Prepará el reloj en $(|0\rangle+|1\rangle)/\sqrt{2}$ y medí si vuelve a ese
estado. Para una fase total $\Phi$, la probabilidad es
$|(1+e^{-i\Phi})/2|^2=(1+\cos\Phi)/2$. Al promediar las historias obtenemos

$$P_A=\cos^2\alpha,\qquad P_B=1.$$

Con $\alpha=\pi/4$, un modelo predice el retorno en la mitad de las corridas
y el otro en todas. **La diferencia está en la correlación entre los dos
intervalos.** Ambas leyes dan exactamente la misma distribución de la posición
de la fuente en cada intervalo por separado.

Acabamos de distinguir dos modelos de ruido clásico. Para convertir el ejemplo
en una predicción gravitatoria habría que derivar la fase a partir de una
geometría y justificar la ley de las historias. Tampoco hay contradicción con
la correspondencia. Fijamos solo las marginales de la fuente. Si ya conociéramos
la matriz de transición del conjunto fuente–reloj–detector, esa matriz incluiría
la probabilidad de retorno.

La distinción entre probabilidades a cada instante y probabilidades de
historias es central en [Egri y colaboradores](https://arxiv.org/abs/2602.23491).
Para ver qué cambia al exigir una dinámica común a varias preparaciones, leé
también a [Doukas](https://arxiv.org/abs/2602.22095).

## Una segunda prueba con dos masas

Si el ruido clásico imita la señal del reloj, ¿qué ganamos al medir dos
sistemas juntos? [Bose y colaboradores](https://arxiv.org/abs/1707.06050) y
[Marletto y Vedral](https://arxiv.org/abs/1707.06036) proponen buscar
entrelazamiento generado por la interacción gravitatoria entre dos masas.

En un modelo ideal cada masa tiene dos caminos, con amplitudes iniciales
iguales y sin entrelazamiento. Llamemos $\phi_{ab}$ a la fase acumulada
por la pareja de caminos $a,b$. Las cuatro probabilidades de camino siguen
valiendo $1/4$. Pero mirá la matriz de amplitudes y su determinante,

$$A=\frac12\begin{pmatrix}e^{i\phi_{00}}&e^{i\phi_{01}}\\
e^{i\phi_{10}}&e^{i\phi_{11}}\end{pmatrix},\qquad
|\det A|=\frac12\left|\sin\frac{\chi}{2}\right|,$$

$$\chi=\phi_{00}+\phi_{11}-\phi_{01}-\phi_{10}.$$

Un estado puro producto tiene una matriz de rango uno. Así, para $\chi=\pi$
hay entrelazamiento, y para $\chi=0$ no lo hay. Las fases locales que solo
dependen de $a$ o de $b$ se cancelan en $\chi$. Como en el
[capítulo 11](11-composite-systems.md), hay que cambiar las bases de lectura
para acceder a las correlaciones. Con ruido, el argumento del determinante
para estados puros deja de bastar.

¿Qué descartaría un resultado positivo? Hay que especificar cómo se transmite
la interacción y excluir otros acoplamientos. Compará el modelo de canal clásico
de [Kafri, Taylor y Milburn](https://arxiv.org/abs/1401.0946) con los supuestos
que discuten [Hall y Reginatto](https://arxiv.org/abs/1707.07974) y
[Galley y colaboradores](https://arxiv.org/abs/2012.01441). Si la ley propuesta
satisface las hipótesis de [Oppenheim y colaboradores](https://arxiv.org/abs/2203.01982),
también se pueden contrastar conjuntamente la pérdida de coherencia de la materia
y la difusión de las variables clásicas.

## Cómo decidir si encontramos algo nuevo

1. **Fijá la comparación.** Especificá la preparación, el movimiento de la fuente,
   los pulsos del reloj y el detector. Calculá el mismo observable en el modelo
   cuántico de referencia y en la extensión propuesta.
2. **Escribí la ley que falta.** Decí qué determina la geometría, cómo evoluciona
   la fuente y cómo responde el reloj. Exigí predicciones independientes de las
   coordenadas, conservación covariante de la fuente total y compatibilidad con
   la ausencia de señalización. Recuperá el límite de campo débil.
3. **Buscá una diferencia medible.** Variá el tiempo de espera y la distancia a
   la fuente. Calculá la diferencia de probabilidades antes de mirar los datos.
   Repetí con el reloj en un solo nivel de energía para controlar la pérdida de
   contraste debida a otros efectos. Estimá ruido de fase, vibraciones e
   incertidumbre en las trayectorias.
4. **Decidí qué descartaría la hipótesis.** Si ambos modelos coinciden para todo
   el protocolo, demostramos equivalencia en ese régimen. Si difieren, cuantificá
   qué precisión permitiría excluir el acoplamiento propuesto. Una discrepancia
   con el modelo ideal admite explicaciones ordinarias que hay que contrastar.

## Para investigar y formalizar

- Calculá $P_+(\phi)$ con el reloj inicialmente en $|0\rangle$. ¿Puede el reloj
  guardar información del camino en ese caso?
- Reproducí el cálculo del capítulo 13. Si la probabilidad de permanecer es
  $q$, demostrá que el retorno vale $1-q\sin^2\alpha$. ¿Cuándo podés inferir
  $q$ a partir de una medición de la frecuencia de retorno?
- En Lean, partí de `overlap_recordState` y `decoheredProcess_divisionDefect`
  en `Examples/DecoheredQubit.lean`. Separá la prueba sobre las dos amplitudes
  de cualquier hipótesis gravitatoria. Después usá `ISM.FourControls.joint`
  para recuperar las cuatro historias y compará tu resultado con `ISM.FourControls.laws`.

El [plan de investigación, etapa III.2](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/ROADMAP.md#iii2-gravity-and-new-predictions)
recoge estas tareas y el paso de una geometría fija a una dinámica acoplada.
