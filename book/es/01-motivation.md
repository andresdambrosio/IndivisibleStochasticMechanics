# 1. Por qué reformular la mecánica cuántica

## La teoría que funciona y que nadie entiende

La mecánica cuántica es la teoría física con más éxito predictivo de la historia. Sin
embargo, su formulación de libro de texto, la de Dirac (1930) y von
Neumann ([1932](https://doi.org/10.1515/9781400889921)), tiene una estructura incómoda:

1. Representamos un estado puro por un vector de norma uno $|\psi\rangle$ en un espacio
   de Hilbert. Una fase global, como multiplicar todo el vector por $-i$, no cambia
   el estado físico.
2. Para un sistema cerrado usamos la **evolución unitaria** de Schrödinger.
3. Para una medición proyectiva ideal usamos la **regla de Born**
   ([Born, 1926](https://doi.org/10.1007/BF01397477)) para calcular las probabilidades
   y el **postulado de proyección** para asignar un estado una vez conocido el resultado.
   Para una base ortonormal, la probabilidad del resultado $i$ es
   $P(i)=|\langle i|\psi\rangle|^2$.

Ahí aparece el **problema de la medición**. ¿Por qué hay dos leyes de evolución?
¿Qué cuenta como una medición? ¿Qué representa $|\psi\rangle$? Para ver cómo se
conectan las tres preguntas, vamos a seguir un mismo experimento hasta el final.

### ¿Cómo puede ser determinista una teoría que predice probabilidades?

Prepará un sistema de dos niveles, un *qubit*, en $|0\rangle$. El otro estado de
la base es $|1\rangle$. El hamiltoniano $H$ determina cómo evoluciona el sistema.
Si es independiente del tiempo, la ecuación de Schrödinger y su solución son

$$i\hbar\frac{d}{dt}|\psi(t)\rangle=H|\psi(t)\rangle,\qquad
|\psi(t)\rangle=U(t)|\psi(0)\rangle,\qquad U(t)=e^{-iHt/\hbar}.$$

Tomemos el ejemplo del [capítulo 6](06-indivisible-qubit.md). Elegimos unidades
en las que $\hbar=1$ y un hamiltoniano $H=\sigma_x$ que intercambia los dos
vectores de la base. Como aplicarlo dos veces da la identidad, las potencias
pares de la exponencial forman el coseno y las impares, el seno. Así obtenemos

$$|\psi(t)\rangle=\cos t\,|0\rangle-i\sin t\,|1\rangle.$$

Si medimos en esa base, la regla de Born da $P(1)=\sin^2 t$. A mitad del
recorrido, en $t=\pi/4$, los dos resultados son equiprobables. En $t=\pi/2$,
si dejamos evolucionar al qubit sin intervenir, obtenemos $1$ con certeza.

¿Qué significan las cuatro propiedades de esta evolución?

- **Determinista.** Fijados el estado inicial y $H$, hay un único estado en
  $t=\pi/4$, la superposición $(|0\rangle-i|1\rangle)/\sqrt{2}$. Podemos
  predecir exactamente ese estado aunque no sepamos qué resultado va a dar
  una medición en esa base.
- **Continua.** Si cambiás un poco el tiempo, el vector cambia un poco.
  En nuestro ejemplo, el seno y el coseno pasan por todos los valores
  intermedios. Los resultados posibles de la medición siguen siendo discretos.
- **Reversible.** Si conocés el estado final y cuánto tiempo evolucionó bajo
  $H$, podés recuperar el inicial aplicando $U(-t)$. Que exista la inversa
  matemática no garantiza que sea fácil implementarla en el laboratorio.
- **Unitaria.** Imaginá que hacés girar dos flechas juntas. Se conservan sus
  longitudes y el ángulo entre ellas. En el espacio de Hilbert se conserva el
  producto interno completo, incluso su parte imaginaria. Si $U^\dagger$ es la
  matriz transpuesta y conjugada de $U$, esto se escribe

$$U^\dagger U=UU^\dagger=I,\qquad
\langle U\phi|U\psi\rangle=\langle\phi|U^\dagger U|\psi\rangle
=\langle\phi|\psi\rangle.$$

Al tomar $\phi=\psi$ vemos que la norma se conserva. Por eso las probabilidades
siguen sumando uno aunque cada una cambie. También vemos que $U^{-1}=U^\dagger$.
Así, la unitariedad implica reversibilidad. La inversa por sí sola no alcanza
para garantizar unitariedad. Por ejemplo, duplicar la longitud de cada vector
es invertible y cambia la norma. La continuidad, a su vez, describe cómo varía
$U(t)$ con el tiempo. El [capítulo 5](05-born-representation.md) desarrolla
estas ideas.

### ¿Qué cambia si medimos a mitad de camino?

Repetí el experimento, pero ahora medí en $t=\pi/4$. Para una medición ideal
en nuestra base, la segunda regla de evolución dice que, al conocer el resultado,
asignamos al qubit el estado correspondiente. Este es el **colapso**.

$$\frac{|0\rangle-i|1\rangle}{\sqrt{2}}\longrightarrow
\begin{cases}
|0\rangle & \text{con probabilidad }1/2,\\
|1\rangle & \text{con probabilidad }1/2.
\end{cases}$$

La elección es aleatoria y la actualización se idealiza como un salto. Si
obtuviste $0$, ¿podés reconstruir el estado anterior? Tanto $|0\rangle$ como
la superposición de arriba podían dar ese resultado. La proyección seguida de
normalización pierde información y, en general, no se puede invertir. Por eso
no puede ser una evolución unitaria del qubit.

Ahora dejá que el qubit evolucione otro intervalo $\pi/4$ con el mismo $H$.
Si salió $0$, la probabilidad de terminar en $1$ es $\sin^2(\pi/4)=1/2$.
Si salió $1$, la de seguir en $1$ es $\cos^2(\pi/4)=1/2$. Aunque descartes
el registro intermedio, la probabilidad final es

$$P(1)=\tfrac12\cdot\tfrac12+\tfrac12\cdot\tfrac12=\tfrac12.$$

**Sin medición intermedia obteníamos siempre $1$. Con ella obtenemos $1$ la
mitad de las veces.** ¿Dónde quedó la otra mitad? Sin medición, las dos
amplitudes para volver a $0$ se cancelan, porque
$(1/\sqrt{2})^2+(-i/\sqrt{2})^2=0$. Cuando el aparato deja registros
distinguibles, sumamos las probabilidades de esas alternativas. Esta diferencia
entre sumar amplitudes y sumar probabilidades va a ser central en el capítulo 6.
En el [capítulo 18](18-quantum-computing.md) repetimos la prueba con dos
compuertas de una computadora cuántica.

### ¿Qué cuenta como una medición?

Un detector puede guardar el resultado mientras el laboratorio está vacío.
Para entender qué hace falta, incluyamos al detector en el sistema cuántico,
como hizo [von Neumann (1932, cap. VI)](https://doi.org/10.1515/9781400889921).
Llamemos $|A\rangle$ al estado listo para medir y $|A_0\rangle$, $|A_1\rangle$
a dos posiciones distinguibles de la aguja. Escribir dos vectores juntos
describe el estado conjunto del qubit y el aparato. Un buen detector debe cumplir

$$|0\rangle|A\rangle\longrightarrow |0\rangle|A_0\rangle,\qquad
|1\rangle|A\rangle\longrightarrow |1\rangle|A_1\rangle.$$

Si el conjunto está cerrado, su evolución es unitaria y, en particular, lineal.
Aplicarla a una suma equivale a aplicarla a cada término con su coeficiente.
En nuestro experimento eso obliga a que

$$\frac{|0\rangle-i|1\rangle}{\sqrt{2}}|A\rangle
\longrightarrow
\frac{|0\rangle|A_0\rangle-i|1\rangle|A_1\rangle}{\sqrt{2}}.$$

El estado final está **entrelazado**. La aguja y el qubit concuerdan en cada
término, pero la ecuación conserva ambos términos. Si agregamos una cámara,
cada término incorpora la foto correspondiente. ¿Cómo pasamos de esa suma
a la única foto que encontramos al revisar una corrida?

La **decoherencia** explica por qué cuesta tanto observar interferencia entre
registros macroscópicos. Por ejemplo, la luz dispersada por la aguja lleva al
entorno información sobre su posición. Cuanto más distinguibles son esas huellas,
menor es la interferencia observable en el sistema y el aparato. Esto explica
por qué podemos tratar los registros como alternativas clásicas en la práctica.
Por sí solo, el cálculo no selecciona una de ellas
([Zurek, 2003](https://arxiv.org/abs/quant-ph/0105127),
[Myrvold, §4](https://plato.stanford.edu/entries/qt-issues/)).

### ¿Qué representa el estado cuántico?

Si $|\psi\rangle$ describe por completo la realidad física de un sistema
individual, el salto parece exigir un mecanismo físico. Si expresa lo que un
agente espera observar, es natural que cambie al recibir información. Pero
incluso en esa lectura hay que explicar por qué instalar el detector cambia
las estadísticas aunque nadie consulte el registro.

Volvamos a la aguja. Distintas propuestas le dan papeles distintos al estado
y al resultado ([Myrvold, §§3–4](https://plato.stanford.edu/entries/qt-issues/)).

- **Copenhague.** En la lectura de Bohr, describimos el montaje y el registro
  en términos clásicos. El montaje especifica qué magnitud podemos atribuir
  al sistema en ese experimento.
- **Muchos mundos.** En la propuesta de Everett, el estado global conserva
  ambos términos. En cada rama, el observador registra un resultado definido.
- **Mecánica de Bohm.** Además de la función de onda hay una configuración
  real de las partículas. Las posiciones de las partículas de la aguja
  determinan qué marca.
- **Colapso objetivo.** Modelos como el de Ghirardi, Rimini y Weber modifican
  la dinámica para que las superposiciones de posiciones macroscópicamente
  distintas se reduzcan espontáneamente. En principio se pueden buscar
  desviaciones de la evolución unitaria.
- **QBismo.** El estado expresa las expectativas personales de un agente
  sobre las consecuencias de sus acciones. El agente las actualiza al
  experimentar un resultado ([Fuchs, Mermin y Schack, 2014](https://arxiv.org/abs/1311.5253)).

En los [capítulos 9](09-measurement-and-born-rule.md) y
[10](10-collapse-and-decoherence.md) vamos a volver a la aguja con otra
pregunta. Si el aparato tiene en todo instante una configuración definida,
¿cómo recuperamos las probabilidades de la mecánica cuántica, incluida la
diferencia entre medir y dejar evolucionar al qubit?

## La propuesta de Barandes

Barandes ([Barandes, 2023a](https://arxiv.org/abs/2302.10778), [Barandes, 2025](https://arxiv.org/abs/2507.21192)) propone darle la vuelta al orden habitual. En
nuestras palabras:

> Un sistema cuántico **es** un sistema que, en cada instante, está en una configuración
> definida (una de las posibles $i \in \mathcal{C}$), y que salta entre configuraciones
> de forma aleatoria siguiendo leyes probabilísticas *ordinarias*.

Lo que no es ordinario es el tipo de ley. En un proceso de Markov, la probabilidad de
ir de $j$ en el instante $0$ a $i$ en el instante $t$ se puede descomponer pasando por
cualquier instante intermedio $t'$:

$$\Gamma(t \leftarrow 0) = \Gamma(t \leftarrow t')\,\Gamma(t' \leftarrow 0).$$

Barandes trabaja con procesos en los que esta descomposición **no** existe en general.
A esos procesos los llama **indivisibles**. Las leyes solo dicen cómo se condiciona
respecto del instante inicial, y no paso a paso.

El resultado central de Barandes, la **correspondencia estocástico-cuántica**
([Barandes, 2023a](https://arxiv.org/abs/2302.10778), [Barandes, 2023b](https://arxiv.org/abs/2309.03085)), dice lo siguiente:

- Toda familia unitaria con $U(0)=\mathbb 1$ define un proceso estocástico
  generalizado mediante $\Gamma_{ij}(t)=|U_{ij}(t)|^2$. Puede ser indivisible.
  Si $U(t)=\mathbb 1$ para todo $t$, cualquier instante sirve como corte.
- En dimensión finita, todo proceso estocástico generalizado admite una
  realización unitaria en un espacio posiblemente mayor. Ver el [capítulo 8](08-stochastic-quantum-theorem.md).

La correspondencia reproduce las probabilidades de transición desde la
preparación inicial. Para predecir registros en varios tiempos hace falta
especificar cómo se obtienen, como veremos en el [capítulo 13](13-what-a-process-remembers.md).

Barandes interpreta la versión estocástica del siguiente modo.

- La función de onda deja de ser un objeto físico y pasa a ser una herramienta de
  cálculo.
- No hay colapso como proceso físico: medir es actualizar probabilidades ordinarias.
- La interferencia, el entrelazamiento y los observables que no conmutan **aparecen solos**
  a partir de la indivisibilidad.

## Qué aporta formalizar

Esta sección es la motivación de este proyecto, no de Barandes.

La correspondencia es una afirmación matemática precisa, y por eso se puede verificar.
Hay tres razones para hacerlo en Lean:

1. **Rigor.** En fundamentos de la física es fácil deslizar supuestos sin darse cuenta.
   Lean obliga a escribir cada hipótesis.
2. **Colaboración.** Podemos comprobar la prueba de otra persona en nuestra
   máquina y revisar juntos si el enunciado expresa la pregunta física.
3. **Extensión.** Para llevar la teoría más allá (espacios continuos, campos,
   relatividad), hace falta una base sólida. Cada resultado nuevo se apoya en los
   anteriores, que ya están verificados.

## Lo que esta teoría no es (todavía)

Conviene ser honestos. El propio Barandes presenta su formulación como empíricamente
equivalente a la mecánica cuántica: tal como está formulada, la mecánica estocástica
indivisible **hace las mismas predicciones** que la mecánica cuántica. Por eso, "reemplazar" la
mecánica cuántica significa hoy reemplazar su *ontología*, es decir, qué existe según la
teoría, y no sus predicciones. Si hay física nueva, aparecerá al explorar los bordes:
qué procesos son físicamente admisibles, qué pasa con las estadísticas en varios
instantes, cómo se lleva la teoría con la relatividad. De eso trata la Parte IV.

## Lecturas

- J. A. Barandes, *The Stochastic-Quantum Correspondence*,
  [arXiv:2302.10778](https://arxiv.org/abs/2302.10778); Philosophy of Physics 3(1): 8
  (2025). Es el texto base.
- J. A. Barandes, *Quantum Systems as Indivisible Stochastic Processes*,
  [arXiv:2507.21192](https://arxiv.org/abs/2507.21192); Stud. Hist. Phil. Sci. 119,
  102213 (2026). Es una versión más corta y conceptual.
- J. A. Barandes, *The Stochastic-Quantum Theorem*,
  [arXiv:2309.03085](https://arxiv.org/abs/2309.03085). Contiene el teorema en detalle.
