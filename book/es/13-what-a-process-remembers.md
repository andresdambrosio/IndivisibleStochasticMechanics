# 13. Memoria predictiva, controles, eco y Fourier

> Código: `IndivisibleStochasticMechanics/Examples/FieldReversal.lean`,
> `IndivisibleStochasticMechanics/Stochastic/Experiment.lean`,
> `IndivisibleStochasticMechanics/Examples/TimedProbe.lean`,
> `IndivisibleStochasticMechanics/Examples/FourControls.lean`,
> `IndivisibleStochasticMechanics/Examples/PredictiveQubit.lean`,
> `IndivisibleStochasticMechanics/Examples/PredictiveComparison.lean`,
> `IndivisibleStochasticMechanics/Stochastic/Peripheral.lean`,
> `IndivisibleStochasticMechanics/Examples/MarkovMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/MarkovPrecision.lean`,
> `IndivisibleStochasticMechanics/Examples/FourierMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/Memory.lean`,
> `IndivisibleStochasticMechanics/Examples/QubitMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/TriangleMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/BohrMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/GenericMemory.lean` y
> `IndivisibleStochasticMechanics/Examples/TiltedQubitMemory.lean`

## La idea física

Una cadena de Markov no necesita memoria: la configuración de ahora, junto con la ley de
ahora en adelante, fija la estadística del futuro. El capítulo 4 dijo que un proceso
indivisible no funciona así. En un proceso indivisible hay al menos un
corte $t_1$ en el que $\Gamma(t_1)$ no alcanza para reiniciar el proceso
([Barandes, 2023a](https://arxiv.org/abs/2302.10778)).
Este capítulo hace la pregunta cuantitativa que hay detrás de esa afirmación:

> En un instante intermedio $t_1$, **¿qué información extra**, además de las
> probabilidades de transición $\Gamma$, necesita el futuro?

La respuesta llega en cinco pasos, cada uno más fino que el anterior:

1. **Hace falta algo de memoria.** Ni siquiera toda $\Gamma$ hasta $t_1$, junto con la
   dinámica completa después de $t_1$, fija $\Gamma$ de ahí en adelante.
2. **Si el futuro puede ser cualquier evolución**, la memoria necesaria son exactamente los
   estados cuánticos condicionados a cada configuración inicial.
3. **Si el futuro es un hamiltoniano fijo**, hace falta menos: solo lo que el futuro puede
   "ver", que caracterizamos.
4. **Ejemplos y regla general**: el qubit, el triángulo del capítulo 12, y cualquier
   hamiltoniano a través de sus frecuencias de Bohr.
5. **Un hamiltoniano genérico necesita todo.** Los ahorros del paso 3 son excepciones: para
   un $H$ genérico el futuro ve los estados condicionados completos.

## Herramientas que vamos a usar

Tres hechos estándar de la mecánica cuántica, que recordamos acá.

**Estados condicionados.** En el capítulo 7 la matriz densidad se armaba con la
representación de Born y una distribución inicial,
$\rho = \Theta\,\mathrm{diag}(p)\,\Theta^\dagger$. Si el sistema empezó *seguro* en la
configuración $j$, $p$ es el vector de la base $e_j$, y
$$\rho_j = \Theta\, e_j e_j^\dagger\, \Theta^\dagger = |\Theta e_j\rangle\langle\Theta e_j| .$$
Es el estado puro cuyo vector es la columna $j$ de $\Theta$. Su diagonal es la columna $j$
de $\Gamma$.

**Valores esperados.** Para un observable $X$ (una matriz hermítica) y un estado $\rho$, el
valor esperado es $\langle X\rangle_\rho = \mathrm{tr}(X\rho)$. Los proyectores de
configuración $P_i = e_i e_i^\dagger$ devuelven probabilidades:
$\mathrm{tr}(P_i\rho) = \rho_{ii}$.

**Imagen de Heisenberg.** Evolucionar el estado, $\rho \mapsto U\rho U^\dagger$, o
evolucionar el observable, $X \mapsto U^\dagger X U$, da los mismos valores esperados, por la
ciclicidad de la traza: $\mathrm{tr}(X\,U\rho U^\dagger) = \mathrm{tr}(U^\dagger X U\,\rho)$.

Para un qubit usamos también la **imagen de Bloch**: todo estado es
$\rho = \tfrac12(\mathbb 1 + x\sigma_x + y\sigma_y + z\sigma_z)$, y los tres números
$x = \langle\sigma_x\rangle$, $y = \langle\sigma_y\rangle$, $z = \langle\sigma_z\rangle$ lo
describen por completo. Con configuraciones los autoestados de $\sigma_z$, las
probabilidades de las configuraciones son $(1 \pm z)/2$.

## Hace falta memoria: no hay ley autónoma

El qubit da una versión más fuerte de la indivisibilidad. Corré dos veces el qubit del
capítulo 6. En la primera, el campo es $\sigma_x$ todo el tiempo, así que
$U(t) = e^{-it\sigma_x}$. En la segunda, el campo es $-\sigma_x$ hasta $\pi/4$ y $\sigma_x$
después:

$$
U'(t) = \begin{cases} e^{+it\sigma_x}, & t \le \pi/4,\\
e^{-i(t-\pi/4)\sigma_x}\, e^{+i\pi\sigma_x/4}, & t \ge \pi/4. \end{cases}
$$

- **Hasta $\pi/4$ las dos corridas se ven iguales.** $e^{+it\sigma_x} = \sigma_z\,
  e^{-it\sigma_x}\,\sigma_z$, y multiplicar por la diagonal $\sigma_z$ de cualquier lado solo
  cambia signos de entradas, así que $|U'(t)|^2 = |U(t)|^2$. En $\pi/4$ las dos son la
  matriz uniforme.
- **Después de $\pi/4$ evolucionan con la misma unitaria** $W(t) = e^{-i(t-\pi/4)\sigma_x}$:
  $U(t) = W(t)\,U(\pi/4)$ y $U'(t) = W(t)\,U'(\pi/4)$.
- **En $\pi/2$ no coinciden en nada.** $U(\pi/2) = -i\sigma_x$, así que la primera corrida
  intercambió las dos configuraciones con certeza; $U'(\pi/2) = \mathbb{1}$, así que la
  segunda volvió a su configuración inicial con certeza.

La conjetura markoviana $|W(\pi/2)|^2\,\Gamma(\pi/4)$ es la matriz uniforme, que no coincide
con ninguna de las dos. ¿Dónde está la diferencia? En $U'(\pi/4) = \sigma_z\,U(\pi/4)\,
\sigma_z$, la $\sigma_z$ de la derecha cambia la fase de las configuraciones iniciales, y
nada posterior la puede ver. La $\sigma_z$ de la izquierda es un signo relativo *entre las
configuraciones en* $\pi/4$, y $W$ lo convierte en interferencia (capítulo 6). O sea que a
$\Gamma(t_1)$ le faltan las fases relativas *dentro* de cada columna de $\Theta(t_1)$.

Dicho sin referirse a ningún proceso en particular: no hay ninguna función $F$ con
$|BA|^2 = F(B, |A|^2)$ para todas las unitarias $A$, $B$ de $2\times 2$. Acá $A$ hace de
evolución hasta $t_1$, $B$ de evolución después, y $|\cdot|^2$ se toma entrada por entrada.
Tomá $A = U(\pi/4)$, $A' = U(-\pi/4)$ y $B = U(\pi/4)$: entonces $|A|^2 = |A'|^2$, pero
$|BA|^2$ es el intercambio y $|BA'|^2$ es la identidad. Lo mismo vale en cualquier espacio
de configuraciones con al menos dos elementos. El ejemplo es elemental; hasta donde sabemos,
este enunciado y su uso como argumento de que hace falta memoria además de $\Gamma$ son
nuestros.

## Si el futuro puede ser cualquier cosa

¿Cuánta memoria alcanza, entonces? Si la dinámica posterior puede ser *cualquier* unitaria
$B$, la respuesta es exacta. Para unitarias $A$ y $A'$,

$$
|BA|^2 = |BA'|^2 \ \text{ para toda unitaria } B
\iff A' = A\,D \ \text{ con } D \text{ diagonal}, \ |D_{jj}| = 1.
$$

*Demostración.* "⇐": $|BAD|^2 = |BA|^2$, porque $D$ solo multiplica cada columna por una
fase. "⇒": alcanza con una sola prueba, $B = A^\dagger$. Entonces
$|A^\dagger A|^2 = |\mathbb{1}|^2$, así que $M = A^\dagger A'$ es una unitaria con
$|M|^2 = \mathbb{1}$ entrada por entrada. Una unitaria así es diagonal con entradas de
módulo uno (ejercicio 2), y $A' = AM$. $\blacksquare$

En términos de estados: multiplicar la columna $j$ de $\Theta(t_1)$ por una fase no cambia
el estado condicionado $\rho_j(t_1)$, y recíprocamente dos vectores con el mismo proyector
difieren solo en una fase. O sea que el teorema dice que **la memoria necesaria, y
suficiente, es exactamente la familia $\rho_1(t_1), \dots, \rho_n(t_1)$**.

¿Cuántas fases hacen falta? $\Gamma(t_1)$ fija los módulos. Si una columna
tiene $k$ entradas no nulas, elegí una como referencia. Las $k-1$ fases
relativas restantes bastan para reconstruir $\rho_j$. Con soporte completo
son $n-1$. Para un vector de la base alcanza con la diagonal.

La ortogonalidad relaciona las columnas. En una unitaria de dos dimensiones,
por ejemplo, $\rho_2=\mathbb 1-\rho_1$. Sumar los recuentos por columna
puede sobreestimar la memoria necesaria para el conjunto.

La matemática es estándar: un estado puro queda fijado, salvo una fase, por sus
probabilidades de Born en todas las bases, que es en lo que se apoya la tomografía de
estados cuánticos. Leerlo como la memoria mínima de un proceso indivisible es nuestro.
Responde la pregunta solo cuando el futuro es arbitrario. Para un hamiltoniano *fijo*
puede alcanzar con menos, como vemos ahora.

## Con un futuro fijo, hace falta menos

Fijemos en cambio el futuro: el campo $\sigma_x$, $U(t) = e^{-it\sigma_x}$. Escribí una
columna de $\Theta(t_1)$ como $(a_0, a_1)$. Desarrollando,

$$
|(U(t)a)_0|^2 = \cos^2 t\,|a_0|^2 + \sin^2 t\,|a_1|^2 + 2\cos t\sin t\,\mathrm{Im}(\bar a_0 a_1),
$$

y lo mismo con el signo opuesto en el último término para $|(U(t)a)_1|^2$. O sea que todo
el futuro depende de la columna solo a través de $|a_0|^2$, $|a_1|^2$ (que da
$\Gamma(t_1)$) y de $\mathrm{Im}(\bar a_0 a_1) = \tfrac12\langle\sigma_y\rangle_{\rho_j}$.

En la imagen de Bloch: $\Gamma$ ve $\langle\sigma_z\rangle$, el campo rota el vector de
Bloch alrededor del eje $x$ y convierte $\sigma_y$ en $\sigma_z$ y vuelta, y
$\langle\sigma_x\rangle$ conmuta con el campo, así que se conserva y no aparece nunca en
ningún $\Gamma(t)$. La memoria es $\langle\sigma_y\rangle$ de cada $\rho_j$; el signo de
$\langle\sigma_x\rangle$ no hace falta. Por ejemplo, la rotación real por $\pi/4$ y la misma
matriz con la segunda fila cambiada de signo dan el mismo $\Gamma(t)$ para todo $t$ bajo
$\sigma_x$, pero no están relacionadas por fases de columna, así que alguna otra evolución
las distingue. La cuenta es elemental; leerla como la memoria para una dinámica fija es
nuestro.

## La regla general: lo que el futuro puede ver

Lo mismo vale para cualquier futuro fijo. Sea $S$ el conjunto de evoluciones que pueden
actuar después de $t_1$ (para un hamiltoniano, $S = \{U(t)\}$). Cada probabilidad de
transición posterior es un valor esperado en el estado condicionado,

$$
|(U\Theta)_{ij}|^2 = \mathrm{tr}\big(U^\dagger P_i U\,\rho_j\big),
$$

o sea, el valor esperado del proyector de configuración $P_i$ evolucionado en la imagen de
Heisenberg. Llamemos $\mathcal O_S$ al span de todos los $U^\dagger P_i U$, para $U \in S$ y
todo $i$: los **observables que el futuro puede ver**. Por linealidad, dos representaciones
tienen el mismo futuro bajo $S$ si y solo si cada par $\rho_j$, $\rho'_j$ da el mismo valor
esperado a todo observable de $\mathcal O_S$. Esa es toda la memoria: la "sombra" de cada
$\rho_j$ sobre $\mathcal O_S$. Lo que queda afuera, el futuro no lo ve nunca.

Hay una fuente de direcciones invisibles fácil de reconocer: un observable $X$ que conmuta
con toda $U \in S$ y tiene diagonal nula. Entonces

$$
\mathrm{tr}\big(U^\dagger P_i U\,X\big) = \mathrm{tr}\big(P_i\,UXU^\dagger\big) =
\mathrm{tr}(P_i X) = X_{ii} = 0,
$$

así que $X$ es ortogonal a todo $\mathcal O_S$ con el producto interno de la traza
$\langle Y, X\rangle = \mathrm{tr}(Y^\dagger X)$. Sumarle $X$ a $\rho_j$ no cambia nada que
el futuro pueda medir. Para el qubit, $X = \sigma_x$: conmuta con el campo y tiene diagonal
nula, que es la razón general por la que $\langle\sigma_x\rangle$ no hacía falta. La
caracterización es la linealidad de la regla de Born en la imagen de Heisenberg; enunciarla
como la memoria mínima de un proceso indivisible, y el criterio de direcciones invisibles,
son nuestros.

## La memoria del triángulo

¿Qué tan grande es $\mathcal O_S$ para el triángulo del capítulo 12? Llamemos $E$ a la
matriz de unos de $3\times 3$, así que $H = E - \mathbb 1$. Como $E^2 = 3E$, toda potencia
de $H$ es combinación de $\mathbb 1$ y $E$, y también lo es la evolución:

$$
U(t) = e^{it}\,\mathbb 1 + \beta(t)\,E, \qquad \beta(t) = \tfrac13\big(e^{-2it} - e^{it}\big).
$$

Entonces $(U X U^\dagger)_{ii}$ depende solo de cuatro números armados con $X$: la entrada
diagonal $X_{ii}$, la suma de la fila $r_i = \sum_k X_{ik}$, la suma de la columna
$c_i = \sum_k X_{ki}$ y el total $s = \sum_{kl} X_{kl}$. Con $z = e^{3it}$,

$$
(U X U^\dagger)_{ii} = X_{ii} + \tfrac{z-1}{3}\,r_i + \tfrac{\bar z-1}{3}\,c_i
+ \tfrac{2-z-\bar z}{9}\,s .
$$

$X$ es invisible cuando esto se anula para todo $t$ e $i$. Los instantes $t = 0$, $\pi/3$ y
$\pi/6$ ($z = 1, -1, i$) dan $X_{ii} = 0$ y $r_i = c_i = s/3$: diagonal nula y todas las
sumas de filas y columnas iguales. En tres configuraciones eso son exactamente las
combinaciones $pC + qC^{\mathsf T}$ del **corrimiento cíclico** $C$ ($C_{ij} = 1$ cuando
$j = i + 1 \bmod 3$, y $0$ si no) y su inverso $C^{\mathsf T}$.

**Teorema (la memoria del triángulo).** Dos representaciones de Born tienen el mismo futuro
bajo la dinámica del triángulo si y solo si, para cada configuración inicial $j$, sus
estados condicionados difieren en $pC + qC^{\mathsf T}$ para ciertos $p$, $q$ complejos.

En términos hermíticos, el futuro no ve nunca dos observables: la energía
$H = C + C^{\mathsf T}$ y la **circulación** $i(C - C^{\mathsf T})$, que distingue los dos
sentidos de giro alrededor del triángulo. Los dos conmutan con $H$ y tienen diagonal nula,
como predice el criterio de arriba; la cuenta muestra que no hay nada más. Contando: cada
$\rho_j$ tiene $6$ números reales fuera de la diagonal (tres coherencias complejas); el
futuro necesita $4$ y nunca ve $2$. Para el qubit la cuenta era $1$ y $1$, y la dirección
invisible era otra vez la energía, $\sigma_x$. La cuenta es elemental; leerla como la memoria
mínima de un proceso indivisible es nuestro.

## Cualquier hamiltoniano: frecuencias de Bohr

¿"Conservado y con diagonal nula" es siempre toda la parte invisible? No, y la razón se ve
mejor en la base de energía. Escribamos $H = V\Lambda V^\dagger$ con autovalores $\lambda_a$
y autovectores las columnas de $V$. En la base de energía
$U(t) = V\,\mathrm{diag}(e^{-it\lambda_a})\,V^\dagger$, así que la entrada $(a,b)$ de un
observable gana la fase $e^{-it(\lambda_a - \lambda_b)}$ en la imagen de Heisenberg.
Agrupando los pares $(a, b)$ según la diferencia $\omega = \lambda_a - \lambda_b$,

$$
U(t)\,X\,U(t)^\dagger = \sum_\omega e^{-i\omega t}\,X_\omega .
$$

Las diferencias $\omega$ son las **frecuencias de Bohr** de $H$: las frecuencias de la luz
que emite o absorbe un átomo cuando salta entre niveles de energía. La **componente de
Bohr** $X_\omega$ se queda con los elementos de matriz de $X$ entre autovectores cuyas
energías difieren exactamente en $\omega$ (en la autobase,
$(V^\dagger X_\omega V)_{ab} = (V^\dagger X V)_{ab}$ si $\lambda_a - \lambda_b = \omega$, y
$0$ si no).

Las funciones $e^{-i\omega t}$ con $\omega$ distintos son linealmente independientes: una
combinación finita $\sum_\omega c_\omega e^{-i\omega t}$ que se anula para todo $t$ tiene
todos los $c_\omega = 0$ (es el lema de Dedekind sobre caracteres). Así que la diagonal de
$U(t) X U(t)^\dagger$ se anula para todo $t$ si y solo si cada $X_\omega$ tiene diagonal
nula:

**Teorema (lo que ve el futuro de $H$).** $X$ es invisible para todo el futuro de $H$ si y
solo si cada componente de Bohr $X_\omega$ tiene diagonal nula.

La componente $\omega = 0$ es la parte conservada de $X$, que devuelve el criterio de las
secciones anteriores. Pero las otras frecuencias también pueden aportar. Si $H$ es diagonal
en las configuraciones, $U(t)$ es diagonal, $\Gamma(t) = \mathbb 1$ para siempre y *toda*
coherencia es invisible, se conserve o no: para $H = \mathrm{diag}(0, 1)$, $\sigma_x$ es
invisible pero no conmuta con $H$. La descomposición es la forma de calcular la imagen de
Heisenberg en la base de energía; usarla para caracterizar la memoria de un proceso
indivisible es nuestro.
¿Cuándo coinciden las dos nociones? Es la sección siguiente.

## Un hamiltoniano genérico lo ve todo

Todos los ejemplos hasta acá esconden algo: $\sigma_x$ esconde $\langle\sigma_x\rangle$, el
triángulo esconde su energía y su circulación, un $H$ diagonal esconde todas las
coherencias. ¿Son típicos o accidentes? Para responder, escribamos $M = V^\dagger X V$ para
$X$ en la base de energía y leamos el teorema de Bohr frecuencia por frecuencia. Su entrada
diagonal $i$ es

$$
(X_\omega)_{ii} = \sum_{\lambda_a - \lambda_b = \omega} V_{ia}\, M_{ab}\, \overline{V_{ib}} .
$$

Supongamos tres cosas sobre $H$:

1. **Frecuencias de Bohr no degeneradas:** pares distintos $a \neq b$ dan diferencias
   distintas $\lambda_a - \lambda_b$. (En particular el espectro es no degenerado.)
2. **Autovectores que se superponen:** para todo $a \neq b$ hay una configuración $i$ en la
   que los dos autovectores son no nulos, $V_{ia} \neq 0 \neq V_{ib}$.
3. **$|V|^2$ invertible:** la matriz real $\big(|V_{ia}|^2\big)_{ia}$ (las probabilidades de
   encontrar la configuración $i$ en el autoestado de energía $a$) tiene determinante no
   nulo.

Tomemos $\omega = \lambda_a - \lambda_b$ con $a \neq b$. Por la condición 1 la suma tiene un
solo término, así que la invisibilidad da $V_{ia} M_{ab} \overline{V_{ib}} = 0$ para todo
$i$, y la condición 2 da $M_{ab} = 0$. Queda solo la diagonal de $M$, que vive entera en la
componente $\omega = 0$: la condición ahí dice $\sum_a |V_{ia}|^2 M_{aa} = 0$ para todo $i$,
es decir, $|V|^2$ aplicada al vector $(M_{aa})_a$ da cero. La condición 3 da $M_{aa} = 0$.
Así que $M = 0$ y $X = 0$:

**Teorema (un futuro genérico necesita toda la memoria).** Bajo las condiciones 1–3, nada es
invisible para el futuro de $H$. Dos representaciones de Born tienen el mismo futuro bajo
$H$ si y solo si tienen el mismo futuro bajo cualquier unitaria, es decir, si y solo si
difieren en fases de columna. La familia completa de proyectores $\rho_j$
determina la clase de equivalencia, igual que para un futuro arbitrario.

Con las condiciones 1 y 2 solas, el mismo argumento muestra que $M$ es diagonal: $X$
conmuta con $H$. Así que, para estos hamiltonianos, *invisible* quiere decir exactamente
*conservado y con diagonal nula*, y el criterio de las secciones anteriores es toda la
historia.

Los ejemplos fallan de maneras instructivas. Un $H$ diagonal falla la condición 2 (sus
autovectores son las configuraciones mismas, que nunca se superponen). El qubit con campo
$\sigma_x$ cumple 1 y 2, así que su parte invisible es exactamente el $\sigma_x$ conservado;
falla solo la condición 3, porque sus autovectores $(1, \pm 1)/\sqrt2$ hacen de $|V|^2$ la
matriz con todas las entradas iguales a $\tfrac12$. El triángulo tiene espectro degenerado
($2, -1, -1$) y falla la condición 1. Pero inclinemos el campo del qubit: para
$H = h_0\mathbb 1 + h_x \sigma_x + h_y\sigma_y + h_z\sigma_z$ con una parte transversal
($h_x - i h_y \neq 0$) y una longitudinal ($h_z \neq 0$), se cumplen las tres condiciones.
La ecuación de autovectores muestra que ninguna entrada de un autovector se anula (si no, la
parte transversal sería cero) y que las dos entradas nunca tienen el mismo módulo (si no,
$h_z$ sería cero). Así que un qubit en un campo inclinado necesita toda la memoria, y el
campo transversal de las secciones anteriores es la excepción.

Si la serie temporal de mediciones fijas bajo una dinámica fija determina el estado es la
vieja pregunta de la *observabilidad*, o *tomografía estroboscópica*, que se remonta a
Jamiołkowski (1983) (ver [Czerwiński, 2016](https://arxiv.org/abs/1506.03441) para un
resumen breve). [Rall y Wolf (2025)](https://arxiv.org/abs/2501.10118) muestran que una sola
medición binaria bajo evolución unitaria no alcanza más allá del qubit. No hay
contradicción: acá el futuro revela los $n$ proyectores de configuración, no uno. Las tres
condiciones, la prueba por componentes de Bohr y la lectura como memoria de un proceso
indivisible son, hasta donde sabemos, nuestras. Queda abierto mostrar que las condiciones 1–3
valen para todo $H$ fuera de un conjunto de medida nula.

## En Lean

Las dos corridas del qubit, y el enunciado de que no existe una ley $F$, primero para
matrices de $2\times 2$ y después en cualquier espacio de configuraciones con al menos dos
elementos (`Nontrivial n`):

```lean
theorem Qubit.reversedProcess_spec :
    (∀ t ≤ Real.pi / 4, reversedProcess.Γ t = process.Γ t) ∧
    (∀ t ≥ Real.pi / 4, U t = U (t - Real.pi / 4) * U (Real.pi / 4) ∧
      reversedU t = U (t - Real.pi / 4) * reversedU (Real.pi / 4)) ∧
    reversedProcess.Γ (Real.pi / 2) ≠ process.Γ (Real.pi / 2)

theorem not_exists_law [Nontrivial n] :
    ¬ ∃ F : Matrix n n ℂ → Matrix n n ℝ → Matrix n n ℝ,
      ∀ A ∈ unitaryGroup n ℂ, ∀ B ∈ unitaryGroup n ℂ,
        (of fun i j => ‖(B * A) i j‖ ^ 2) = F B (of fun i j => ‖A i j‖ ^ 2)
```

La memoria para un futuro arbitrario, primero como fases de columna y después como estados
condicionados. `bornDensity A (Pi.single j 1)` es la $\rho_j$ del capítulo 7, con $p = e_j$:

```lean
theorem forall_normSq_mul_eq_iff (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∃ d : n → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d

theorem forall_normSq_mul_eq_iff_bornDensity (hA : A ∈ unitaryGroup n ℂ) :
    (∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2) ↔
      ∀ j, bornDensity A (Pi.single j 1) = bornDensity A' (Pi.single j 1)
```

El qubit con un campo fijo: la misma $\Gamma$ ahora, y la misma parte imaginaria de
$\bar a_0 a_1$ en cada columna.

```lean
theorem Qubit.forall_normSq_U_mul_eq_iff (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ t i j, ‖(U t * A) i j‖ ^ 2 = ‖(U t * A') i j‖ ^ 2) ↔
      (∀ i j, ‖A i j‖ ^ 2 = ‖A' i j‖ ^ 2) ∧
        ∀ j, (star (A 0 j) * A 1 j).im = (star (A' 0 j) * A' 1 j).im
```

La regla general: `futureObservables S` es $\mathcal O_S$, y el apareamiento de la traza es
el valor esperado. Después, el criterio de invisibilidad:

```lean
theorem forall_normSq_mul_eq_iff_futureObservables (S : Set (Matrix n n ℂ))
    (A A' : Matrix n n ℂ) :
    (∀ U ∈ S, ∀ i j, ‖(U * A) i j‖ ^ 2 = ‖(U * A') i j‖ ^ 2) ↔
      ∀ j, ∀ X ∈ futureObservables S,
        (X * bornDensity A (Pi.single j 1)).trace =
          (X * bornDensity A' (Pi.single j 1)).trace

theorem trace_mul_eq_zero_of_commute (hS : S ⊆ unitaryGroup n ℂ)
    (hX : ∀ U ∈ S, Commute U X) (hd : ∀ i, X i i = 0) :
    ∀ Y ∈ futureObservables S, (Y * X).trace = 0
```

El triángulo (`shift` es $C$) y el criterio de Bohr para cualquier $H$ hermítico:

```lean
theorem Triangle.forall_normSq_mul_eq_iff (A A' : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ j, ∃ p q : ℂ, bornDensity A' (Pi.single j 1) - bornDensity A (Pi.single j 1) =
        p • shift + q • shiftᵀ

theorem forall_trace_mul_eq_zero_iff_bohrComponent (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    (∀ Y ∈ futureObservables (Set.range (hamiltonianEvolution H)), (Y * X).trace = 0) ↔
      ∀ ω i, bohrComponent hH ω X i i = 0
```

Un hamiltoniano genérico (condiciones 1–3, enunciadas sobre la matriz de autovectores de
Mathlib, `hH.eigenvectorUnitary`) necesita toda la memoria, y el qubit inclinado es genérico:

```lean
theorem forall_normSq_hamiltonianEvolution_mul_eq_iff_of_generic (hH : H.IsHermitian)
    (hgap : ∀ a b c d, a ≠ b →
      hH.eigenvalues a - hH.eigenvalues b = hH.eigenvalues c - hH.eigenvalues d →
        a = c ∧ b = d)
    (hover : ∀ a b, a ≠ b → ∃ i, (hH.eigenvectorUnitary : Matrix n n ℂ) i a ≠ 0 ∧
      (hH.eigenvectorUnitary : Matrix n n ℂ) i b ≠ 0)
    (hdet : (Matrix.of fun i a => ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i a‖ ^ 2 :
      Matrix n n ℝ).det ≠ 0)
    (hA : A ∈ unitaryGroup n ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∀ B ∈ unitaryGroup n ℂ, ∀ i j, ‖(B * A) i j‖ ^ 2 = ‖(B * A') i j‖ ^ 2

theorem TiltedQubit.forall_normSq_hamiltonianEvolution_mul_eq_iff (hH : H.IsHermitian)
    (h01 : H 0 1 ≠ 0) (hd : H 0 0 ≠ H 1 1) (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    (∀ t i j, ‖(hamiltonianEvolution H t * A) i j‖ ^ 2 =
        ‖(hamiltonianEvolution H t * A') i j‖ ^ 2) ↔
      ∃ d : Fin 2 → ℂ, (∀ j, ‖d j‖ = 1) ∧ A' = A * diagonal d
```

Con solo las condiciones 1 y 2, `forall_trace_mul_eq_zero_iff_commute_of_generic` dice que
`X` es invisible si y solo si `Commute H X ∧ ∀ i, X i i = 0`.

## ¿Alcanza con dos probabilidades?

Prepará el qubit en cero. En una serie de ensayos dale un cuarto de vuelta
alrededor de $x$. En otra, dale el mismo giro en sentido contrario. Si leés
el bit ahora, en las dos series obtenés cero la mitad de las veces. ¿Cómo
averiguás qué giro se hizo? Aplicá un cuarto de vuelta positivo antes de
leer. En una serie completás media vuelta. En la otra volvés al origen.

| Primer giro | Probabilidad de cero ahora | Después del giro de referencia |
|---|---:|---:|
| Positivo | $1/2$ | $0$ |
| Negativo | $1/2$ | $1$ |
| Cualquiera, si medís y olvidás antes del giro de referencia | $1/2$ | $1/2$ |

Las columnas corresponden a **ensayos separados** con la misma preparación.
Si primero medís qué pasa ahora, alterás lo que podés averiguar después.

### Qué información hay que guardar

Siguiendo la idea de [Littman, Sutton y Singh](https://papers.neurips.cc/paper/1983-predictive-representations-of-state.pdf),
describimos la preparación por las predicciones de pruebas futuras.
Cada prueba consiste en una secuencia finita de controles y una lectura
final. La secuencia vacía significa leer ahora.

Dos preparaciones son equivalentes cuando dan la misma distribución en
todas las pruebas. Si aplicás un control común y después una prueba, la
secuencia completa ya era una de las pruebas originales. Por eso el
control conserva la equivalencia (`Experiment.same_run`). Podemos
actualizar directamente la clase de preparaciones equivalentes
(`reduced_run`). Cualquier predictor exacto tiene que distinguir clases
distintas (`necessary`). Falta encontrar una forma concreta de representarlas.

### Una regla que podés calcular a mano

Llamá $p$ y $q$ a las probabilidades de las dos columnas. Guardá
$z=2p-1$ e $y=2q-1$. Adoptamos el disco $z^2+y^2\leq1$ y, para cada
giro con $c^2+s^2=1$, la regla

$$z'=cz+sy,\qquad y'=-sz+cy.$$

El disco se conserva porque $z'^2+y'^2=(c^2+s^2)(z^2+y^2)$.
Leé cero con probabilidad $(1+z')/2$. El cuarto de vuelta de referencia
tiene $c=0$, $s=1$ y lleva $y$ a la primera coordenada.

Por ejemplo, desde $(z,y)=(1,0)$ aplicá $(c,s)=(3/5,4/5)$. Obtenés
$(3/5,-4/5)$ y por lo tanto $p=4/5$, $q=1/10$. El giro inverso
recupera la preparación inicial (`rational_turn`).

¿Qué pasa si intercalás una medición?

- **Medir y olvidar** deja $(z,0)$. Para cualquier secuencia posterior,
  el resultado es la mezcla de las dos ramas con pesos $p$ y $1-p$
  (`forget_law`).
- **Seleccionar** el resultado cero deja $(1,0)$ si $p>0$. El resultado
  uno deja $(-1,0)$ si $1-p>0$. Un resultado imposible no define una
  preparación condicionada (`select_eq`, `conditional`).
- **Reiniciar** en cero prepara $(1,0)$ incluso si $p=0$.

### Por qué dos pruebas alcanzan y una falla

Las dos probabilidades reconstruyen el punto del disco. Desde ahí, las
reglas anteriores predicen la lectura de cualquier secuencia permitida
(`Predictive.same_iff`).

Elegí ahora **una sola** secuencia fija. Si empieza con una medición
descartada o un reinicio, las dos preparaciones de la tabla se vuelven
iguales. Si empieza con un giro, tomá dos preparaciones que la secuencia
restante no distingue y aplicales el giro inverso. Para la secuencia
vacía basta la primera columna de la tabla. Así se demuestra por inducción
que toda prueba individual confunde algún par (`one_test`). Contamos
ajustes experimentales con lectura binaria. Para estimar cada probabilidad
pueden hacer falta muchas repeticiones.

### Dónde vuelve a aparecer la teoría cuántica

El predictor usa solo aritmética real. En un archivo separado lo comparamos
con las [coordenadas de Bloch](https://doi.org/10.1017/CBO9780511976667).
Con $r$ como componente sobre $x$, la matriz de referencia es

$$\rho=\frac12\begin{pmatrix}1+z&r-iy\\r+iy&1-z\end{pmatrix}.$$

El campo del capítulo 6 da $c=\cos(2t)$ y $s=\sin(2t)$. La componente
$r$ nunca entra en la lectura para estos controles. `column_run` verifica
el acuerdo para cualquier columna unitaria inicial y cualquier secuencia
permitida. `same_field_iff` demuestra que sumar reinicios y mediciones
descartadas no permite distinguir preparaciones que el campo fijo ya
confundía. Con controles unitarios arbitrarios, un par antes indistinguible
se vuelve distinguible (`enlarged`).

La elección de las dos pruebas, la demostración de suficiencia y su límite
para este modelo forman parte de nuestra formalización. El disco y la regla
de giro son hipótesis del modelo. Sigue abierta la pregunta de cómo
derivarlos de principios estocásticos.

## ¿Cuántos estados de Markov hacen falta?

Prepará el bit en cero y repetí el giro $(c,s)=(3/5,4/5)$. En cada ensayo
elegí de antemano cuántos giros hacer y leé una sola vez al final. Llamá
$p_k$ a la probabilidad de cero tras $k$ giros. La regla anterior da

| Giros $k$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $p_k$ | $1$ | $4/5$ | $9/25$ | $4/125$ | $49/625$ |

¿Podría un mecanismo de pocos estados ocultos producir exactamente la misma
curva? Probá con una distribución inicial $a$, una matriz estocástica por
columnas $M$ y una probabilidad de leer cero $b_i$ en cada estado oculto
$i$. Los tres son fijos. La predicción tras $k$ pasos es $b^\top M^k a$.

**Teorema.** Para reproducir las primeras $K$ probabilidades exactas,
desde $k=0$ hasta $K-1$, el número mínimo de estados para $K\ge1$ satisface

$$K-1\le m_{\min}(K)\le K.$$

Para la tabla de arriba hacen falta al menos cuatro estados. Cinco bastan.
Para cien probabilidades hacen falta al menos 99. Una misma cadena finita
no puede reproducir toda la curva. Contamos valores exactos de probabilidad.
Cien resultados individuales de un detector no dan cien probabilidades exactas.

### Por qué alcanzan tan pocos datos para descartar una cadena

Seguimos el método espectral de [Wolf y Pérez-García](https://arxiv.org/abs/0901.2542).
La demostración para este giro y este horizonte finito se desarrolla en
`Stochastic/Peripheral` y `Examples/MarkovMemory`.

1. **Reconstruí el giro.** Centrá la señal con $z_k=2p_k-1$. La rotación
   da $z_{k+2}=(6/5)z_{k+1}-z_k$. Para la prueba usá $\lambda=(3+4i)/5$.
   Con nuestra convención $\lambda^k=z_k-i y_k$, y por lo tanto
   $$\lambda^k=(1+3i/4)z_k-(5i/4)z_{k+1}.$$
   El predictor puede seguir usando solo aritmética real.
2. **Usá la dimensión.** En la cadena, centrar equivale a cambiar $b_i$
   por $2b_i-1$. Si conocemos $m+2$ valores consecutivos desde cero,
   recuperamos las potencias de $\lambda$ hasta el grado $m$. Sea
   $\chi(X)=\sum_{j=0}^m d_j X^j$ el polinomio característico de $M$.
   Por Cayley–Hamilton, $\chi(M)=0$. Aplicándolo a $a$ y a $Ma$,
   ambas sumas $\sum_j d_j z_j$ y $\sum_j d_j z_{j+1}$ se anulan.
   La fórmula anterior da $\chi(\lambda)=0$ (`root_of_samples`).
3. **Usá la positividad.** Tomá un autovector izquierdo $v$ para esa raíz
   y una componente $v_j$ de módulo máximo. Cada $\lambda^k v_j$ es un
   promedio de las componentes de $v$ con pesos de la columna $j$ de $M^k$.
   Como $|\lambda|=1$, el promedio sigue en el borde del disco. Alguna
   componente tiene que coincidir con él. Hay a lo sumo $m$ componentes,
   así que dos de los primeros $m+1$ valores se repiten. Como $v_j\ne0$,
   $\lambda$ es una raíz de la unidad (`stochastic_period`).
4. **Llegá a una contradicción.** Si $\lambda$ fuera una raíz de la unidad,
   ella y su conjugada serían enteros algebraicos. Su suma $6/5$ sería un
   entero algebraico racional y tendría que ser entera (`aperiodic`).
   Por eso $m+2$ valores son imposibles para $m$ estados (`markov_bound`).

Para la cota superior usá un reloj cíclico con $K$ posiciones. Empezá en
cero, avanzá una posición por paso y asigná a cada posición $j$ la probabilidad
$p_j$ (`clock`). Hay que cargar la tabla entera y después del primer ciclo
la garantía termina.

### Estados, bits y errores

Para el giro y la preparación conocidos no hace falta calibrar parámetros.
Empezá con $(A_0,B_0)=(1,0)$ y actualizá dos enteros

$$(A_{k+1},B_{k+1})=(3A_k+4B_k,-4A_k+3B_k).$$

Entonces $(z_k,y_k)=(A_k,B_k)/5^k$. Cada magnitud y el denominador
caben en $3k+1$ bits, más los signos. La fracción reducida de $p_k$ tiene
denominador exactamente $5^k$, que necesita al menos $2k+1$ bits
(`storage`, `denominator`, `fraction`). Esta cuenta corresponde a escribir
la fracción explícita. Se puede guardar la regla y el tiempo y volver a
calcularla. La cota sobre estados ocultos tampoco implica una cota lineal
en bits para guardar el índice del estado.

Si calibrás las dos probabilidades iniciales con error absoluto a lo sumo
$\eta$ en cada una y cada actualización de cada coordenada centrada introduce
error a lo sumo $u$, hasta el paso $K$ el error de lectura es a lo sumo
$2\eta+Ku$ (`precision_budget`). Esto permite elegir una precisión aritmética
dada la tolerancia. Cuántos ensayos se necesitan para estimar las probabilidades
con una confianza dada es otra pregunta.

Para cada $m$ fijo, incluso admitiendo aproximaciones, hay un $\varepsilon_m>0$
tal que toda cadena de $m$ estados con $0\le b_i\le1$ falla por al menos
$\varepsilon_m$ en alguna de las primeras $m+2$ probabilidades. Las curvas
alcanzables forman un conjunto compacto y el objetivo está afuera
(`positive_gap`). La prueba no calcula $\varepsilon_m$ ni garantiza que sea
el mismo para todos los tamaños. Para un problema relacionado de registros
secuenciales con ruido, véase [Fanizza, Lumbreras y Winter](https://arxiv.org/abs/2209.11225).

## Un bit antes de Fourier

Te dan la distribución conjunta de todos los registros justo antes de la
última transformada de Fourier. Conocés las compuertas que faltan. ¿Podés
predecir si el resultado será par?

Tomemos el circuito de [Shor](https://arxiv.org/abs/quant-ph/9508027)
del [capítulo 18](18-quantum-computing.md). El algoritmo empieza en cero.
Para probar qué recuerda el circuito, en este proyecto variamos un solo bit
**antes** de la capa de Hadamard. Con $N=256$ exponentes, módulo 15 y base 2,
las dos entradas son 0 y 128. Los registros auxiliares empiezan en cero.

| Entrada | Configuración antes de Fourier | Resultados con probabilidad positiva |
|---|---|---|
| 0 | $(j,2^j\bmod 15,0)$ con $j$ uniforme | 0, 64, 128, 192 |
| 128 | $(j,2^j\bmod 15,0)$ con $j$ uniforme | Todos los impares del 1 al 255 |

Para conocer la columna central usarías otras copias de la preparación.
Medir esos registros en el mismo ensayo y descartar el resultado destruye
la interferencia (`Shor.recorded`). Aquí dejamos que el circuito continúe.

### La cuenta para cualquier registro compatible

Sea $N=2^{n+1}$ y sea $r$ el orden de la base $a$ módulo $D$, con
$r\mid N/2$. La preparación $b\in\{0,1\}$ entra como $bN/2$.
La capa de Hadamard da amplitudes de módulo $1/\sqrt N$ y multiplica la
mitad superior por $(-1)^b$. La aritmética modular permuta configuraciones.
Por eso coinciden las leyes completas en ese punto (`cut_column`, `same_cut`).

Los exponentes $j$ y $j+N/2$ dan el mismo residuo. Para un resultado $k$,
la transformada agrega entre ellos la fase $e^{2\pi i k/2}=(-1)^k$.
Al sumar el par aparece $1+(-1)^{b+k}$. **La paridad de una sola lectura
final identifica la preparación.**

Para saber si quedan otros ceros, elegí un residuo con primer exponente
$h<r$. Con $m=N/(2r)$ y $z=e^{2\pi i k/N}$ su amplitud es

$$
\frac{z^h}{N}\left(1+(-1)^{b+k}\right)\sum_{i=0}^{m-1}(z^r)^i.
$$

Si $k$ es impar, $(z^r)^m=-1$ y la suma geométrica no se anula.
Si es par, la suma vale cero salvo cuando $z^r=1$, o sea $N\mid rk$.
En el ejemplo $r=4$. Lean verifica los dos soportes completos
(`paired`, `support_zero`, `support_high`, `fifteen`).

### El mejor pronóstico sin el bit

Sean $P_0,P_1$ las leyes finales. Sus soportes disjuntos dan distancia
de variación total $d(P_0,P_1)=1$, donde $d(P,Q)=\tfrac12\sum_k|P(k)-Q(k)|$.
Cualquier regla común que reciba solo la distribución intermedia devuelve
la misma predicción $Q$ en ambos casos. Por la desigualdad triangular,

$$
1\le d(P_0,Q)+d(P_1,Q)\le 2\max_b d(P_b,Q).
$$

El mejor error en el peor caso es exactamente $1/2$. Basta ignorar la
configuración y devolver $(P_0+P_1)/2$ (`half_error`, `attain_half`).
Es un caso de la comparación de experimentos de
[Le Cam](https://doi.org/10.1214/aoms/1177700372). Con una sola entrada
siempre podríamos devolver su respuesta de memoria.

Para estas dos entradas y esta continuación, una etiqueta determinista
sirve si y solo si toma valores distintos en ambas (`bit_iff`). Un bit
alcanza para elegir entre las dos leyes conocidas (`one_bit`). Falta pagar
el costo de calcularlas o almacenarlas. ¿Podemos construir una regla que
actualice la información relevante paso a paso? En el
[capítulo 19](19-integer-walk.md) ensayamos una para un sistema más simple.

## Cuatro controles

Tomá las [dos historias del capítulo 17](17-gravity.md) y permití que el
signo persista con cualquier probabilidad $q$. ¿Una sola calibración
predice [toda la tabla](roadmap.md#un-experimento-cuatro-controles)?
Esta prueba del proyecto combina el [eco de Hahn](https://doi.org/10.1103/PhysRev.80.580)
con la comparación de intervenciones de [Pollock y colaboradores](https://arxiv.org/abs/1801.09811).
Suponemos una fuente clásica que la sonda deja intacta.

Acá preparamos $+X$, giramos alrededor de $Z$ y leemos $X$. Extendemos
el modelo anterior de eje fijo al condicionar por la fuente. Dado el primer
signo $i=\pm1$, las medias de $X,Y$ son $(c,i s)$ con $c=\cos\alpha$,
$s=\sin\alpha$. La evolución libre las conserva. Intercambiar los niveles
invierte $Y$. Descartar la medición de $Z$ da $(0,0)$ y volver a preparar
$+X$ da $(1,0)$. Llamemos $(x_i,y_i)$ al par resultante.

Para cada segundo signo $j$, sumá los dos aportes $P(i,j)(1,x_i,y_i)$
para obtener $(w_j,X_j,Y_j)$. Cada historia de signos iguales pesa $q/2$
y cada una de signos opuestos pesa $(1-q)/2$. No hace falta dividir.
El segundo giro da $c X_j-j s Y_j$ en el eje $X$. Con masa total uno,
solo dos momentos intervienen en el último paso.

$$
A=X_++X_-,\quad B=Y_+-Y_-,\qquad P(+X)=\frac{1+cA-sB}{2}.
$$

En evolución libre $A=c$ y $B=(2q-1)s$. El eco invierte $B$.
Con $q=0$ y $q=1$ el segundo signo es equiprobable y la sonda sola tiene
medias $(c,0)$ en ambos casos. Sin embargo, para $\alpha=\pi/4$ los
retornos libres son $1$ y $1/2$. Si guardás solo esas marginales,
vas a fallar en al menos una de las dos leyes. Si conocés $q$ podés
recalcular $B$. El ejemplo deja abierto el mínimo de coordenadas a guardar.

**Calibración y costo.** Estimá $q$ por la fracción de pares de signos
iguales y $p$ por los retornos tras un solo giro en sondas nuevas.
Usá $c=2p-1$ y elegí $\alpha=\arccos c$ porque las cuatro leyes dependen
solo de $c$ y $1-c^2$. Las cuatro historias requieren trabajo constante
por acción. En `ISM.FourControls`, `laws` y `distinguish` dan la tabla
y la pérdida de identificabilidad cuando $s=0$. El teorema `stability`
acota el error absoluto por $|\Delta q|+|\Delta\alpha|$ en radianes.

Para el muestreo conviene evitar invertir el coseno cerca de los extremos.
Como $|\Delta(c^2)|\le 4|\Delta p|$, el error de cada predicción es a lo
sumo $|\Delta q|+4|\Delta p|$. Con $n$ corridas independientes por
frecuencia, cada frecuencia tiene varianza a lo sumo $1/(4n)$.
Por la desigualdad de Chebyshev y la cota de la unión, las dos calibraciones
y los cuatro retornos medidos se apartan de sus medias a lo sumo $t>0$
simultáneamente, salvo con probabilidad a lo sumo $6/(4nt^2)$.
Cuando se cumple esa condición, cada predicción y su frecuencia observada
difieren a lo sumo en $6t$.

Ejecutá [`python3 scripts/four_controls.py`](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/four_controls.py) desde la raíz del repositorio.
Usa calibraciones ideales simuladas y compara 144 casos con amplitudes
complejas, sumando las probabilidades de los dos resultados descartados.
El argumento de muestreo y la comparación numérica quedan fuera de Lean.

## El eco entre dos marcas

¿Por qué falla el eco si el campo nunca cambia? Con signo constante, el
pulso $X$ deja una fase relativa de $\pm(N_2-N_1)\theta$. Dos esperas
con la misma media pueden diferir en cada ensayo.

En esta sección $p$ denota la probabilidad de registrar una marca por bloque.
Prepará $+X$. En el [reloj de cuatro sitios](20-pulse-geometry.md#un-reloj-de-cuatro-sitios)
inspeccioná en cada paso. Un bloque de dos pasos aporta fase $\pm\theta$
a la sonda. La primera marca registrada dispara el control y la segunda,
la lectura de $X$. Con eficiencia $\eta$ de registro tras la proyección,
cada bloque marca independientemente con $p=\eta/2$. Sin registro nunca
se dispara el control. Para $p>0$, la espera incluye el bloque exitoso.

$$
\Pr(N=n)=p(1-p)^{n-1},\quad n\ge1,\qquad \mathbb E N=1/p.
$$

El primer signo es equiprobable. Solo puede cambiar al aplicar el control,
con probabilidad $1-q$, independientemente de las esperas y la acción.
El reloj es otro dispositivo. Para probar una perturbación directa suponemos
además que justo antes de actuar se mide $Z$ en la sonda y se descarta el
resultado con probabilidad independiente $1-d$. El monitoreo del reloj
por sí solo corresponde a $d=1$.

**Tres calendarios.** Compará dos esperas independientes con dos duraciones
fijas de $1/p$ bloques cuando sea entero. Después guardá la primera espera
y repetila contando pasos externos. Así cada intervalo conserva su ley
geométrica, pero ahora $N_2=N_1$. La segunda lectura se programa desde
afuera en esta variante.

Con $p=1/4$, $\theta=\pi/2$ y $q=d=1$, cada intervalo dura ocho pasos en
promedio. La tabla da la probabilidad de volver a $+X$.

| Calendario | Libre | Eco | Descarte | Reinicio |
|---|---:|---:|---:|---:|
| Fijo | 100 % | 100 % | 50 % | 100 % |
| Dos esperas | 49,44 % | 52 % | 50 % | 44 % |
| Repetición | 42,86 % | 100 % | 50 % | 44 % |

{{#include ../timed-probe-lab.html}}

Subí la lectura adicional al 20 %. El eco pasa al 51,6 % con dos esperas
y al 90 % con repetición. Con signo fijo, la repetición permite calibrar
$d=2P_{\rm eco}-1$. Estimá $p$ contando marcas por bloque, $\theta$ con
pulsos de duración conocida y $q$ con pares de signos.

**Cálculo.** Para signo positivo sumamos la serie geométrica con $u=e^{i\theta}$.

$$
Z(u)=C+iS=\mathbb E[u^N]=\frac{pu}{1-(1-p)u},\qquad
|Z|^2=\frac{p^2}{p^2+2(1-p)(1-\cos\theta)}.
$$

La ley anterior para ángulos distintos es afín en cada par de coseno y
seno por separado. Por independencia podemos reemplazar cada par por
$(C,S)$. En el orden de las cuatro columnas, los contrastes $2P-1$ son

$$
d[C^2-(2q-1)S^2],\quad d[C^2+(2q-1)S^2],\quad 0,\quad C.
$$

Con duración fija $n$ usá $u^n$ en lugar de $Z$. En la repetición, los
cosenos medios de la suma y la diferencia pasan de $C^2-S^2,C^2+S^2$
a $\Re Z(u^2),1$. Para el control libre ponderalos con $q,1-q$ y para
el eco invertí los pesos. Multiplicá por $d$ en ambos casos.

Con esperas independientes, $P_{\rm eco}-P_{\rm libre}=d(2q-1)S^2$.
El contraste entre controles identifica $q$ con calibración conocida
si y solo si $dS\ne0$. Para $q=1$ separamos las dos pérdidas.

$$
1-P_{\rm eco}=\frac{1-|Z|^2}{2}+\frac{(1-d)|Z|^2}{2}.
$$

El primer término es positivo para $p<1$ y $\cos\theta<1$. En el ejemplo,
$Z=(-3+4i)/25$ da apenas 4 % de contraste de eco para $d=1$. Repetir la
duración cancela la fase en cada ensayo. Esta caída del promedio no
demuestra decoherencia irreversible. La grilla externa y el cambio de
signo sincronizado con la marca siguen siendo supuestos.

[Lean](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/IndivisibleStochasticMechanics/Examples/TimedProbe.lean) vincula la espera con el contador, suma las dos esperas
independientes y prueba la separación, la identificación y el eco con
repetición para signo persistente. La mezcla general con repetición se
dedujo arriba. El [programa](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/timed_probe.py) contrasta 2160 predicciones con
amplitudes complejas agrupando esperas por su fase, sin truncar la cola.

## Ejercicios

1. (Papel) Verificá que $e^{+it\sigma_x} = \sigma_z\, e^{-it\sigma_x}\,\sigma_z$, y que
   $|DMD'|^2 = |M|^2$ entrada por entrada para cualesquiera unitarias diagonales $D$, $D'$.
   Después verificá que $|W D M|^2$ y $|W M|^2$ pueden diferir, pero
   $|W M D'|^2 = |W M|^2$ siempre.
2. (Papel) Mostrá que una unitaria $M$ con $|M_{ij}|^2 = \delta_{ij}$ es diagonal. Después
   contá: ¿cuántos números reales deja sin determinar $\Gamma(t_1)$ para $n = 3$?
3. (Papel) Deducí el desarrollo de $|(U(t)a)_0|^2$ para el qubit, y escribí
   $\mathrm{Im}(\bar a_0 a_1)$ en términos de $\langle\sigma_y\rangle$.
4. (Papel) Para el qubit bajo $\sigma_x$, calculá $U(t)^\dagger \sigma_z U(t)$ y verificá que
   $\mathcal O_S$ está generado por $\mathbb 1$, $\sigma_z$ y $\sigma_y$. ¿Qué observable
   falta?
5. (Papel) Verificá que $C$ conmuta con $E$, que $C^2 = C^{\mathsf T}$ y que
   $i(C - C^{\mathsf T})$ es hermítica. En el estado $\psi = (1, \zeta, \zeta^2)/\sqrt3$ con
   $\zeta = e^{2\pi i/3}$, calculá $\Gamma$ en todo instante y la circulación: ¿qué tienen
   en común el futuro de $\psi$ y el de $\bar\psi$?
6. (Papel) Encontrá las frecuencias y componentes de Bohr de $\sigma_x$ para
   $H = \mathrm{diag}(0,1)$, y verificá el teorema: las dos componentes tienen diagonal
   nula.
7. (Papel) Para $H = \sigma_z + \sigma_x$, encontrá autovalores y autovectores, y verificá
   las condiciones 1–3: calculá $|V|^2$ y su determinante. Después hacé lo mismo para
   $H = \sigma_x$ y fijate qué condición falla.
8. (Papel) En la prueba del teorema genérico, ¿por qué la componente $\omega = 0$ es la
   única que ve la diagonal de $M$? Mostrá que para $n = 2$ la condición 1 es lo mismo que
   un espectro no degenerado, pero no para $n = 3$: encontrá autovalores $\lambda_1,
   \lambda_2, \lambda_3$ distintos cuyas frecuencias de Bohr sean degeneradas.
9. Desde $(1,0)$ aplicá el giro $(3/5,4/5)$ y su inverso. Repetí la cuenta
   con una medición descartada entre ambos. ¿Qué probabilidad de cero obtenés?
10. Para dos preparaciones con $z=y=0$ y $r=1$ o $r=-1$, buscá una compuerta
    que las distinga. ¿Por qué no pertenece a los controles del predictor?
11. Calculá $p_4$ con la regla entera. Si usás el reloj de cinco estados,
    ¿en qué instante deja de acertar? ¿Qué cambiaría si la lectura dependiera del tiempo?
12. Con $K=100$ y $\eta=10^{-4}$, ¿qué error máximo por coordenada y por
    giro permite asegurar un error de lectura de a lo sumo $10^{-3}$?
13. Repetí la cuenta de Fourier para $N=8$, base 2 y módulo 7. ¿Por qué
    la salida cero tiene probabilidad positiva en ambos casos?
