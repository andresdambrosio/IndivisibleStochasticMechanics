# 13. Memoria y predicción en un proceso indivisible

> Código: `IndivisibleStochasticMechanics/Examples/FieldReversal.lean`,
> `IndivisibleStochasticMechanics/Quantum/Memory.lean`,
> `IndivisibleStochasticMechanics/Examples/QubitMemory.lean`,
> `IndivisibleStochasticMechanics/Examples/TriangleMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/BohrMemory.lean`,
> `IndivisibleStochasticMechanics/Quantum/GenericMemory.lean` y
> `IndivisibleStochasticMechanics/Examples/TiltedQubitMemory.lean`

## La idea física

Una cadena de Markov no necesita memoria: la configuración de ahora, junto con la ley de
ahora en adelante, fija la estadística del futuro. El capítulo 4 dijo que un proceso
indivisible no funciona así. La indivisibilidad de Barandes dice que $\Gamma(t_1)$ no sirve
para reiniciar el proceso en $t_1$ ([Barandes, 2023a](https://arxiv.org/abs/2302.10778)).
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

Contando números reales: cada $\rho_j$ es un estado puro, que lleva $2(n-1)$ números reales
($n$ amplitudes complejas, menos la normalización, menos la fase global), y $\Gamma(t_1)$ ya
da su diagonal ($n-1$ números). O sea que la memoria además de $\Gamma$ son exactamente
**$n-1$ fases relativas por configuración inicial**: una fase por entrada de $\Theta$, menos
una por columna, que nunca se ve.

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
difieren en fases de columna: el proceso tiene que recordar el $\rho_j$ completo, $n - 1$
fases relativas por configuración inicial, igual que para un futuro arbitrario.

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

En dos ensayos con la misma preparación, medí la probabilidad $p$ de leer
cero ahora y la probabilidad $q$ de leer cero después de un cuarto de vuelta
de referencia. Si partís de cero, dos giros opuestos de un cuarto de vuelta
dan el mismo $p=1/2$. El giro de referencia distingue las preparaciones.
En una rama obtenés $q=0$ y en la otra $q=1$.

La [propuesta de investigación](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/PROPUESTA.md)
pregunta para qué controles podemos actualizar esas dos probabilidades
sin reconstruir amplitudes. Seguimos la idea de [Littman, Sutton y Singh](https://papers.neurips.cc/paper/1983-predictive-representations-of-state.pdf)
de describir un estado mediante predicciones de experimentos. Para estos
giros recuperamos dos coordenadas de Bloch. Queda abierta en Lean la
comparación con la memoria de una cadena de Markov finita.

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
