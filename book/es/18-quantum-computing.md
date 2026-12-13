# 18. Computación cuántica: dos compuertas que se cancelan

> Código: `IndivisibleStochasticMechanics/Quantum/Circuit.lean`,
> `Quantum/CircuitReadout.lean`, `Examples/DoubleHadamard.lean`,
> `Examples/CircuitGates.lean` y `Examples/BellCircuit.lean`

Te doy un bit, $0$ o $1$. Lo preparás en un qubit y aplicás dos veces la misma
compuerta. Si leés el qubit al final, recuperás el bit con certeza. Si lo leés
también a mitad de camino, acertás al final solo la mitad de las veces. ¿Cómo
puede la segunda compuerta recuperar una diferencia que parecía haber desaparecido?

## Dos formas de hacer el experimento

Usamos la compuerta de Hadamard del [capítulo 11](11-composite-systems.md)
([Nielsen y Chuang, caps. 1 y 4](https://doi.org/10.1017/CBO9780511976667)).
Acá $H$ es una compuerta. En el [capítulo 6](06-indivisible-qubit.md)
usábamos la misma letra para el hamiltoniano.

$$H=\frac{1}{\sqrt{2}}\begin{pmatrix}1&1\\1&-1\end{pmatrix},
\qquad H^2=I.$$

La primera compuerta produce $(|0\rangle+|1\rangle)/\sqrt{2}$ si entra $0$
y $(|0\rangle-|1\rangle)/\sqrt{2}$ si entra $1$. Medir en la base de
configuraciones da las mismas probabilidades en ambos casos. El signo relativo
es distinto. La segunda Hadamard convierte esa diferencia en una lectura.

Seguí las dos amplitudes que llevan de $0$ a $1$. Si no hay registro
intermedio, se suman antes de calcular la probabilidad,

$$P(1\mid 0)=|H_{10}H_{00}+H_{11}H_{10}|^2
=\left|\tfrac12-\tfrac12\right|^2=0.$$

Si un aparato registra el bit intermedio en dos estados distinguibles, al
ignorar el puntero quedan dos probabilidades que se suman. Es la regla que
demostramos en el [capítulo 10](10-collapse-and-decoherence.md).

$$P_{\mathrm{med}}(1\mid 0)=|\tfrac12|^2+|-\tfrac12|^2=\tfrac12.$$

| Protocolo | Probabilidad final de 0 si entra 0 | Probabilidad final de 0 si entra 1 |
|---|---:|---:|
| Dos Hadamard sin registro | 1 | 0 |
| Registro ideal intermedio, lectura descartada | 1/2 | 1/2 |
| Sortear un bit según las probabilidades de cada compuerta | 1/2 | 1/2 |

En el [capítulo 1](01-motivation.md) la evolución sin medición intercambiaba
las entradas. Acá las devuelve intactas. En ambos casos, las probabilidades
intermedias por sí solas perdieron una distinción que reaparece al final.

## ¿Podría funcionar otra regla estocástica?

Escribí $B(U)_{ij}=|U_{ij}|^2$. La [correspondencia de Barandes](https://arxiv.org/abs/2302.10778)
aplicada a las compuertas acumuladas da tres matrices,

$$\Gamma_0=I,\qquad \Gamma_1=B(H)=J=\frac12
\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad \Gamma_2=B(HH)=I.$$

Probar que $J^2=J$ descarta la simulación compuerta por compuerta. Para
descartar **cualquier** regla sobre el bit intermedio, fijate en las columnas.
En $\Delta J$ son iguales para toda matriz $\Delta$. En $I$ son distintas.
Por eso ninguna regla común a las dos entradas puede satisfacer $\Delta J=I$.
Si te permitieran recordar el bit inicial, podrías devolverlo directamente.
Ese simulador tendría memoria adicional.

## Del circuito al proceso

En Lean una lista guarda las compuertas en el orden de ejecución. Después de
$k$ pasos la primera compuerta actúa a la derecha del producto,

$$U_0=I,\qquad U_k=G_k\cdots G_1,\qquad \Gamma_k=B(U_k).$$

Para usar el reloj real del [capítulo 4](04-indivisible-processes.md)
mantenemos fijo cada producto hasta el siguiente entero y el último para
siempre. Es una convención para estudiar los cortes entre compuertas.
La dinámica dentro de una compuerta queda fuera de este modelo.
`Circuit.division_iff` prueba que basta verificar las factorizaciones en
los cortes enteros posteriores. Cada corte puede usar su propia matriz.

## Cuánto falla la mejor simulación

Aplicá una Hadamard a cada uno de $n$ qubits en paralelo. Repetí la capa.
Hay $N=2^n$ entradas posibles. Por la regla del producto del capítulo 11,
después de la primera capa todas las columnas son uniformes. La segunda
capa devuelve la entrada completa.

Calculemos el [defecto de división](10-collapse-and-decoherence.md) en el
corte entre capas. Cualquier procesamiento del registro intermedio da una
misma distribución $q$ para todas las entradas. Si la entrada era $j$, el
resultado correcto está concentrado en $j$. La distancia de variación total
es la probabilidad de errar,

$$d_{\mathrm{TV}}(\delta_j,q)=\tfrac12\left(1-q_j+\sum_{i\ne j}q_i\right)=1-q_j.$$

Alguna coordenada de $q$ vale a lo sumo $1/N$. Por tanto, el peor error es
al menos $1-1/N$. Dejar la distribución uniforme alcanza esa cota. Entre
las capas basta la identidad y después de la segunda nada cambia. Esto
resuelve también el supremo sobre todos los tiempos posteriores,

$$\boxed{\delta(1)=1-\frac{1}{2^n}}.$$

Para un qubit el defecto es $1/2$. Para diez ya es $1023/1024$. Sin embargo,
un simulador que conoce este circuito puede devolver la entrada sin calcular
amplitudes. **Un defecto cercano a uno es compatible con una simulación
clásica sencilla.** La dificultad de simular circuitos generales sigue abierta.
Para comparar, [Aaronson y Gottesman](https://arxiv.org/abs/quant-ph/0406196)
estudian simulación eficiente para toda una familia de circuitos estabilizadores.

## Una fase que se vuelve visible

Insertá entre las Hadamard una compuerta que cambia la fase de $|1\rangle$.

$$P_\theta=\operatorname{diag}(1,e^{i\theta}),\qquad B(P_\theta)=I.$$

Si entra $0$, justo antes de la segunda Hadamard seguís teniendo mitad y
mitad para cualquier ángulo. Seguí ahora las amplitudes hasta el final.

$$\frac{|0\rangle+e^{i\theta}|1\rangle}{\sqrt2}
\xrightarrow{H}
\frac{1+e^{i\theta}}{2}|0\rangle+
\frac{1-e^{i\theta}}{2}|1\rangle.$$

$$P(0\mid 0)=\left|\frac{1+e^{i\theta}}2\right|^2
=\frac{1+\cos\theta}{2}.$$

Si un aparato registra el bit en la base de configuraciones justo antes de
la última $H$, cada alternativa da $0$ con probabilidad $1/2$. Al descartar
el registro desaparece la dependencia con el ángulo.

| Ángulo | Retorno sin registro | Retorno con registro |
|---|---:|---:|
| $0$ | 1 | 1/2 |
| $\pi/2$ | 1/2 | 1/2 |
| $\pi$ | 0 | 1/2 |

En particular, $P_\pi=Z$ y $HZH=X$. La fase cambia el circuito que devuelve
el bit por uno que lo invierte. Conocer las tres matrices de probabilidades
de las compuertas por separado no alcanza para distinguir esos circuitos.

## ¿Qué pasa si leés solo parte del registro?

Para aplicar una compuerta a un qubit, separá su etiqueta del resto de la
cadena. La compuerta actúa sobre ese bit y deja los demás intactos. Podés
hacer lo mismo con dos posiciones distintas, aunque estén lejos entre sí.

Prepará la entrada visible $j$ y los qubits auxiliares en $0$. Llamá $U$ al
primer bloque, que incluye la preparación, y $W$ al segundo. Para obtener
la probabilidad de leer $i$, sumá sobre las salidas auxiliares $e$.

$$P(i\mid j)=\sum_e |(WU)_{(i,e),(j,0)}|^2.$$

¿Cuándo da lo mismo multiplicar las matrices de probabilidades de los dos
bloques? Para esta entrada y esta salida, exactamente cuando la interferencia
total del [capítulo 6](06-indivisible-qubit.md) se anula al sumar,

$$\sum_e \big[B(WU)-B(W)B(U)\big]_{(i,e),(j,0)}=0.$$

El producto usa los registros **completos** en el corte. Descartar los
auxiliares antes de aplicar $W$ podría perder información que $W$ utiliza.
La suma puede anularse incluso si algunos términos son distintos de cero.

## El par de Bell visto de a un bit

Volvamos al [capítulo 11](11-composite-systems.md). Aplicá $H$ al primer
bit y después CNOT, que invierte el segundo si el primero vale $1$.

$$|00\rangle \xrightarrow{H\otimes I}
\frac{|00\rangle+|10\rangle}{\sqrt2}
\xrightarrow{\mathrm{CNOT}}
\frac{|00\rangle+|11\rangle}{\sqrt2}.$$

Para leer ambos bits en la base $Z$, leelos directamente. Para leerlos
en la base $X$, aplicá primero $H$ a cada uno. La marca ✓ indica que justo
después de CNOT un aparato registró ambos bits en $Z$ y descartamos su lectura.

| Base final | Registro intermedio | 00 | 01 | 10 | 11 |
|---|---|---:|---:|---:|---:|
| Z | — | 1/2 | 0 | 0 | 1/2 |
| Z | ✓ | 1/2 | 0 | 0 | 1/2 |
| X | — | 1/2 | 0 | 0 | 1/2 |
| X | ✓ | 1/4 | 1/4 | 1/4 | 1/4 |

En la base $X$, ¿qué cambia si mirás solo el primer bit? Para obtener
$0$ sumás las columnas $00$ y $01$. Sin registro ganás $1/4$ en la primera
y perdés $1/4$ en la segunda. El resultado sigue siendo $1/2$. Para detectar
el efecto del registro, compará los dos bits. Sin registro siempre coinciden
y con registro coinciden la mitad de las veces.

## Qué quedó verificado

- `ISM.Circuit.prefixMatrix_append` y `process_nat` dan el orden del producto
  y las probabilidades de cada prefijo de un circuito unitario finito.
- En `ISM.DoubleHadamard`, `coherent`, `gatewise`, `no_factor` y `not_division`
  demuestran la diferencia entre los dos cálculos. `measured` prueba que
  cualquier aparato ideal en esta base convierte el corte en evento de división
  y deja uniforme la distribución final del qubit.
- `ISM.Circuit.flat_return_defect` cubre cualquier primera compuerta que dé
  probabilidades uniformes seguida por su inversa, en dimensión finita no nula.
  `ISM.DoubleHadamard.layers_defect` lo aplica a las dos capas. La aplicación
  al defecto y las pruebas en Lean son el trabajo de este capítulo.
- `ISM.CircuitGates.phase_readout` y `phase_recorded` cubren cualquier ángulo.
- `ISM.Circuit.readout_exact_iff` da el criterio de lectura parcial.
- `ISM.BellCircuit.output`, `recorded`, `first_bit` y `first_bit_recorded`
  dan las distribuciones conjuntas y marginales.

## Ejercicios

1. Repetí el cálculo de las dos amplitudes para la entrada $1$ y la salida $0$.
2. Para dos qubits, elegí $q=(1/2,1/4,1/4,0)$. ¿Qué entrada da el peor error?
   ¿Qué ganás al reemplazar $q$ por la distribución uniforme?
3. Para $\theta=\pi/3$, calculá la probabilidad de salida $1$ con y sin
   registro si entra $0$. ¿Podés distinguir $\theta$ de $-\theta$ con esta lectura?
