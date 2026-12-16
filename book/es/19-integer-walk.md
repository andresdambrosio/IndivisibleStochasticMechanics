# 19. Física discreta desde primeros principios

> Código en `IndivisibleStochasticMechanics/Examples/IntegerWalk.lean`.
> [Experimento reproducible en Python](https://github.com/andresdambrosio/IndivisibleStochasticMechanics/blob/main/scripts/integer_walk.py).

Imaginá tres detectores en un anillo. Preparás dos veces el mismo sitio. Si leés
ahora, ambas preparaciones encienden el detector 0 con certeza. Si esperás un paso,
una enciende el 1 con certeza y la otra el 2. ¿Qué dato sobrevivió al primer instante?

En el [capítulo 13](13-what-a-process-remembers.md#un-bit-antes-de-fourier)
vimos que una fase relativa puede quedar invisible en la distribución presente.
Acá ensayamos el camino inverso. Vamos a **postular una regla local con enteros**
y averiguar qué pesos puede usar un detector. El modelo resulta ser la caminata
de Hadamard estudiada por [Nayak y Vishwanath](https://arxiv.org/abs/quant-ph/0010117),
con contorno periódico. La elección de hipótesis para esta prueba y la
formalización son del proyecto.

## Lo que ponemos a mano

1. El espacio es un anillo de $N\ge 1$ sitios. El tiempo avanza en pasos
   simultáneos. Cada sitio recibe dos enteros con signo, $a,b$. Son datos
   del cálculo. Su interpretación como entidades físicas queda abierta.
2. En cada sitio mezclamos los dos canales con la misma regla lineal
   $(a,b)\mapsto(a+b,a+s b)$, donde $s\in\{-1,1\}$. Mandamos la primera
   salida al vecino de la derecha y la segunda al de la izquierda.
   Fijamos tres signos y la magnitud de los cuatro coeficientes.
3. Los canales aportan pesos que se suman. La misma función $w$ sirve en
   todos los sitios, $w(z)\ge 0$, $w(0)=0$ y $w(1)=1$. Usamos los pesos
   relativos para las probabilidades de detección. Exigimos un factor global
   $g$ independiente de lo que entra en el mezclador.

$$
w(a+b)+w(a+s b)=g\,[w(a)+w(b)] \quad (a,b\in\mathbb Z).
$$

¿Por qué pedir ese balance local? Si el total de un paquete dependiera de
su mezcla interna, al normalizar cambiaría el peso relativo de otro paquete
lejano, aunque todavía no pudieran encontrarse. Es una hipótesis física
fuerte. También elegimos sumar pesos de canales y sumar enteros con signo
cuando varias contribuciones llegan al mismo canal.

## Lo que queda determinado

**Teorema** (`ISM.IntegerWalk.rigidity`). Bajo esas hipótesis, necesariamente

$$
s=-1,\qquad g=2,\qquad w(z)=z^2.
$$

Probá primero $(1,0)$. Las dos salidas valen 1, así que $g=2$. Con $s=1$,
la entrada $(1,-1)$ daría dos ceros, imposible porque $2[1+w(-1)]\ge 2$.
Con $s=-1$, la entrada $(0,b)$ muestra que $w(-b)=w(b)$. Finalmente,
poné $b=1$ y despejá

$$
w(a+1)=2w(a)-w(a-1)+2.
$$

Desde 0 y 1 obtenés 4, 9, 16… La inducción da el cuadrado en todos los
naturales y la simetría lo extiende a los enteros. La identidad
$(a+b)^2+(a-b)^2=2(a^2+b^2)$ comprueba que la solución funciona.

Ese es el alcance de la deducción. La lectura proporcional al peso y la
forma lineal del mezclador ya estaban en los postulados. La prueba deja
abierta la regla de Born para preparaciones y mediciones generales.

## Qué ve el detector

Llamá $R_x,L_x$ a los dos enteros del sitio $x$. Un paso da

$$
R'_x=R_{x-1}+L_{x-1},\qquad L'_x=R_{x+1}-L_{x+1}.
$$

Los índices se toman módulo $N$. El transporte permuta los canales, así
que el peso total $W=\sum_x(R_x^2+L_x^2)$ se duplica en cada paso. Para
$W_0>0$ la probabilidad de posición es

$$
P_t(x)=\frac{R_x(t)^2+L_x(t)^2}{2^t W_0}.
$$

Lean verifica el crecimiento del peso, la normalización y el alcance de
las dependencias (`double`, `total`, `law`, `cone`). Si dos estados coinciden
a distancia de hasta $t$ sitios de $x$, sus dos enteros en $x$ coinciden
después de $t$ pasos. Para comparar probabilidades locales también hay que
igualar el peso inicial total.

Volvamos a los tres detectores. En el sitio 0 poné $(1,1)$ o $(1,-1)$,
con ceros en los demás. Hasta los pesos de los canales por separado
coinciden. El primer par produce $(2,0)$, el segundo $(0,2)$. Tras el
transporte obtenés la tabla que verifica `interference`.

| Preparación | Ley inicial sobre los sitios 0, 1, 2 | Tras un paso |
|---|---|---|
| $(1,1)$ | $(1,0,0)$ | $(0,1,0)$ |
| $(1,-1)$ | $(1,0,0)$ | $(0,0,1)$ |

Cada columna de tiempo corresponde a un ensayo con lectura terminal.
Probalo con `python3 scripts/integer_walk.py --sitios 3 --pasos 1`.

## ¿Qué falta para unificar?

Si dividís cada canal por $\sqrt{W_t}$, el mezclador pasa a ser
$\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$. Recuperamos una
caminata cuántica conocida. El cálculo usa enteros que pueden crecer
sin límite. El anillo y el reloj son parte del modelo. Todavía tenemos
que explicar por qué la naturaleza elegiría esos ingredientes.

- **Composición.** ¿Cómo se combinan dos anillos preparados por fuentes
  independientes? La primera prueba será [Bell](11-composite-systems.md).
  Con ajustes independientes de la variable compartida y respuestas que
  factorizan a variable fija se obtiene $|S|\le 2$
  ([Brunner y colaboradores](https://arxiv.org/abs/1303.2849)).
  El cono de una caminata individual deja abierta la regla de composición.
- **Materia y relatividad.** Buscamos una familia con un límite controlado
  de bajas energías. [D’Ariano y Perinotti](https://arxiv.org/abs/1306.1934)
  obtienen Dirac en un régimen de un autómata que supone unitariedad.
  Habría que justificar cada hipótesis, cuantificar el error en detectores,
  incorporar interacciones y buscar señales de un sistema de referencia preferido.
- **Gravedad.** Una partícula sobre una métrica dada, como en
  [Arrighi, Facchini y Forets](https://arxiv.org/abs/1505.07023), es un primer
  control. Una geometría dinámica exige especificar cómo la materia modifica
  las relaciones causales y cómo estas afectan a la materia. Habría que
  recuperar, entre otras cosas, el [reloj del capítulo 17](17-gravity.md)
  y el límite de campo débil con la misma ley.

Una desviación que desaparece al refinar la malla puede ser un error numérico.
Para hablar de física nueva necesitamos una escala física fijada de forma
independiente y una predicción que permita descartar el modelo.

## Ejercicios

1. Quitá la no negatividad. Verificá que $s=1$, $g=2$ y $w(z)=z$
   satisfacen el balance. ¿Por qué falla la interpretación probabilística?
2. Empezá con $(1,1)$ en el sitio 0 de un anillo de siete sitios. Calculá
   $P_4(2)$ y compará con descartar los signos en cada paso.
3. Si la regla fuese $(a,b)\mapsto(a,b)$, ¿qué pesos admitiría? ¿Qué nos
   dice esto sobre el papel del mezclador en el teorema?
