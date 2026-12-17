"""III.6.4.A. Separación, registro y lectura conjunta con fracciones exactas."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F

from integer_bell import PAIRS, columnas, correlacion, filas, fuente
from walk_source import simular


def emitir(estado):
    # z etiqueta la fuente. a, b son las dos posiciones. h es el bit de Bruno.
    u = {}
    for z, (p, q) in enumerate(estado):
        m = fuente(p, q)
        for i, j in PAIRS:
            if m[i][j]:
                u[z, 0, 0, 0, i, j] = m[i][j]
    return u


def avanzar(u, largo):
    return {(z, (a-1) % largo, (b+1) % largo, h, i, j): v
            for (z, a, b, h, i, j), v in u.items()}


def registrar(u):
    return {(z, a, b, h ^ j, i, j): v for (z, a, b, h, i, j), v in u.items()}


def leer(u):
    bloques = defaultdict(lambda: [[0, 0], [0, 0]])
    for (z, a, b, h, i, j), v in u.items():
        bloques[z, a, b, h][i][j] = v
    tablas = {}
    for x, y in PAIRS:
        pesos = [0] * 4
        for m in bloques.values():
            assert filas(columnas(m)) == columnas(filas(m))
            if x:
                m = columnas(m)
            if y:
                m = filas(m)
            for n, (i, j) in enumerate(PAIRS):
                pesos[n] += m[i][j]**2
        total = 2**(4+x+y)  # t = 3 pasos de preparación
        assert sum(pesos) == total
        tablas[x, y] = tuple(F(p, total) for p in pesos)
    return tablas


def puntaje(tablas):
    for a, b, c, d in tablas.values():
        assert min(a, b, c, d) >= 0 and a+b+c+d == 1 and a+b == a+c == F(1, 2)
    return sum((-1)**(x*y)*correlacion(tablas[x, y]) for x, y in PAIRS)


def modelo_local(r):
    """Cuatro valores compartidos (s,b). Alicia entrega b XOR (xs)."""
    assert F(2, 5) <= r <= 1
    medias = ((F(1), -F(1, 3)), ((1-r)/5, 5*(1-r)/3))
    tablas = {}
    for x, y in PAIRS:
        tabla = [F(0)] * 4
        for s, b in PAIRS:
            i = b ^ (s*x)
            igual = (1 + medias[y][s])/2
            assert 0 <= igual <= 1
            peso = F(5 if s == 0 else 3, 16)
            tabla[2*i+b] += peso*igual
            tabla[2*i+1-b] += peso*(1-igual)
        tablas[x, y] = tuple(tabla)
    return tablas


def mezclar(libre, copia, r):
    tablas = {xy: tuple((1-r)*p+r*q for p, q in zip(libre[xy], copia[xy]))
              for xy in PAIRS}
    s = puntaje(tablas)
    assert s == F(5, 2)-5*r/4
    assert (abs(s) > 2) == (r < F(2, 5))
    if r >= F(2, 5):
        assert modelo_local(r) == tablas
    return s


def ensayo(largo, pasos, r):
    estado, inicial, _ = list(simular(3, 3))[-1]
    u = emitir(estado)
    v = registrar(u)
    for k in range(pasos+1):
        posiciones = {(a, b) for _, a, b, *_ in u}
        assert posiciones == {((-k) % largo, k % largo)}
        a, b = posiciones.pop()
        distancia = min(abs(a-b), largo-abs(a-b))
        if 4*k <= largo:
            assert distancia == 2*k
        w = registrar(v)
        assert w == u
        libre, copia, deshecha = map(leer, (u, v, w))
        assert libre == inicial == deshecha
        assert libre[0, 1][0] == F(7, 16)
        for x in (0, 1):
            assert libre[x, 0] == copia[x, 0]
            assert copia[x, 1] == (F(1, 4),)*4
        yield (k, a, b, distancia, puntaje(libre), puntaje(copia),
               puntaje(deshecha), mezclar(libre, copia, r))
        u, v = avanzar(u, largo), avanzar(v, largo)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--largo", type=int, default=17)
    parser.add_argument("--pasos", type=int, default=4)
    parser.add_argument("--registro", type=F, default=F(2, 5))
    args = parser.parse_args()
    if args.largo < 1 or args.pasos < 0 or not 0 <= args.registro <= 1:
        parser.error("Se requiere largo positivo, pasos no negativos y registro entre 0 y 1.")
    for largo in (1, 2, 5, 8):
        for r in (F(0), F(39, 100), F(2, 5), F(41, 100), F(1)):
            list(ensayo(largo, largo+1, r))
    print("       k       a       b       d   libre   copia  desh.    r=" + str(args.registro))
    for fila in ensayo(args.largo, args.pasos, args.registro):
        print("".join(str(x).rjust(8) for x in fila))
