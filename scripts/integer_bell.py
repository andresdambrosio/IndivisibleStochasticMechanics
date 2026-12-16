"""CHSH para dos mezcladores enteros. Solo biblioteca estándar, aritmética exacta."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))


def fuente(p, q):
    # Producto (1,1) por (p,q) seguido de un intercambio con signo en la segunda fila.
    return ((p, q), (q, -p))


def filas(m):
    return tuple((a+b, a-b) for a, b in m)


def columnas(m):
    return tuple(zip(*filas(tuple(zip(*m)))))


def lectura(m, x, y):
    a = columnas(m) if x else m
    b = filas(a) if y else a
    pesos = [b[i][j]**2 for i, j in PAIRS]
    total = sum(pesos)
    if not total:
        raise ValueError("La fuente necesita al menos una entrada distinta de cero.")
    return tuple(Fraction(w, total) for w in pesos)


def correlacion(tabla):
    a, b, c, d = tabla
    return a+d-b-c


def ensayo(m):
    assert filas(columnas(m)) == columnas(filas(m))
    tablas = {(x, y): lectura(m, x, y) for x, y in PAIRS}
    for (x, y), (a, b, c, d) in tablas.items():
        assert a+b+c+d == 1 and min(a, b, c, d) >= 0
        assert a+b == sum(tablas[x, 0][:2])
        assert a+c == sum(tablas[0, y][::2])
    s = sum((-1)**(x*y)*correlacion(tablas[x, y]) for x, y in PAIRS)
    (a, b), (c, d) = m
    u, v = a-d, b+c
    assert s == Fraction(u*u+2*u*v-v*v, a*a+b*b+c*c+d*d)
    assert s*s < 8
    return tablas, s


def comprobar():
    for a, b, c, d in product(range(-2, 3), repeat=4):
        if a or b or c or d:
            ensayo(((a, b), (c, d)))
    mas, _ = ensayo(fuente(1, 1))
    menos, _ = ensayo(fuente(1, -1))
    assert mas[0, 0] == menos[0, 0]
    assert correlacion(mas[0, 1]) == 1 and correlacion(menos[0, 1]) == -1
    assert ensayo(fuente(5, 2))[1] == Fraction(82, 29)
    p, q = 1, 0
    for _ in range(20):
        _, s = ensayo(fuente(p, q))
        assert 8-s*s == Fraction(4, (p*p+q*q)**2)
        p, q = 2*p+q, p


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, nargs="?", default=5)
    parser.add_argument("q", type=int, nargs="?", default=2)
    args = parser.parse_args()
    if args.p == args.q == 0:
        parser.error("La fuente nula carece de probabilidades.")
    comprobar()
    estado = fuente(args.p, args.q)
    datos, valor = ensayo(estado)
    print("Fuente", estado)
    print("x y      P00      P01      P10      P11        E")
    for (x, y), tabla in datos.items():
        print(x, y, *(str(t).rjust(8) for t in (*tabla, correlacion(tabla))))
    print(f"S = {valor} ≈ {float(valor):.9f}    8 − S² = {8-valor**2}")
