"""Experimento III.6.3 con aritmética exacta. Ejecutar desde la raíz del proyecto."""
from argparse import ArgumentParser
from fractions import Fraction as F

from integer_bell import PAIRS, columnas, correlacion, ensayo, filas, fuente
from integer_walk import paso, pesos


def medir(estado, t):
    """Conservar el sitio como etiqueta hasta sumar todos los cuadrados."""
    assert sum(pesos(estado)) == 2**t
    tablas = {}
    for x, y in PAIRS:
        cuentas = [0] * 4
        for p, q in estado:
            m = fuente(p, q)
            if x:
                m = columnas(m)
            if y:
                m = filas(m)
            for k, (i, j) in enumerate(PAIRS):
                cuentas[k] += m[i][j]**2
        total = sum(cuentas)
        assert total == 2**(t+1+x+y)
        a, b, c, d = tablas[x, y] = tuple(F(k, total) for k in cuentas)
        assert a+b+c+d == 1 and a+b == a+c == F(1, 2)
    s = sum((-1)**(x*y) * correlacion(tablas[x, y]) for x, y in PAIRS)
    exceso = sum(q*(p-q) for p, q in estado)
    assert s == 2 + F(4*exceso, 2**t)
    assert s*s < 8
    return tablas, s


def simular(n, pasos):
    estado = [(1, 0)] + [(0, 0)] * (n-1)
    for t in range(pasos+1):
        tablas, s = medir(estado, t)
        yield estado, tablas, s
        if t < pasos:
            estado = paso(estado)


def comprobar():
    for n in range(1, 13):
        for t, (estado, tablas, s) in enumerate(simular(n, 12)):
            if n < 3 or t < 3:
                assert abs(s) <= 2
            # Control independiente mediante las leyes normalizadas de IntegerBell.
            mezcla = [((p*p+q*q), ensayo(fuente(p, q))[0])
                      for p, q in estado if p or q]
            for xy in PAIRS:
                for k in range(4):
                    assert sum(F(w, 2**t)*m[xy][k] for w, m in mezcla) == tablas[xy][k]
    historia = list(simular(3, 3))
    assert [s for _, _, s in historia] == [2, 0, 1, F(5, 2)]
    estado, tablas, _ = historia[-1]
    assert estado == [(1, 1), (2, 1), (-1, 0)]
    assert [correlacion(tablas[xy]) for xy in PAIRS] == [F(1, 2), F(3, 4), F(3, 4), F(-1, 2)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sitios", type=int, default=3)
    parser.add_argument("--pasos", type=int, default=3)
    args = parser.parse_args()
    if args.sitios < 1 or args.pasos < 0:
        parser.error("Se necesita al menos un sitio y una cantidad no negativa de pasos.")
    comprobar()
    for tiempo, (estado, tablas, valor) in enumerate(simular(args.sitios, args.pasos)):
        print(f"t={tiempo:2}    S={str(valor):>6}    {estado}")
    print("x y      P00      P01      P10      P11        E")
    for (x, y), tabla in tablas.items():
        print(x, y, *(str(t).rjust(8) for t in (*tabla, correlacion(tabla))))
