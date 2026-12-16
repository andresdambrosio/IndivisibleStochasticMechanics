"""Caminata entera de IntegerWalk.lean. Solo biblioteca estándar de Python 3."""
import argparse
from fractions import Fraction


def paso(estado):
    """Mezclar y transportar en un anillo. Cada canal tiene un solo origen."""
    n = len(estado)
    return [(sum(estado[x-1]), estado[(x+1) % n][0] - estado[(x+1) % n][1])
            for x in range(n)]


def pesos(estado):
    return [a*a + b*b for a, b in estado]


def simular(n, pasos, signo):
    estado = [(1, signo)] + [(0, 0)] * (n - 1)
    for t in range(pasos + 1):
        w = pesos(estado)
        total = sum(w)
        assert total == 2**(t+1)
        assert all(p == 0 or min(x, n-x) <= t for x, p in enumerate(w))
        yield [Fraction(p, total) for p in w]
        estado = paso(estado)


def comprobar():
    a, b = [list(simular(3, 1, s)) for s in (1, -1)]
    assert a[0] == b[0] == [1, 0, 0]
    assert a[1] == [0, 1, 0] and b[1] == [0, 0, 1]
    for n in (1, 2, 3, 8, 17):
        for s in (1, -1):
            for p in simular(n, 40, s):
                assert sum(p) == 1 and min(p) >= 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sitios", type=int, default=7)
    parser.add_argument("--pasos", type=int, default=4)
    args = parser.parse_args()
    if args.sitios < 1 or args.pasos < 0:
        parser.error("Se requiere al menos un sitio y una cantidad no negativa de pasos.")
    comprobar()
    for signo in (1, -1):
        print(f"Preparación (1, {signo}) en el sitio 0. Probabilidades por sitio.")
        for t, p in enumerate(simular(args.sitios, args.pasos, signo)):
            print(f"t={t:2}", " ".join(str(q).rjust(6) for q in p))
