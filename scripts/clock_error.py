"""Verificar las cuatro construcciones en Q(sqrt(17)), sin redondear los pesos."""
from fractions import Fraction as F
from math import sqrt

from clock_alphabet import X, Z


def q(a, b=0):
    """a + b sqrt(17)."""
    return F(a), F(b)


def add(*terms):
    return q(sum(a for a, _ in terms), sum(b for _, b in terms))


def mul(x, y):
    a, b = x
    c, d = y
    return q(a*c + 17*b*d, a*d + b*c)


def neg(x):
    return -x[0], -x[1]


def nonnegative(x):
    a, b = x
    if a >= 0:
        return b >= 0 or a*a >= 17*b*b
    return b > 0 and 17*b*b >= a*a


ZERO, ONE, HALF = q(0), q(1), q(F(1, 2))
D = q(F(5, 8), F(-1, 8))


def constructions():
    yield HALF, [(HALF, HALF)], [(ONE,)] * 4
    p = q(F(1, 4))
    r = q(F(3, 4))
    yield p, [(ZERO, ZERO), (ONE, ONE)], [(p, r)]*2 + [(r, p)]*2

    # Triángulo orientado hacia (0,0). El peso se obtiene de la abscisa.
    b = add(HALF, neg(D), neg(D))
    t = add(HALF, neg(D))
    w = q(F(9, 32), F(-1, 32))  # d / (1-b)
    assert mul(w, add(ONE, neg(b))) == D
    u = add(ONE, neg(w))
    v = add(ONE, neg(t))
    yield D, [(ZERO, ZERO), (ONE, b), (b, ONE)], [
        (ZERO, u, w), (ZERO, w, u), (v, ZERO, t), (v, t, ZERO)]
    yield ZERO, [(q(z), q(x)) for z, x in zip(Z, X)], [
        [q(int(i == j)) for i in range(4)] for j in range(4)]


def check():
    for error, points, weights in constructions():
        assert len(weights) == 4
        for point in points:
            for x in point:
                assert nonnegative(x) and nonnegative(add(ONE, neg(x)))
        for row, target in zip(weights, zip(Z, X)):
            assert len(row) == len(points) and all(map(nonnegative, row))
            assert add(*row) == ONE
            differences = []
            for i in (0, 1):
                mean = add(*(mul(w, p[i]) for w, p in zip(row, points)))
                delta = add(mean, neg(q(target[i])))
                differences.append(delta if nonnegative(delta) else neg(delta))
            assert all(nonnegative(add(error, neg(x))) for x in differences)
            assert error in differences
        print(f'{len(points)} etiquetas, error máximo {float(error[0]+error[1]*sqrt(17)):.9f}')


if __name__ == '__main__':
    check()
