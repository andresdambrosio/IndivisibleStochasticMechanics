"""Ocho etiquetas clásicas contra ramas físicas del anillo. Fracciones exactas."""
from fractions import Fraction as F
from itertools import product

from clock_memory import packet, read
from integer_walk import paso, pesos


# Orden cíclico de los cuatro puntos medios (canal cero, vecino derecho).
RAYS = ((1, 0), (1, 1), (0, 1), (1, -1))
HALF = F(1, 2)
Z = (1, HALF, 0, HALF)
X = (HALF, 1, HALF, 0)
LABELS = tuple(product((0, 2), range(4)))
# None mide solo posición. 0 y 1 son resultados del control más fino.
EVENTS = tuple(product((0, 2), (None, 0, 1)))


def classical(label, event):
    j, a = label
    i, c = event
    b = (a + (1 if i == j else -1)) % 4
    if c is None:
        return HALF, (i, b)
    return HALF * (Z[b] if c == 0 else 1-Z[b]), (i, 2*c)


def terminal(label):
    j, a = label
    x = X[a] if j == 0 else 1-X[a]
    return (int(j == 2), Z[a], x, 1-x)


def physical(u, event):
    i, c = event
    v = paso(paso(u))
    a, b = v[i]
    w = packet(i, (a if c != 1 else 0, b if c != 0 else 0))
    return F(sum(pesos(w)), sum(pesos(v))), w


def tests(u):
    z = F(sum(a*a for a, _ in u), sum(pesos(u)))
    nxt = read(u, 1)
    return (read(u, 0)[2], z, nxt[1], nxt[3])


def check_path(u, label, depth):
    assert tests(u) == terminal(label)
    if not depth:
        return 1
    count = 1
    totals = {False: F(0), True: F(0)}
    for e in EVENTS:
        p, v = physical(u, e)
        q, new = classical(label, e)
        assert p == q
        totals[e[1] is None] += p
        if p:
            count += check_path(v, new, depth-1)
    assert all(t == 1 for t in totals.values())
    return count


def check():
    reached = {label for j in (0, 2) for e in EVENTS
               for p, label in [classical((j, 0), e)] if p}
    assert reached == set(LABELS)
    n = sum(check_path(packet(j, RAYS[a]), (j, a), 4) for j, a in LABELS)
    print(len(reached), 'etiquetas alcanzables')
    print(n, 'historias de peso positivo hasta cuatro bloques, incluidas las vacías')
    print(4*n, 'probabilidades terminales verificadas')


if __name__ == '__main__':
    check()
