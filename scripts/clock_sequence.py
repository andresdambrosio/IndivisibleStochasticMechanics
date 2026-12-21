"""Comparar registros y predicciones condicionales. Cálculo exacto en Q(√17)."""
from fractions import Fraction as F
from itertools import product

from clock_alphabet import LABELS, RAYS, packet, physical, tests
from clock_error import ZERO, ONE, HALF, q, mul, add, neg, nonnegative, constructions


def diff(a, b):
    return add(a, neg(b))


def distance(a, b):
    d = diff(a, b)
    return d if nonnegative(d) else neg(d)


def turn(p, stay):
    z, x = p
    return (diff(ONE, x), z) if stay else (x, diff(ONE, z))


def basis(channel):
    return (ZERO if channel else ONE, HALF)


def tv(p, r):
    assert sum(p.values()) == 1 and add(*r.values()) == ONE
    return mul(HALF, add(*(distance(q(p.get(k, 0)), r.get(k, ZERO)) for k in p.keys() | r.keys())))


def check(j, a, weights, points, schedule, query, error):
    """Mantener la distribución de etiquetas, sin reemplazarla por su media."""
    ideal, approx = {}, {}
    checks = 0

    def visit(u, site, w, mass, mixture, resolved):
        nonlocal checks
        total = add(*(m for m, _ in mixture))
        if mass:
            assert nonnegative(total) and total != ZERO
            expected = tests(u)
            for k in (0, 1):
                exact = q(expected[1] if k == 0 else expected[2+site//2])
                got = add(*(mul(m, p[k]) for m, p in mixture))
                delta = distance(got, mul(total, exact))
                assert nonnegative(diff(mul(total, error), delta))
                if resolved:
                    assert delta == ZERO
                checks += 1
        if len(w) == len(schedule):
            k = query if query != 2 else site//2
            prob = tests(u)[1 if not k else 2+site//2] if mass else F(0)
            got = add(*(mul(m, p[k]) for m, p in mixture))
            for bit, x, y in [(0, prob, got), (1, 1-prob, diff(total, got))]:
                ideal[w, bit] = mass*x
                approx[w, bit] = y
            return
        for i in (0, 2):
            cmd = schedule[len(w)]
            measure = cmd == 'Z' or (cmd == '?' and i == site)
            for c in ((0, 1) if measure else (None,)):
                branch, nxt = physical(u, (i, c)) if mass else (0, None)
                out = []
                for m, p in mixture:
                    v = turn(p, i == site)
                    t = mul(m, HALF)
                    if measure:
                        t = mul(t, v[0] if c == 0 else diff(ONE, v[0]))
                        v = basis(c)
                    if t != ZERO:
                        out.append((t, v))
                visit(nxt, i, w+((i, c),), mass*branch, out, resolved or measure)

    visit(packet(j, RAYS[a]), j, (), F(1), list(zip(weights, points)), False)
    gap = tv(ideal, approx)
    assert nonnegative(diff(error, gap))
    return checks, gap


def repeat(k, fresh):
    """Dos bloques por ciclo. Recompresión binaria tras cada canal si fresh."""
    ideal, approx = {}, {}

    def visit(site, c, word, u, mass, prob, left):
        if left == 0:
            ideal[word], approx[word] = mass, prob
            return
        z = F(1, 4) if c else F(3, 4)
        if not fresh and word:
            z = F(1-c)
        for i, j, result in product((0, 2), (0, 2), (0, 1)):
            p1, v = physical(u, (i, None)) if mass else (0, None)
            p2, nxt = physical(v, (j, result)) if mass*p1 else (0, None)
            zero = 1-z if site == j else z
            pr = (1-zero if result else zero)/4
            visit(j, result, word+((i, j, result),), nxt, mass*p1*p2, prob*pr, left-1)

    visit(0, 0, (), packet(0, (1, 0)), F(1), F(1), k)
    gap = tv(ideal, {key: q(p) for key, p in approx.items()})
    assert gap == q(1-F(3, 4)**(k if fresh else min(k, 1)))
    return gap[0]


if __name__ == '__main__':
    count = paths = 0
    for error, points, rows in constructions():
        for j, a in LABELS:
            for sched in ('', 'S', 'Z', 'SS', 'SZ', 'ZZ', 'SSS', 'ZSS', 'S?Z', '??S'):
                gaps = []
                for query in range(3):
                    n, gap = check(j, a, rows[a], points, sched, query, error)
                    gaps.append(gap)
                    count += n
                    paths += 1
                if 'Z' not in sched and '?' not in sched:
                    assert error in gaps
    print(paths, 'leyes conjuntas y', count, 'comparaciones condicionales')
    print('ciclos | una compresión | compresión repetida')
    for k in range(5):
        print(k, repeat(k, False), repeat(k, True), sep='       ')
