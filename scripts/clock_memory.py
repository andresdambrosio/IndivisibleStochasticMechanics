"""Registros independientes y memoria en el anillo. Solo aritmética exacta."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from integer_walk import paso, pesos
from walk_clock import ZERO, branches


def packet(site, pair):
    return tuple(pair if x == site else ZERO for x in range(4))


def read(state, n):
    for _ in range(n):
        state = paso(state)
    w = pesos(state)
    return tuple(F(x, sum(w)) for x in w)


def after_cut(state, n, r):
    """Proyectar en posición o en posición y canal. Descartar el resultado."""
    cut = paso(paso(state))
    total = sum(pesos(cut))
    out = [F(0)] * 4
    for x, (a, b) in enumerate(cut):
        for prob, pair in [(r, (a, b)), (1-r, (a, 0)), (1-r, (0, b))]:
            weight = prob * F(sum(t*t for t in pair), total)
            if weight:
                for i, v in enumerate(read(packet(x, pair), n)):
                    out[i] += weight*v
    assert sum(out) == 1
    return tuple(out)


def check_words(start, eta, reset, depth):
    """Inspeccionar en cada paso, agrupar por palabra observada y estado físico."""
    paths = {(start, ''): F(1)}
    tested = 0
    for t in range(1, 2*depth+1):
        nxt = defaultdict(F)
        for (u, word), mass in paths.items():
            for hit, prob, v in branches(u, reset):
                if t % 2:
                    assert not hit
                    nxt[v, word] += mass*prob
                    continue
                saved = eta if hit else F(0)
                nxt[v, word+'0'] += mass*prob*(1-saved)
                nxt[v, word+'1'] += mass*prob*saved
        paths = {k: v for k, v in nxt.items() if v}
        if t % 2 == 0:
            hist = defaultdict(F)
            for (_, word), mass in paths.items():
                hist[word] += mass
            assert sum(hist.values()) == 1
            for bits in product('01', repeat=t//2):
                p = eta/2
                assert hist[''.join(bits)] == p**bits.count('1') * (1-p)**bits.count('0')
                tested += 1
    return tested


def check():
    a, b = (packet(x, (1, 0)) for x in (0, 2))
    assert read(a, 2) == read(b, 2) == (F(1, 2), 0, F(1, 2), 0)
    assert read(a, 4)[2] == read(b, 4)[0] == 1
    assert after_cut(a, 2, F(1)) == after_cut(b, 2, F(1)) == read(a, 2)
    print('r   P(1|inicio 0)   P(1|inicio 2)   error minimax')
    for r in map(F, ['0', '1/4', '1/2', '3/4', '1']):
        x, y = (after_cut(u, 1, r)[1] for u in (a, b))
        assert (x, y) == ((1+r)/2, (1-r)/2)
        assert max(abs(x-F(1, 2)), abs(y-F(1, 2))) == r/2
        print(r, x, y, r/2, sep='        ')
        for n in range(17):
            u, v = (after_cut(s, n, r) for s in (a, b))
            assert (u == v) == (r == 0 or n % 4 != 1)
    count = sum(check_words(packet(x, pair), eta, reset, 8)
                for x, pair, eta, reset in product(
                    (0, 2), ((1, 0), (0, 1), (2, -3)), (F(0), F(3, 5), F(1)), (False, True)))
    print(count, 'probabilidades de palabras verificadas')


if __name__ == '__main__':
    check()
