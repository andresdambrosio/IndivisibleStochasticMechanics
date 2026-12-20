"""Dos marcas y cuatro controles. Cada bloque dura dos pasos del anillo."""
import cmath
from fractions import Fraction as F
from itertools import product
from math import pi

from four_controls import ACTIONS, SIGNS, predict
from walk_clock import run


def response(p, u):
    return p*u / (1-(1-p)*u)


def returns(q, d, p, u, mode):
    """d es la probabilidad de que no haya una lectura Z adicional en el corte."""
    if mode == "fixed":
        z = u**int(1/p)
        same, opposite = (z*z).real, 1
    else:
        z = response(p, u)
        if mode == "replay":
            same, opposite = response(p, u*u).real, 1
        else:
            same, opposite = (z*z).real, abs(z)**2
    return ((1+d*(q*same+(1-q)*opposite))/2,
            (1+d*(q*opposite+(1-q)*same))/2, 0.5, (1+z.real)/2)


def paths(p, period, mode):
    """Agrupar esperas congruentes. La serie geométrica incluye toda la cola."""
    if mode == "fixed":
        n = int(1/p)
        assert n*p == 1
        yield n, n, F(1)
        return
    weights = [(n, p*(1-p)**(n-1)/(1-(1-p)**period)) for n in range(1, period+1)]
    assert sum(w for _, w in weights) == 1
    for n, w in weights:
        if mode == "replay":
            yield n, n, w
        else:
            for m, v in weights:
                yield n, m, w*v


def amplitudes(q, d, p, period, mode):
    """Kets sin el factor inicial 1/√2. Sumar resultados descartados incoherentemente."""
    u = cmath.exp(2j*pi/period)
    result = [0.0]*4
    for n, m, w in paths(p, period, mode):
        for i, j in product(SIGNS, repeat=2):
            prob = float(w * (q if i == j else 1-q)/2)
            x, y = u**(i*n), u**(j*m)
            # Primer pulso, posible lectura Z, control, segundo pulso y proyección +X.
            for a, b, r in [(1, x, d), (1, 0, 1-d), (0, x, 1-d)]:
                mass = prob * float(r) / 4
                result[0] += mass * abs(a + b*y)**2
                result[1] += mass * abs(b + a*y)**2
                result[2] += mass * (abs(a)**2 + abs(b*y)**2)
                result[3] += mass * (abs(a)**2 + abs(b)**2) * abs(1+y)**2 / 2
    return result


def check():
    cases = 0
    for blocks in (2, 4, 8):
        p = F(1, blocks)
        for t, _, _, first, hist in run(32, 2*p, True):
            n = t//2
            assert first == (0 if t % 2 else p*(1-p)**(n-1))
            assert hist[0] == (1-p)**n
        for period, q, d, mode in product((1, 2, 3, 4, 8), (0, F(1, 2), F(3, 4), 1),
                                          (0, F(4, 5), 1), ("fixed", "independent", "replay")):
            angle = 2*pi/period
            predicted = returns(q, d, p, cmath.exp(1j*angle), mode)
            reference = amplitudes(q, d, p, period, mode)
            for action, value, ref in zip(ACTIONS, predicted, reference):
                assert abs(ref-value) < 1e-12, (action, value, ref)
                if mode == "fixed" and d == 1:
                    assert abs(predict(q, blocks*angle, action) - value) < 1e-12
                cases += 1
    return cases


if __name__ == '__main__':
    print(check(), 'comparaciones con amplitudes verificadas')
    print('q=1, p=1/4, fase por bloque π/2, media de ocho pasos por intervalo')
    print('calendario    d       libre        eco    descarte  reinicio')
    for mode, d in [('fixed', 1), ('independent', 1), ('replay', 1),
                    ('independent', F(4, 5)), ('replay', F(4, 5))]:
        values = returns(1, d, F(1, 4), 1j, mode)
        print(f'{mode:12} {str(d):>3}', *(f'{float(v):10.6f}' for v in values))
