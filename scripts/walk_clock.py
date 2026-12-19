"""Reloj de cuatro sitios. Medición binaria periódica, con aritmética exacta."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import comb, gcd

from integer_walk import paso, pesos

ZERO = (0, 0)
START = ((1, 0), ZERO, ZERO, ZERO)


def reduce_packet(state):
    """Dividir por un factor común preserva toda probabilidad condicional."""
    d = gcd(*(v for pair in state for v in pair))
    return tuple((a // d, b // d) for a, b in state)


def branches(state, reset):
    moved = paso(state)
    weights = pesos(moved)
    hit = F(weights[0], sum(weights))
    if hit:
        packet = (moved[0], ZERO, ZERO, ZERO)
        yield True, hit, START if reset else reduce_packet(packet)
    if hit < 1:
        yield False, 1 - hit, reduce_packet([ZERO] + moved[1:])


def run(steps, efficiency, reset, interval=1):
    """Propagar por separado el estado libre y todas las ramas del detector."""
    free = START
    joint = {(START, 0): F(1)}
    for t in range(1, steps + 1):
        free = paso(free)
        updated = defaultdict(F)
        clicks = first = F(0)
        for (state, count), prob in joint.items():
            outcomes = (branches(state, reset) if t % interval == 0 else
                        [(False, F(1), reduce_packet(paso(state)))])
            for hit, conditional, packet in outcomes:
                mass = prob * conditional
                if hit:
                    clicks += mass
                    if count == 0:
                        first += mass * efficiency
                    updated[packet, count + 1] += mass * efficiency
                    mass *= 1 - efficiency
                updated[packet, count] += mass
        joint = {key: p for key, p in updated.items() if p}
        hist = [F(0)] * (max(c for _, c in joint) + 1)
        for (_, count), p in joint.items():
            hist[count] += p
        yield t, F(pesos(free)[0], 2**t), clicks, first, hist


def check():
    for reset in (True, False):
        for eta in (F(0), F(1, 3), F(4, 5), F(1)):
            p = eta / 2
            for t, free, clicks, first, hist in run(32, eta, reset):
                n = t // 2
                assert free == [1, 0, F(1, 2), 0, 0, 0, F(1, 2), 0][t % 8]
                assert clicks == (0 if t % 2 else F(1, 2))
                assert first == (0 if t % 2 else p * (1-p)**(n-1))
                expected = [comb(n, j) * p**j * (1-p)**(n-j) for j in range(n+1)]
                assert hist + [0] * (n+1-len(hist)) == expected
                assert sum(hist) == 1
                assert sum((j-n*p)**2 * q for j, q in enumerate(hist)) == n*p*(1-p)

            for t, _, clicks, first, hist in run(32, eta, reset, 4):
                n = t // 8
                assert clicks == int(t % 8 == 0)
                assert first == (0 if t % 8 else eta * (1-eta)**(n-1))
                expected = [comb(n, j) * eta**j * (1-eta)**(n-j) for j in range(n+1)]
                assert hist + [0] * (n+1-len(hist)) == expected


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--intervalo', type=int, choices=(1, 4), default=1)
    parser.add_argument('--pasos', type=int, default=8)
    parser.add_argument('--eficiencia', type=F, default=F(1))
    parser.add_argument('--sin-reinicio', action='store_true')
    args = parser.parse_args()
    if args.pasos < 1 or not 0 <= args.eficiencia <= 1:
        parser.error('Se requieren pasos positivos y eficiencia entre 0 y 1.')
    check()
    print('paso   libre   clic   primera marca   sin marcas   media del contador')
    for t, free, clicks, first, hist in run(args.pasos, args.eficiencia, not args.sin_reinicio,
                                          args.intervalo):
        mean = sum(j * q for j, q in enumerate(hist))
        print(f'{t:4} {str(free):>7} {str(clicks):>6} {str(first):>15} '
              f'{str(hist[0]):>12} {str(mean):>20}')
    print('P(contador = j), desde j = 0:', ' '.join(map(str, hist)))
