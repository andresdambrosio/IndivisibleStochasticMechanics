"""Dos relojes. La predicción solo recibe registros. Los pasos quedan en el simulador."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import sqrt
from random import Random

from walk_clock import run


def predict(m, x, k):
    """B avanzó x marcas durante m marcas de A. Predecir el próximo incremento."""
    return F(k * x, m)


def radius(m, x, k):
    """Radio conservador de cobertura conjunta ≥ 7/8 para un horizonte prefijado."""
    if m <= 16:
        return float('inf')
    return 4 * (x/m + 0.5) * sqrt(k + k*k/m) / (1 - 4/sqrt(m))


def calibration_run(rng, p, b, m):
    # Un bloque de dos pasos. Primero actualizar ambos, luego leer el registro.
    x = 0
    for _ in range(m):
        while True:
            tick = rng.random() < p
            x += rng.random() < b
            if tick:
                break
    return x


def coefficients(p, b, ticks, limit):
    """Coeficientes de G(z)^ticks hasta limit, sin renormalizar la cola."""
    out = [F(1)] + [F(0)] * limit
    for _ in range(ticks):
        old, out = out, []
        for j, x in enumerate(old):
            rhs = p * (1-b) * x
            if j:
                rhs += b * (p * old[j-1] + (1-p) * out[-1])
            out.append(rhs / (1 - (1-p)*(1-b)))
    return out


def check_walk(p, b):
    """Comparar contra las ramas enteras del anillo a tiempos fijos."""
    n = 24
    fixed_a = list(run(2*n, 2*p, False))[1::2]
    fixed_b = list(run(2*n, 2*b, True))[1::2]
    assert fixed_a[0][3] == p and fixed_b[0][3] == b
    for k in (1, 2, 4):
        partial = [F(0)] * (n+1)
        previous = F(1)
        for a, other in zip(fixed_a, fixed_b):
            survival = sum(a[-1][:k])
            for j, mass in enumerate(other[-1]):
                partial[j] += (previous-survival) * mass
            previous = survival
        exact = coefficients(p, b, k, n)
        assert all(lo <= prob for lo, prob in zip(partial, exact))
        assert sum(partial) + previous == 1
        assert sum(exact) <= 1
        # El error total incluye los coeficientes omitidos por encima de n.
        for z in (F(0), F(1, 2), F(1)):
            h = 1-b+b*z
            pgf = (p*h/(1-(1-p)*h))**k
            assert 0 <= pgf - sum(x*z**j for j, x in enumerate(partial)) <= previous


def check_delay(p, r):
    """Convolución exacta de un intervalo rápido y el retardo adicional."""
    def wait(q, t):
        return q * (1-q)**(t-1)

    for t in range(1, 65):
        arrival = r/p * wait(p, t)
        arrival += (1-r/p)*sum(wait(p, s)*wait(r, t-s) for s in range(1, t))
        assert arrival == wait(r, t)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--calibracion', type=int, default=256)
    parser.add_argument('--marcas', type=int, default=64)
    parser.add_argument('--semilla', type=int, default=42)
    parser.add_argument('--observado', type=int, help='Incremento de B en la calibración')
    args = parser.parse_args()
    m, k = args.calibracion, args.marcas
    if min(m, k) < 1 or (args.observado is not None and args.observado < 0):
        parser.error('Se requieren ventanas positivas y conteos no negativos.')
    if args.observado is not None:
        print('Predicción de B:', predict(m, args.observado, k))
        print(f'Radio conservador: {radius(m, args.observado, k):.3f}')
        return
    for pa, pb in [(F(1, 4), F(1, 2)), (F(1, 2), F(1, 4)), (F(1, 3), F(0))]:
        check_walk(pa, pb)
    check_delay(F(1, 2), F(1, 4))
    check_delay(F(1, 3), F(1, 3))
    rng = Random(args.semilla)
    p, b = F(1, 4), F(1, 2)
    x = calibration_run(rng, float(p), float(b), m)
    estimate = predict(m, x, k)
    bound = radius(m, x, k)
    y = calibration_run(rng, float(p), float(b), k)
    print(f'Calibración: A={m}, B={x}, razón estimada={F(x,m)}')
    print(f'Prueba: A={k}, predicción B={estimate}, lectura B={y}, error={y-estimate}')
    fixed = k*b*(1-b)/p
    stopped = fixed + k*(1-p)*b*b/p**2
    mse = stopped*(1+F(k,m))
    print(f'Radio conservador: {bound:.3f}')
    print(f'Varianzas: plazo fijo={fixed}, al parar={stopped}')
    print(f'Error cuadrático medio con calibración={mse}, raíz={sqrt(mse):.3f}')
    print('Con demora acumulada, los 64 primeros coeficientes de la espera coinciden.')


if __name__ == '__main__':
    main()
