"""III.6.4.B. Dos fuentes, una lectura central y las 64 probabilidades exactas."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product

from integer_bell import PAIRS, columnas, fuente
from walk_source import simular

SALIDAS = tuple(product((0, 1), repeat=4))


def preparar():
    estado, _, _ = list(simular(3, 3))[-1]
    # Peso total 2 del pulso duplicado y 8 de la caminata.
    pares = [(1, 0), (1, 0)] + estado
    assert [p*p+q*q for p, q in pares] == [1, 1, 2, 5, 1]
    return [fuente(p, q) for p, q in pares]


def filas(bloques, x, a):
    return [(columnas(m) if x else m)[a] for m in bloques]


def momentos(filas):
    return (sum(u*u+v*v for u, v in filas), sum(u*u-v*v for u, v in filas),
            sum(2*u*v for u, v in filas))


def red(invertir=False):
    bloques = preparar()
    tabla = {}
    for x, z in PAIRS:
        pesos = [[0]*5 for _ in bloques]
        for a, b, d, c in SALIDAS:
            izquierda = filas(bloques, x, a)
            derecha = filas(bloques, z, c)
            total = 0
            for l, (u, v) in enumerate(izquierda):
                for r, fila in enumerate(derecha):
                    valor = (u*fila[b] + (-1)**(d+invertir)*v*fila[1-b])**2
                    pesos[l][r] += valor
                    total += valor
            t, h, k = momentos(izquierda)
            tt, hh, kk = momentos(derecha)
            assert 2*total == t*tt + (-1)**b*h*hh + (-1)**(d+invertir)*k*kk
            tabla[x, z, a, b, d, c] = F(total, 800*2**(x+z))
        for l, p in enumerate((1, 1, 2, 5, 1)):
            for r, q in enumerate((1, 1, 2, 5, 1)):
                assert F(pesos[l][r], 800*2**(x+z)) == F(p, 10)*F(q, 10)
    return tabla


def prueba(tabla):
    i = j = F(0)
    for x, z in PAIRS:
        for a, c in PAIRS:
            assert sum(tabla[x, z, a, b, d, c] for b, d in PAIRS) == F(1, 4)
        for b, d in PAIRS:
            for u in (0, 1):
                assert sum(tabla[x, z, u, b, d, c] for c in (0, 1)) == F(1, 8)
                assert sum(tabla[x, z, a, b, d, u] for a in (0, 1)) == F(1, 8)
        for a, b, d, c in SALIDAS:
            p = tabla[x, z, a, b, d, c]
            assert p >= 0
            i += (-1)**(a+b+c)*p/4
            j += (-1)**(a+d+c+x+z)*p/4
    return i, j


def clasica(q, w):
    """q es la probabilidad de modos iguales. Con q=1/2 son independientes."""
    assert 0 <= q <= 1 and 0 <= w <= 1
    tabla = dict.fromkeys(product((0, 1), repeat=6), F(0))
    for s, u, t, v in SALIDAS:
        peso = (q if s == t else 1-q)/8
        for x, z in PAIRS:
            a, c = u ^ (x*s), v ^ (z*t)
            for b, d in PAIRS:
                sesgo = w*(-1)**(u+v+(b, d)[s]) if s == t else F(0)
                tabla[x, z, a, b, d, c] += peso*(1+sesgo)/4
    return tabla


def ruido(tabla, r):
    salida = {}
    for clave, p in tabla.items():
        x, z, a, _, _, c = clave
        extremos = sum(tabla[x, z, a, b, d, c] for b, d in PAIRS)
        salida[clave] = (1-r)*p + r*extremos/4
    v = (1-r)*F(9, 25)
    assert prueba(salida) == (v, v)
    assert salida == clasica(F(1), 2*v)
    if r >= F(11, 36):
        assert salida == clasica(F(1, 2), 4*v)
    else:
        assert 4*v > 1
    return salida


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--ruido', type=F, default=F(0))
    parser.add_argument('--tabla', action='store_true')
    args = parser.parse_args()
    if not 0 <= args.ruido <= 1:
        parser.error('La probabilidad de reemplazo debe estar entre 0 y 1.')
    original, cambio = red(), red(True)
    assert prueba(cambio) == (F(9, 25), -F(9, 25))
    assert original[(0,)*6] == F(43, 400) and cambio[(0,)*6] == F(1, 16)
    for k in range(37):
        ruido(original, F(k, 36))
    datos = ruido(original, args.ruido)
    i, j = prueba(datos)
    print(f'Reemplazo = {args.ruido}   I = {i}   J = {j}   Test al cuadrado = {4*i}')
    print('Modelo con causa común verificado para las 64 probabilidades.')
    print('Modelo bilocal verificado.' if 4*i <= 1 else 'Se supera la cota bilocal.')
    if args.tabla:
        print('x z a b0 b1 c    P')
        for clave, p in datos.items():
            print(*clave, '  ', p)
