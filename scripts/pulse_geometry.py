"""III.6.4.C. Pulsos, distancias dirigidas y relojes con desfases enteros."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import permutations, product

# Los dos mapas indican destinos, en orden de emisor.
P = (1, 0, 3, 2, 5, 4)
REDES = {
    'A': (P, (2, 4, 5, 0, 1, 3)),
    'B': (P, (2, 4, 5, 0, 3, 1)),
    'C': ((1, 0, 5, 2, 3, 4), (2, 5, 0, 4, 1, 3)),
}


def propagar(red, origen, pasos):
    """Contar caminos distinguibles y propagar amplitudes en paralelo."""
    p, q = red
    sitios = range(len(p))
    cuentas = [int(i == origen) for i in sitios]
    u, v = cuentas[:], [0]*len(p)
    for t in range(pasos+1):
        masa = [a*a+b*b for a, b in zip(u, v)]
        assert sum(cuentas) == sum(masa) == 2**t
        assert all(c or not m for c, m in zip(cuentas, masa))
        yield cuentas, masa
        siguientes, a, b = ([0]*len(p) for _ in range(3))
        for i in sitios:
            siguientes[p[i]] += cuentas[i]
            siguientes[q[i]] += cuentas[i]
            a[p[i]] = u[i]+v[i]
            b[q[i]] = u[i]-v[i]
        cuentas, u, v = siguientes, a, b


def tiempos(red, relojes):
    """Primer soporte de la sonda registrada, en relojes locales."""
    n = len(relojes)
    tabla = [[None]*n for _ in range(n)]
    for x in range(n):
        for t, (cuentas, _) in enumerate(propagar(red, x, n-1)):
            for y, cuenta in enumerate(cuentas):
                if cuenta and tabla[x][y] is None:
                    tabla[x][y] = t + relojes[y] - relojes[x]
    return tabla


def reconstruir(tabla):
    """Solo recibe marcas de tiempo. Fija el origen del reloj 0 en cero."""
    n = len(tabla)
    if any(t is None for fila in tabla for t in fila):
        raise ValueError('Faltan llegadas entre estaciones.')
    # Bellman-Ford con una fuente auxiliar de coste cero a cada vértice.
    f = [0]*n
    restricciones = [(x, y, tabla[x][y]-1) for x in range(n) for y in range(n) if x != y]
    for _ in range(n-1):
        for x, y, peso in restricciones:
            f[y] = min(f[y], f[x]+peso)
    if any(f[y] > f[x]+peso for x, y, peso in restricciones):
        raise ValueError('Las marcas contienen un ciclo de coste negativo.')
    d = [[t+f[x]-f[y] for y, t in enumerate(fila)] for x, fila in enumerate(tabla)]
    enlaces = [{y for y, t in enumerate(fila) if t == 1} for fila in d]
    for x in range(n):
        if d[x] != distancias(enlaces, x):
            raise ValueError('Las distancias no corresponden a enlaces unitarios observables.')
    return [t-f[0] for t in f], d, enlaces


def distancias(enlaces, x):
    """Control independiente por búsqueda en anchura."""
    d = [None]*len(enlaces)
    d[x] = 0
    cola = [x]
    for i in cola:
        for j in enlaces[i]:
            if d[j] is None:
                d[j] = d[i]+1
                cola.append(j)
    return d


def comprobar(red, relojes):
    sitios = range(len(relojes))
    reales = [{p[i] for p in red}-{i} for i in sitios]
    tabla = tiempos(red, relojes)
    esperadas = [distancias(reales, i) for i in sitios]
    if any(None in fila for fila in esperadas):
        assert any(None in fila for fila in tabla)
        return
    f, d, enlaces = reconstruir(tabla)
    assert f == [t-relojes[0] for t in relojes]
    assert d == esperadas and enlaces == reales


def controles():
    for n in range(1, 5):
        for red in product(permutations(range(n)), repeat=2):
            comprobar(red, [(-1)**i*(i+5) for i in range(n)])
    a, b, c = (list(propagar(red, 0, 16)) for red in REDES.values())
    assert all(izq[0] == der[0] for izq, der in zip(a, b))
    assert a[:4] == b[:4] and (a[4][1][0], b[4][1][0]) == (1, 5)
    assert next(t for t, (v, _) in enumerate(c) if v[3]) == 3
    assert next(t for t, (_, v) in enumerate(c) if v[3]) == 4
    for nombre, otro, desfase in [('A', 2, 0), ('B', 3, -1)]:
        relojes = [0]*6
        relojes[otro] = desfase
        tabla = tiempos(REDES[nombre], relojes)
        assert (tabla[0][otro], tabla[otro][0]) == (1, 2)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--red', choices=REDES, default='A')
    parser.add_argument('--origen', type=int, choices=range(6), default=0)
    parser.add_argument('--pasos', type=int, default=4)
    parser.add_argument('--relojes', type=int, nargs=6, default=[0, 3, -2, 5, 1, -4])
    args = parser.parse_args()
    if args.pasos < 0:
        parser.error("La cantidad de pasos debe ser no negativa.")
    controles()
    red = REDES[args.red]
    comprobar(red, args.relojes)
    tabla = tiempos(red, args.relojes)
    f, d, enlaces = reconstruir(tabla)
    print('Desfases respecto del reloj 0', f)
    print('Sitio     Marcas locales                Distancias              Destinos')
    for i in range(6):
        print(i, str(tabla[i]).rjust(26), str(d[i]).rjust(23), sorted(enlaces[i]))
    for t, (cuentas, masa) in enumerate(propagar(red, args.origen, args.pasos)):
        for modo, valores in [('registro', cuentas), ('coherente', masa)]:
            print(f't={t:2} {modo:10}', *(str(Fraction(v, 2**t)).rjust(6) for v in valores))
