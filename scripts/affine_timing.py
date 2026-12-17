"""III.6.4.D. Relojes afines, demoras dirigidas y enlaces indispensables."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import permutations, product


def distancias(n, enlaces):
    """Tiempos mínimos de una red dirigida con pesos enteros positivos."""
    d = {(i, i): 0 for i in range(n)}
    for (x, y), peso in enlaces.items():
        assert peso > 0
        d[x, y] = min(d.get((x, y), peso), peso)
    for z in range(n):
        for x, y in permutations(range(n), 2):
            if (x, z) in d and (z, y) in d:
                camino = d[x, z]+d[z, y]
                d[x, y] = min(d.get((x, y), camino), camino)
    return d


def pulsos(d, ritmos, desfases):
    """Enviar en dos instantes locales por par y leer las llegadas en destino."""
    datos = {}
    for (x, y), viaje in d.items():
        lecturas = []
        for s in (0, 1):
            salida = F(s)/ritmos[x]-desfases[x]
            lecturas.append(ritmos[y]*(salida+viaje+desfases[y]))
        datos[x, y] = tuple(lecturas)
    return datos


def llegada(datos, x, y, s):
    a, b = datos[x, y]
    return a+(b-a)*s


def inferir(datos):
    """Solo usa marcas locales. El reloj 0 fija la unidad."""
    sitios = sorted({x for x, _ in datos})
    relativos = [datos[0, y][1]-datos[0, y][0] for y in sitios]
    marcas = {(x, y): a/relativos[y] for (x, y), (a, _) in datos.items()}
    necesarios = set()
    for x, y in permutations(sitios, 2):
        directa = llegada(datos, x, y, 0)
        alternativas = [llegada(datos, z, y, llegada(datos, x, z, 0))
                        for z in sitios if z not in (x, y)]
        assert all(t >= directa for t in alternativas)
        if all(t > directa for t in alternativas):
            necesarios.add((x, y))
    return relativos, marcas, necesarios


def verificar(n, enlaces, ritmos, desfases):
    d = distancias(n, enlaces)
    datos = pulsos(d, ritmos, desfases)
    relativos, marcas, necesarios = inferir(datos)
    assert necesarios <= enlaces.keys()
    assert distancias(n, {e: enlaces[e] for e in necesarios}) == d
    for x in range(n):
        assert relativos[x] == ritmos[x]/ritmos[0]
        for y in range(n):
            assert marcas[x, y]+marcas[y, x] == ritmos[0]*(d[x, y]+d[y, x])
            for z in range(n):
                delta = marcas[x, z]+marcas[z, y]-marcas[x, y]
                assert delta == ritmos[0]*(d[x, z]+d[z, y]-d[x, y])
    return datos


def dos_relojes(n):
    return verificar(2, {(0, 1): n, (1, 0): 6-n}, [1, 2], [0, 3-n])


def tres_relojes(n, extra=False):
    # A → C → B → A. Se puede añadir el cable lento A → B.
    red = {(0, 2): 1, (2, 1): n-1, (1, 0): 6-n}
    if extra:
        red[0, 1] = n+1
    return verificar(3, red, [1, 2, F(3, 2)], [0, 3-n, 0])


def controles():
    fijo = dos_relojes(3)
    assert all(dos_relojes(n) == fijo for n in range(1, 6))
    for k in range(17):
        s = F(k, 4)
        # Con dos relojes de ritmo uno, las demoras dependen de la salida.
        for x, y, demora in [(0, 1, 6+s), (1, 0, 3-s/2)]:
            assert demora >= 1 and s+demora == llegada(fijo, x, y, s)
    referencia = tres_relojes(3)
    for n in range(2, 6):
        assert tres_relojes(n) == tres_relojes(n, True) == referencia
    total = 0
    # Todas las redes de tres sitios con cada enlace ausente o de peso 1 o 2.
    for pesos in product(range(3), repeat=6):
        red = {e: w for e, w in zip(permutations(range(3), 2), pesos) if w}
        if len(distancias(3, red)) == 9:
            verificar(3, red, [F(3, 2), F(5, 4), F(2, 3)], [-1, 4, F(7, 3)])
            total += 1
    return total


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--ida', type=int, choices=range(1, 6), default=2)
    parser.add_argument('--salida', type=F, default=F(2))
    args = parser.parse_args()
    print(f'Redes de tres sitios verificadas: {controles()}')
    n, s = args.ida, args.salida
    datos = dos_relojes(n)
    print(f'Ida {n}, vuelta {6-n}, desfase de B {3-n}, emisión local {s}')
    print(f'A → B llega a {llegada(datos, 0, 1, s)}, B → A llega a {llegada(datos, 1, 0, s)}')
    print('Experimento de tres estaciones')
    datos = tres_relojes(3)
    ritmos, _, enlaces = inferir(datos)
    print('Ritmos relativos', *ritmos)
    print('Enlaces indispensables', *(f'{"ABC"[x]}→{"ABC"[y]}' for x, y in sorted(enlaces)))
    for x, y, z in [(0, 1, 2), (0, 2, 1)]:
        directo = llegada(datos, x, y, s)
        relevo = llegada(datos, z, y, llegada(datos, x, z, s))
        print(f'{"ABC"[x]} → {"ABC"[y]}: mínimo {directo}, pasando por {"ABC"[z]} llega a {relevo}')
