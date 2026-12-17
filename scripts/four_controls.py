"""Two classical signs and four interventions. Run with Python 3 for CSV."""
import cmath
import math
from itertools import product

SIGNS = (-1, 1)
ACTIONS = ("free", "echo", "dephase", "reset")


def predict(q, a, action):
    """Transfer weighted X,Y moments, then read X after the second kick."""
    c, s = math.cos(a), math.sin(a)
    result = 0
    for j in SIGNS:
        mass = x = y = 0
        for i in SIGNS:
            weight = (q if i == j else 1 - q) / 2
            u, v = {"free": (c, i*s), "echo": (c, -i*s),
                    "dephase": (0, 0), "reset": (1, 0)}[action]
            mass += weight
            x += weight * u
            y += weight * v
        result += (mass + c*x - j*s*y) / 2
    return result


def quantum(paths, angle, action):
    """Propagate complex kets. Keep unnormalized measurement outcomes separate."""
    h = 1 / math.sqrt(2)
    total = 0
    for (i, j), weight in paths.items():
        z = h * cmath.exp(1j * i * angle)
        outcomes = {"free": [(h, z)], "echo": [(z, h)],
                    "dephase": [(h, 0), (0, z)], "reset": [(h, h)]}[action]
        for x, y in outcomes:
            total += weight * abs(h * (x + y * cmath.exp(1j * j * angle)))**2
    return total


def main():
    print("q,alpha_radians,action,prediction,quantum,law")
    for persistence, angle in product((0, .1, .25, .5, .75, 1),
                                      (0, .3, math.pi/4, math.pi/2, 2.3, math.pi)):
        paths = {(i, i*k): w/2 for i in SIGNS
                 for k, w in [(1, persistence), (-1, 1-persistence)]}
        # Ideal calibration from paired sign records and a separate single kick.
        q = sum(w for (i, j), w in paths.items() if i == j)
        plus = abs((1 + cmath.exp(1j * angle)) / 2)**2
        a = math.acos(max(-1, min(1, 2*plus - 1)))
        s2 = math.sin(a)**2
        laws = (1-q*s2, 1-(1-q)*s2, .5, math.cos(a/2)**2)
        for action, law in zip(ACTIONS, laws):
            p = predict(q, a, action)
            ref = quantum(paths, angle, action)
            if max(abs(p-ref), abs(p-law)) > 1e-12:
                raise AssertionError((q, a, action, p, ref, law))
            print(f"{q},{a:.16g},{action},{p:.16g},{ref:.16g},{law:.16g}")


if __name__ == "__main__":
    main()
