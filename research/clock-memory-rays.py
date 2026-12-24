"""Check the eight-state construction for section 3 of the working note."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from clock_memory import packet, read, paso, pesos

rays = ((1, 0), (0, 1), (1, 1), (1, -1))
states = set(product((0, 2), rays))
reachable = set()
for j, ray in states:
    s = packet(j, ray)
    a, b = ray
    assert read(s, 0)[j] == 1
    xy = (F(a*a, a*a+b*b), read(s, 1)[j+1])
    assert xy == [(1, F(1, 2)), (0, F(1, 2)), (F(1, 2), 1), (F(1, 2), 0)][rays.index(ray)]
    v = paso(paso(s))
    for k in (0, 2):
        assert F(pesos(v)[k], sum(pesos(v))) == F(1, 2)
        x, y = v[k]
        assert (x, y) == ((a-b, a+b) if k == j else (a+b, b-a))
        match = [r for r in rays if x*r[1] == y*r[0]]
        assert len(match) == 1
        outputs = {(k, match[0])} | {(k, rays[i]) for i in (0, 1) if v[k][i]}
        assert outputs <= states
        if ray == (1, 0):
            reachable |= outputs
assert reachable == states
print("8 states reachable, 16 site branches closed, 8 terminal response pairs verified")
