"""Pruebas finitas de la propuesta. Python 3, solo biblioteca estándar."""
from fractions import Fraction as F
from collections import Counter

def paso(p, q, c, s):
    z, y = 2*p-1, 2*q-1
    assert c*c+s*s == 1 and z*z+y*y <= 1
    return (1+c*z+s*y)/2, (1-s*z+c*y)/2

def prueba_qubit():
    inicial = F(1), F(1, 2)
    a = paso(*inicial, 0, 1)
    b = paso(*inicial, 0, -1)
    assert a == (F(1, 2), 0) and b == (F(1, 2), 1)
    assert paso(*a, 0, 1)[0] == 0 and paso(*b, 0, 1)[0] == 1
    for p, q in (a, b):
        assert paso(p, F(1, 2), 0, 1)[0] == F(1, 2)
    p, q = inicial
    c, s = F(3, 5), F(4, 5)
    x, y = 1, 0
    for k in range(101):
        assert (2*p-1)**2+(2*q-1)**2 == 1
        # Independientemente, el numerador de cos(kθ) satisface
        # A(k+2) = 6 A(k+1) - 25 A(k) y A(0)=1, A(1)=3.
        if k == 0:
            u, v = 1, 3
        assert 2*p-1 == F(u, 5**k)
        assert p.denominator == 5**k
        assert (x, y) == ((2*p-1)*5**k, (2*q-1)*5**k)
        assert max(abs(x), abs(y), 5**k).bit_length() <= 3*k+1
        x, y = 3*x+4*y, -4*x+3*y
        u, v = v, 6*v-25*u
        p, q = paso(p, q, c, s)
    print("Qubit. Dos protocolos, el registro descartado y 101 pasos racionales verificados.")

def soporte(x):
    # Verificación de referencia, independiente del modelo de dos probabilidades.
    # Tras la capa Hadamard, el signo es (-1)^(x·j).
    # Para una raíz primitiva w de orden 256, el polinomio mínimo es X^128+1.
    # Reducir cada suma de fases módulo ese polinomio decide si se anula.
    finales = set()
    intermedia = Counter()
    for j in range(256):
        intermedia[j, pow(2, j, 15), 0] += F(1, 256)
    for k in range(256):
        coef = Counter()
        for j in range(256):
            t, i = divmod((j*k) % 256, 128)
            signo = (-1)**(bin(x & j).count('1') + t)
            coef[pow(2, j, 15), i] += signo
        if any(coef.values()):
            finales.add(k)
    return intermedia, finales

if __name__ == "__main__":
    prueba_qubit()
    antes0, despues0 = soporte(0)
    antes1, despues1 = soporte(128)
    assert antes0 == antes1 and sum(antes0.values()) == 1
    assert despues0 == {0, 64, 128, 192}
    assert despues1 == set(range(1,256,2))
    assert despues0.isdisjoint(despues1)
    print("Fourier. Misma ley intermedia. Soportes finales disjuntos, múltiplos de 64 e impares.")
