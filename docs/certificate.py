"""Independent rational checks of the fourth-moment certificate.

No floating-point arithmetic, generated proof data, or third-party imports.
The Lean proof uses a polynomial identity, not this interpolation script.
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial


def coeff(x, y):
    return [13, -2*x + 10*y, -2*y*y - 6*x*y, 4*x*y*y]


def coll(x, y, u, v):
    m = Q(x + y + u + v, 2)
    return sum(a*b*factorial(i+j) / m**(i+j+1)
               for i, a in enumerate(coeff(x, y))
               for j, b in enumerate(coeff(u, v)))


def sym(x, v, u, y):
    return sum(coll(a, b, d, c)
               for a, c in ((x, v), (v, x))
               for d, b in ((u, y), (y, u))) / 4


def exact(A):
    r = [sum(n-x in A for x in A) for n in range(2*max(A)+1)]
    e = sum(coll(x, y, u, v) for x, y, u in product(A, repeat=3)
            for v in [u + y - x] if v in A)
    assert e == 315*sum(Q(k*k, n) for n, k in enumerate(r) if n)
    print("sample", len(A), max(r), e)


if __name__ == "__main__":
    # The normalized discrepancy polynomial has total degree at most six.
    for h, x, y in product(range(-3, 4), repeat=3):
        v, u = 1+h-x, 1-h-y
        g, m = x*v, u*y
        rhs = 315 - 2*h*((120*h*h+186)*(g-m) + 1440*g*h*m
                         - 324*h*(g+m) - 12*h**3 + 85*h)
        assert sym(x, v, u, y) == rhs
    p = sum(Q(a*factorial(2*i), 4**i*factorial(i))
            for i, a in enumerate(coeff(1, 1)))
    assert p == Q(37, 2)
    kappa = p*p / 315
    print("343 interpolation checks; diagonal", p, "gain", kappa)
    for g in (2, 3):
        c = (2*g+2-kappa)**2 / (16*g)
        print("ordered cap", 2*g+1, "bound", c, "holes", 1-c)
    for A in ({1}, {1, 2, 4, 5, 6}, {1, 2, 3, 5, 8, 13, 21, 34},
              set(range(1, 15)), {a*a+1 for a in range(14)}):
        exact(A)
