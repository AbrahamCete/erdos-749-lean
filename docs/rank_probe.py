"""Check the rank budget using exact rational arithmetic; Python standard library."""

from collections import Counter
from fractions import Fraction
from itertools import product


def rank(rows):
    basis = {}
    for row in rows:
        rem = list(map(Fraction, row))
        for i in range(len(row)):
            a = rem[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = [x/a for x in rem]
                break
            rem = [x-a*y for x, y in zip(rem, basis[i])]
    return len(basis)


def cut(F, j):
    coordinates = {divmod(x, 4**j) for x in F}
    a = Counter(q for q, _ in coordinates)
    b = Counter(r for _, r in coordinates)
    width = sum((Fraction(1, a[q]*b[r]) for q, r in coordinates), Fraction(0))
    k = rank([[int((q, r) in coordinates) for r in b] for q in a])
    assert width <= k
    assert len(F)**3 <= width * sum(x*x for x in a.values()) * sum(x*x for x in b.values())
    return width, k


def check(F, m, varied=False):
    reps = Counter(x+y for x, y in product(F, F))
    C = max(reps.values(), default=0)
    energy = sum(x*x for x in reps.values())
    e, r, ranks = Fraction(0), Fraction(0), []
    for j in range(m+1):
        P = [x for x in F if not varied or (x+j) % 3]
        w, k = cut(P, j)
        ranks.append(k)
        if P:
            e += len(P)**3/w
            r += Fraction(len(P)**3, k)
    assert r <= e <= 6 * 2**m * energy <= 6 * 2**m * C * len(F)**2
    return C, energy, ranks


def main():
    for mask in range(1 << 16):
        F = [i for i in range(16) if mask & (1 << i)]
        check(F, 2)
        check(F, 2, True)
    print("All 65536 subsets of [0,16), full and cut-dependent panels: pass")
    print("type m |F| cap energy cut-ranks")
    for p, m in ((7, 4), (13, 5), (31, 6), (83, 7)):
        sets = {
            "product": [sum(x*4**i for i, x in enumerate(t))
                        for t in product(range(2), repeat=m)],
            "quadratic": [2*p*x + x*x % p for x in range(p)],
        }
        for kind, F in sets.items():
            assert max(F) < 4**m
            C, energy, ranks = check(F, m)
            print(kind, m, len(F), C, energy, *ranks)


if __name__ == "__main__":
    main()
