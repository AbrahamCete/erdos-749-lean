"""Exact finite checks of the reversed low digit and simultaneous lifting.

The demo index set is deliberately small. It tests the carry lemmas, not
the analytic threshold in the geometric schedule theorem. No dependencies.
"""

from itertools import product

from probe import counts, triples


def digit(p, row):
    return sorted({2*p*x + (a*x*x) % p + i*p
                   for a in row for x in range(p) for i in (0, 1)})


def inflate(top, low, modulus):
    return [modulus * j + a for j, a in product(top, low)]


def holes(c, bound):
    return c[:bound].count(0)


def test_lifts():
    print("p slopes |digit| max-self min-mod max-old max-lift max-old-lift")
    for p in (11, 13, 17, 19, 23, 31, 47, 71):
        L = 2*p*p
        rows = set(triples(p).values())
        metric = []
        D = [0, 1, 3, 5, 6, 9, 10, 11]
        old = list(range(2*p))
        top = counts(D, D, 24)
        for row in sorted(rows, key=sorted):
            low = digit(p, row)
            assert len(low) == 6*p-4 and low[-1] < L
            c = counts(low, low, 2*L)
            minimum = min(c[t] + c[t+L] for t in range(L))
            assert minimum >= 1 and max(c) <= 72
            cross = max(counts(old, low))
            assert cross <= 12
            Z = inflate(D, low, L)
            cc = counts(Z, Z, 24*L)
            assert max(cc) <= 144*max(top)
            mixed = max(counts(old, Z))
            assert mixed <= 24
            # Every carry is either zero or one; all missing index
            # values plus at most one boundary account for the holes.
            for k in range(1, 25):
                assert holes(cc, k*L) <= (holes(top, k)+1)*L
            metric.append((max(c), minimum, cross, max(cc), mixed))
        a, b, d, e, f = zip(*metric)
        print(p, len(rows), len(low), max(a), min(b), max(d), max(e), max(f))


def demo():
    p = 13
    L = 2*p*p
    low = digit(p, next(iter(triples(p).values())))
    top = [0, 1, 3, 5, 6, 9, 10, 11, 12, 14, 17, 23, 27, 38, 42, 43]
    full = inflate(top, low, L)
    peaks = (2*L, 6*L, 18*L, 54*L)
    P = [[x for x in full if x < n] for n in peaks]
    print("Nested demo: endpoint |prefix| covered cross-peaks-by-column")
    for n, F in zip(peaks, P):
        c = counts(F, F, n)
        bounds = [max(counts(F, G)) for G in P]
        assert max(bounds) <= 144*max(counts(top, top))
        print(n, len(F), n-holes(c, n), *bounds)


if __name__ == "__main__":
    test_lifts()
    demo()
