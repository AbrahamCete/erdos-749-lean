"""Exact finite tests for Erdős 749. Python 3, no dependencies.

The counts use ordered pairs, not unordered pairs. All extents are exclusive.
No numerical experiment is used as a certificate by the Lean files.
"""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def slopes(p, m):
    return frozenset(((m + 1) % p, m * (m + 1) % p, 2 * m % p))


def triples(p):
    rows = {m: slopes(p, m) for m in range(1, p)
            if pow(m, (p - 1) // 2, p) == p - 1
            and min((m + 1) % p, (3 * m + 1) % p, (m + 3) % p)}
    assert rows and all(compatible(p, row) for row in rows.values())
    return rows


def compatible(p, row):
    return all(-a % p not in row for a in row)


def block(p, row, shift=lambda a, x: 0):
    return sorted({x + j * p + 2 * p * ((a * x*x + shift(a, x)) % p)
                   for a in row for x in range(p) for j in (0, 1)})


def counts(left, right, length=0):
    c = [0] * max(length, left[-1] + right[-1] + 1)
    for x in left:
        for y in right:
            c[x + y] += 1
    assert sum(c) == len(left) * len(right)
    return c


def min_prefix(c, first, last):
    """Minimum support fraction on [0,b), first <= b <= last; earliest tie."""
    occupied = first - c[:first].count(0)
    a, b = occupied, first
    for i in range(first + 1, last + 1):
        occupied += bool(c[i-1])
        if occupied * b < a * i:
            a, b = occupied, i
    return a, b


def show_slopes():
    print("SLOPES: p m-count min/max-first-covered (of 2p^2) "
          "max-single-r max-mixed-legal/forbidden")
    print("  s: distinct-compatible-unions best-full-covered/4p^2 "
          "max-r-among-these worst-nonempty-prefix min-positive")
    for p in (13, 17, 19, 23, 31, 47):
        rows = triples(p)
        atoms = {r: block(p, r) for r in set(rows.values())}
        M = 2 * p*p
        first_layer, peak = [], 0
        for atom in atoms.values():
            c = counts(atom, atom, 2*M)
            assert all(c[j] + c[j+M] for j in range(M))
            assert max(c) <= 72 and atom[:2] == [0, p]
            first_layer.append(M - c[:M].count(0))
            peak = max(peak, max(c))
        cross = [0, 0]
        for r, s in combinations(atoms, 2):
            idx = int(not compatible(p, r | s))
            v = max(counts(atoms[r], atoms[s]))
            assert idx or v <= 72
            cross[idx] = max(cross[idx], v)
        print(p, len(rows), f"{min(first_layer)}/{max(first_layer)}",
              peak, f"{cross[0]}/{cross[1]}")
        for k in range(1, 5):
            unions = {frozenset.union(*rs) for rs in combinations(rows.values(), k)}
            unions = {r for r in unions if compatible(p, r)}
            if not unions:
                print(f"  {k}: 0")
                continue
            best, peak, worst = 0, 0, (1, 1)
            for r in sorted(unions, key=sorted):
                B = block(p, r)
                assert B[:2] == [0, p]
                c = counts(B, B, 2*M)
                assert c[1:p] == [0]*(p-1)
                assert max(c) <= 8 * len(r)**2
                best = max(best, 2*M - c.count(0))
                peak = max(peak, max(c))
                a, b = min_prefix(c, 1, 2*M)
                if a * worst[1] < worst[0] * b:
                    worst = a, b
            print(f"  {k}: {len(unions)} {best}/{2*M} {peak} "
                  f"{worst[0]}/{worst[1]} {p}")


def show_cascade():
    print("CASCADE: p old-bound |B| |old| cross max-r "
          "worst-prefix-at-least-old-bound location")
    old, old_bound = list(range(5)), 5
    for p in (13, 173, 29947):
        assert p > 11 and all(p % j for j in range(2, isqrt(p)+1))
        assert old_bound <= 2*p
        new = block(p, next(iter(triples(p).values())))
        bound = 2*p*p
        # The large last step needs only the prefix: count everything below
        # 'stop' exactly, with no dense array of length 2*p*p for p=29947.
        stop = min(2*bound, 100*old_bound)
        F = sorted(set(old) | {x for x in new if x < stop})
        mixed = max(counts(old, [x for x in new if x < stop])[:stop])
        assert mixed <= 18
        c = counts(F, F, stop)[:stop]
        a, b = min_prefix(c, old_bound, stop)
        print(p, old_bound, len(new), len(old), mixed, max(c),
              str(Fraction(a, b)), b, "cutoff", stop)
        old, old_bound = sorted(set(old) | set(new)), bound


def show_neighbours():
    print("GEOMETRIC: p q max-new-self max-old-vs-new "
          "best-affine-shift best-quadratic-shift")
    for p, q in ((13, 29), (17, 37), (23, 47), (31, 67), (47, 97),
                 (101, 211), (211, 431)):
        old = block(p, next(iter(triples(p).values())))
        r = next(iter(triples(q).values()))
        new = block(q, r)
        peak = max(counts(old, new))
        best = [peak, peak]
        for t in range(1, min(12, q)):
            for mode in (0, 1):
                def shift(a, x):
                    return t*x + t*t + mode * t * a * x*x
                S = block(q, r, shift)
                assert max(counts(S, S)) <= 72
                best[mode] = min(best[mode], max(counts(old, S)))
        print(p, q, max(counts(new, new)), peak, *best)


def show_tables():
    # A two-plane ablation of a shifted table: here a single parabola per
    # plane, old under a fixed invertible map. Counts are in F_p^4.
    print("TABLES: p max-cross(no shift, linear, quadratic, cubic) "
          "max-self(across four shifts)")
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        old = [(u, (u*u+v) % p, v, (v*v+u) % p)
               for u, v in product(range(p), repeat=2)]
        peaks, self_peak = [], 0
        for e in range(4):
            new = [(x, x*x % p, y, (y*y + (x**e if e else 0)) % p)
                   for x, y in product(range(p), repeat=2)]
            for left in (old, new):
                c = [0] * p**4
                for a, b, d, f in left:
                    for x, z, y, w in new:
                        c[((a+x)%p) + p*(((b+z)%p) + p*(((d+y)%p) + p*((f+w)%p)))] += 1
                if left is old:
                    peaks.append(max(c))
                else:
                    self_peak = max(self_peak, max(c))
        assert self_peak <= 4
        print(p, *peaks, self_peak)


if __name__ == "__main__":
    show_slopes()
    show_cascade()
    show_neighbours()
    show_tables()
