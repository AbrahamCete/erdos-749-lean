"""Exact finite checks for the affine obstruction. Standard library only.

Line incidences are generated from pairs of distinct source points; lines
with fewer than two hits cannot improve on constant maps. Masks encode
the entire subset of a target that is covered by a single affine image.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def masks(source, target):
    """Enumerate all cover patterns induced by a real affine line."""
    if not source or not target:
        return {0}
    out = {0} | {1 << x for x in target}
    for y, z in combinations(source, 2):
        for x, w in permutations(target, 2):
            # The line through (y,x),(z,w) has common denominator z-y.
            m, d = w - x, z - y
            b = x * d - m * y
            hits = {(m * t + b) // d for t in source if (m * t + b) % d == 0}
            out.add(sum(1 << v for v in target if v in hits))
    return out


def costs(source, target):
    covers = masks(source, target)
    one = max(x.bit_count() for x in covers)
    two = max((x | y).bit_count() for x in covers for y in covers)
    return len(target) - one, len(target) - two


def sums(points):
    out = {}
    for x, y in product(points, repeat=2):
        out[x + y] = out.get(x + y, 0) + 1
    return out


def steep_test(n):
    # Test the small-height criterion for all lines defined by two
    # lattice hits. The full graph trace suffices by monotonicity.
    lines = set()
    for x, z in combinations(range(n), 2):
        for a, b in permutations(range(n), 2):
            m = Fraction(b - a, z - x)
            lines.add((m, a - m * x))
    probes = 0
    tight = (0, 1)
    for m, t in lines:
        out = {int(y) for x in range(n) if (y := m * x + t).denominator == 1 and 0 <= y < n}
        support = len(sums(out))
        height = max(abs(m.numerator), m.denominator)
        for h in range(1, height):
            bound = 2 * n // h + 1
            assert support <= bound
            if support * tight[1] > bound * tight[0]:
                tight = support, bound
            probes += 1
    print(f"Steep lines N={n}: {len(lines)} lines, {probes} valid cutoff tests, "
          f"largest support/bound={tight[0]}/{tight[1]}")


def peak_test(n):
    # Exhaust all Sidon sets in [0,n) of one prescribed size, as a
    # sanity check on exact real-line minimization (not an asymptotic test).
    histogram = {}
    for points in combinations(range(n), 6):
        if max(sums(points).values()) > 2:
            continue
        prev = tuple(x for x in points if x < n // 2)
        key = costs(prev, points)
        assert 0 <= key[1] <= key[0]
        assert key[0] <= len(points) - len(prev)
        histogram[key] = histogram.get(key, 0) + 1
    print(f"Six-point Sidon sets in [0,{n}): {sum(histogram.values())}")
    print("Histogram of optimal (one-line, two-line) misses:", sorted(histogram.items()))


def cancellation_test():
    # The huge prime factors cancel along some paths; testing height
    # before composition would incorrectly discard those paths.
    prime = [1009, 1013, 1019, 1021, 1031, 1033]
    menus = []
    for i, p in enumerate(prime):
        menus.append((Fraction(p), Fraction(2 * p), Fraction(-3 * p)))
        menus.append((Fraction(1, p), Fraction(1, prime[(i + 1) % len(prime)])))
    active = {Fraction(1)}
    for menu in menus:
        active = {x * y for x in active for y in menu}
    low = {m for m in active if max(abs(m.numerator), m.denominator) <= 2 ** 9}
    assert all(max(abs(m.numerator), m.denominator) > 2 ** 9 for u in menus for m in u)
    assert {1, 64, -243} <= low
    print(f"Cancellation: {prod(map(len, menus))} paths, {len(active)} slopes, "
          f"{len(low)} final heights <=512, no step of height <=512")


if __name__ == "__main__":
    steep_test(14)
    peak_test(24)
    cancellation_test()
