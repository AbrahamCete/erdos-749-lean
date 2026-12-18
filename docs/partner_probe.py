"""Small independent checks for the two short-pair envelope constructions.

All computations are exact integers. The toy scales deliberately use
smaller constants than the asymptotic proof. A failed scale would not
disprove the theorem. No random choices and no external dependencies.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def levels(a, b):
    return Counter(x + y for x in a for y in b)


def unordered(a):
    return Counter(x + y for x, y in combinations_with_replacement(a, 2))


def weight(z, count):
    return (1 + z) ** count - 1 - z * count


def select(host, g, u):
    r = u ** (2 * g)
    h = 2 * (r * u) ** 2
    z, y, k = 2 * u, 100 * u**2, 2 * g + 1
    current = set()
    max_fee, max_tax = 0, 0
    population = set(range(h, 2 * h)) - host
    for _ in range(r):
        mixed, own = levels(host, current), unordered(current)
        # Sparse updates: the quadratic/diagonal cost has baseline one
        # per touched target, and the mixed weight has zero first increment.
        fee, extra = Counter(), Counter()
        for n, m in mixed.items():
            for d in host:
                x = n - d
                if x in population:
                    fee[x] += z * ((1 + z) ** m - 1)
        for n, count in own.items():
            for e in current:
                if n - e in population:
                    extra[n - e] += (1 + y) ** count - 1
            if n % 2 == 0 and n // 2 in population:
                extra[n // 2] += (1 + y) ** count - 1
        tax = lambda x: 1 + len(current) + extra[x]
        eligible = [x for x in population if fee[x] < z ** (k + 1) and tax(x) < 100 * r]
        assert eligible
        # Choose a high-fee legal candidate so actual mixed collisions occur.
        x = max(eligible, key=lambda a: (fee[a], tax(a), -a))
        updated = current | {x}
        m2, q2 = levels(host, updated), unordered(updated)
        assert sum(weight(z, m) for m in m2.values()) == (
            sum(weight(z, m) for m in mixed.values()) + fee[x]
        )
        assert sum((1 + y) ** m - 1 for m in q2.values()) == (
            sum((1 + y) ** m - 1 for m in own.values()) + y * tax(x)
        )
        assert max(m2.values()) <= k and max(q2.values()) <= g
        max_fee, max_tax = max(max_fee, fee[x]), max(max_tax, tax(x))
        current = updated
        population.remove(x)
    assert current.isdisjoint(host)
    print(g, u, h, r, max(levels(host, current).values()), max(unordered(current).values()),
          max_fee, z ** (k + 1), max_tax, 100 * r)


def falling(t):
    return all(x + z < 2 * y for x, y, z in combinations(t, 3))


def allowed(t):
    # f(h) = 3 * (floor(log_2 h) + 2).
    gap = min(b - a for a, b in zip(t, t[1:]))
    f = 3 * (gap.bit_length() + 1)
    return len(t) <= f and max(t) < gap ** (f // len(t)) and falling(t)


def catalog(h):
    families = [
        t for size in range(2, h + 1)
        for t in combinations(range(h), size) if allowed(t)
    ]
    blocks, w = [], h + 1
    for t in families:
        blocks.append([3 * w + h - x for x in t])
        w *= 4
    # Pairwise mixed cap suffices, as successive three-way sum bands are disjoint.
    assert all(max(levels(b, c).values()) <= 2 for i, b in enumerate(blocks) for c in blocks[:i+1])
    points = [x for block in blocks for x in block]
    assert len(set(points)) == len(points)
    print("catalog width templates points max_template_length")
    print(h, len(families), len(points), max(map(len, families)))
    print("threshold global_short_pairs internal_short_pairs")
    for n in (2, 4, 8, h):
        total = sum(0 < abs(x - y) < n for x in points for y in points)
        internal = sum(0 < abs(x - y) < n for t in families for x in t for y in t)
        assert total == internal
        print(n, total, internal)
    # Exhaustively test all response subsets against all designated centres.
    masks = [(sum(1 << x for x in t), len(t)) for t in families]
    maxima = {}
    for b in range(1 << h):
        hits = max(((b & mask).bit_count() for mask, _ in masks), default=0)
        maxima[hits] = max(maxima.get(hits, 0), b.bit_count())
    print("max response size by exact maximum designated hit count:", sorted(maxima.items()))


if __name__ == "__main__":
    p = 43
    host = {2 * p * x + x**2 % p for x in range(p)}
    assert max(levels(host, host).values()) == 2
    print("g u width size mixed_max unordered_max max_fee strict_limit max_tax strict_limit")
    for g, u in ((1, 2), (1, 3), (1, 4), (2, 2), (2, 3)):
        select(host, g, u)
    catalog(16)
