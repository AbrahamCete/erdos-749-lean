"""Cross-check variable-position digit templates including carries and free upper digits."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def cap(A, B):
    return max(Counter(x + y for x, y in product(A, B)).values(), default=0)


def alphabet(p):
    return [2*p*y + y*y % p for y in range(p)]


def slices(F, q, j, V):
    """One representative for each residue, then group by translated digit."""
    r = q**j
    reps = {x % (r*q): x for x in F}
    groups = defaultdict(list)
    for a, x in reps.items():
        for v in V:
            groups[a + r*v].append(x)
    assert sum(map(len, groups.values())) == len(reps) * len(V)
    assert len(groups) <= 2*q*len({x % r for x in F})
    return list(groups.values())


def probe(p, depth):
    rng = Random(p)
    q = 4*p*p
    V = alphabet(p)
    assert cap(V, V) == 2 and max(V) < q // 2
    assert min(y - x for x, y in combinations(V, 2)) >= p
    # Deliberately allow every upper lift, not just a translated copy of V.
    families = []
    for j in range(depth):
        r = q**j
        def template(c, b):
            return [b + r*(c-v) + r*q*rng.randrange(q**(depth-j-1)) for v in V]
        templates = [template(rng.randrange(max(V), q), rng.randrange(r))
                     for _ in range(75)]
        for T in templates:
            assert max(T) < q**depth and cap(T, T) == 2
            assert cap(range(p), [-x for x in T]) == 1
        families.append(templates)
    print("p", p, "radix", q, "depth", depth, "templates", sum(map(len, families)))
    for i, j in combinations(range(depth), 2):
        peak = max(cap(X, Y) for X, Y in product(families[i], families[j]))
        assert peak == 1
    same = max(cap(X, Y) for F in families for X, Y in combinations(F, 2))
    assert same == 2
    print("same-level mixed peak", same, "distinct-level mixed peak", peak)
    # Pigeonhole bound across every digit on a random set and a sparse product.
    for F in [rng.sample(range(q**depth), q**(depth//2)),
              [sum(a*q**i for i, a in enumerate(word))
               for word in product(V, repeat=depth)]]:
        counts = [len({x % q**j for x in F}) for j in range(depth+1)]
        sizes = [max(map(len, slices(F, q, j, V))) for j in range(depth)]
        assert all(counts[j+1]*p <= counts[j]*2*q*sizes[j] for j in range(depth))
        print("footprints", counts, "largest slices", sizes)


if __name__ == "__main__":
    for p in (3, 5, 7):
        probe(p, 3)
