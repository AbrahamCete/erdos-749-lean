"""Exact modular collision recursion tests; integers, no dependencies."""

from collections import Counter
from itertools import product


def cap(F):
    return max(Counter(x+y for x, y in product(F, F)).values(), default=0)


def verify_split(F, N, C, m):
    # At most one maximal representative in each residue, plus two
    # orientation-separated intersections for each positive difference.
    residues = len({x % m for x in F})
    excess = 0
    peak = 0
    for d in range(m, N, m):
        for j in (0, 1):
            B = {x for x in F if x+d in F and x//d % 2 == j}
            assert 2*cap(B) <= C
            excess += len(B)
            peak = max(peak, len(B))
    assert len(F) <= residues + excess
    assert excess <= 2*((N-1)//m)*peak


def test_translates():
    cases = 0
    bases = ({0, 1, 4}, {0, 2, 5}, {1, 3, 5})
    for B, T in product(bases, repeat=2):
        union = sorted({x+t for x in B for t in T})
        jumps = {u-v for u in T for v in T if u > v}
        for mask in range(1 << len(union)):
            F = {x for i, x in enumerate(union) if mask & (1 << i)}
            C = cap(F)
            extra = set()
            for d in jumps:
                for j in (0, 1):
                    H = {x for x in F if x+d in F and x//d % 2 == j}
                    assert 2*cap(H) <= C
                    extra.update(H)
            assert len(F - extra) <= len(B)
            cases += 1
    print(cases, "pruned translates in the small test families: pass")


def test():
    N = 14
    for mask in range(1 << N):
        F = {x for x in range(N) if mask & (1 << x)}
        C = cap(F)
        for m in range(1, N+1):
            verify_split(F, N, C, m)
    print("All 16384 subsets of [0,14), every modulus 1 through 14: pass")
    test_translates()
    print("k a b: excess exponent b(a+b)^k - 2a((a+b)^k-a^k)")
    for k in range(1, 10):
        a, b = 3**k+1, 2*3**k
        gap = b*(a+b)**k - 2*a*((a+b)**k - a**k)
        assert gap > 0 and 2*a > b
        print(k, a, b, gap)
    print("p max-Q cap |F| residues for Q=2,4,8,...,max-Q")
    for p in (13, 31, 61, 127):
        F = {2*p*x + x*x % p for x in range(p)}
        C = cap(F)
        powers = [2**j for j in range(1, (2*p*p-1).bit_length()+1)]
        for q in powers:
            verify_split(F, 2*p*p, C, q)
        print(p, powers[-1], C, len(F), *(len({x % q for x in F}) for q in powers))


if __name__ == "__main__":
    test()
