"""Direct checks of the independent-digit mass test (exact rationals)."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from rank_probe import cut


def test(F, q, t):
    n = len(F)
    assert n and max(F) < q**t
    C = max(Counter(x+y for x, y in product(F, F)).values())
    w = []
    m = {x: Fraction(1) for x in F}
    max_atom = 0
    for i in range(t):
        digit = {x: x//q**i % q for x in F}
        p = Counter(digit.values())
        max_atom = max(max_atom, Fraction(max(p.values()), n))
        a = Counter(x % q**i for x in F)
        b = Counter(x % q**(i+1) for x in F)
        mean = sum(Fraction(b[x % q**(i+1)], a[x % q**i]*p[digit[x]]) for x in F)
        # q is a power of 4 for this probe.
        eff, r = cut(F, (q.bit_length()-1)*i//2)
        assert mean <= eff <= r
        w.append(eff)
        for x in F:
            m[x] *= Fraction(p[digit[x]], n)
    density = sum(m.values())
    assert density * prod(w) >= 1
    assert (max_atom*n)**2 <= 4*C*q**(t-1)
    if C < 2**t:
        assert (density/2)**(2**(t-1)) < max_atom
        assert n*n <= 4*C*q**(t-1) * (2*prod(w))**(2**t)
    return C, density, max_atom, prod(w)


def main():
    for mask in range(1, 1 << 16):
        F = [x for x in range(16) if mask & (1 << x)]
        test(F, 4, 2)
    print("All 65535 nonempty subsets of [0,16): pass")
    print("q t |F| cap product-mass max-atom effective-product")
    for q, t, p in ((4, 3, 5), (4, 4, 11), (16, 3, 43), (16, 4, 181)):
        # Nontrivial digit fibers; additive square graphs have cap 2.
        F = [2*p*x + x*x % p for x in range(p)]
        print(q, t, len(F), *test(F, q, t))
        G = sorted(set(F) | {x+1 for x in F})
        print(q, t, len(G), *test(G, q, t))


if __name__ == "__main__":
    main()
