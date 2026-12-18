"""Exact finite checks for the monic-graph and translated-layer construction."""
from collections import Counter
from itertools import product
from math import comb
from random import Random


def graph(p, coeff):
    """x + p*f(x) where coeff are the low coefficients of a monic polynomial."""
    out = []
    for x in range(p):
        z = 1
        for c in reversed(coeff):
            z = (z * x + c) % p
        out.append(x + p * z)
    return out


def counts(a, b):
    return Counter(x + y for x in a for y in b)


def enumerate_graphs(p, k, old):
    m = len(old)
    assert k >= 4 and k % 2 == 0 and len(set(old)) == m
    assert min(old) >= 0 and max(old) < p**2
    assert 4 * p**2 * comb(m, k) < p**k
    count_bad, gross_energy, peak, min_support, n_good = 0, 0, 0, 2 * p**2, 0
    for coeff in product(range(p), repeat=k):
        s = graph(p, coeff)
        self_rep = counts(s, s)
        energy = sum(x**2 for x in self_rep.values())
        mixed = max(counts(old, s).values())
        gross_energy += energy
        count_bad += mixed >= k
        peak = max(peak, max(self_rep.values()))
        min_support = min(min_support, len(self_rep))
        n_good += mixed < k and energy <= 6 * p**2
    assert n_good and peak <= 2*k
    assert gross_energy <= 3 * p**(k+2)
    assert count_bad <= 2 * p**2 * comb(m, k)
    print(p, k, m, p**k, count_bad, 2*p*p*comb(m,k), n_good,
          gross_energy, 3*p**(k+2), peak, min_support)


def layers(p, coeff, length):
    """Greedy shifts; all tests count ordered representations."""
    k = len(coeff)
    s = graph(p, coeff)
    q = p**2
    support = set(counts(s, s))
    missing = set(range(q))
    assert 6*len(support) >= q
    packet = set()
    aggregate = 0
    for i in range(length):
        if missing:
            # Maximize the number of newly covered residues. All shifts
            # 2q+r-z are in [0,3q), without wraparound.
            shift_hist = Counter(2*q + r - z for r in missing for z in support)
            w, new = min(shift_hist.items(), key=lambda it: (-it[1], it[0]))
            assert new*3*q >= len(missing)*len(support)
            missing = {r for r in missing if 2*q+r-w not in support}
        else:
            w = 0
        aggregate += len(missing)
        for t in (0, w):
            packet.update((2+i)*q+t+x for x in s)
    assert aggregate <= 18*q
    eq = counts(packet, packet)
    end = (length+6)*q
    holes = sum(not eq[x] for x in range(end))
    peak = max(eq.values())
    assert holes <= 6*q+aggregate
    assert peak <= 64*k*length
    assert len(packet) <= 2*length*p
    print(p, k, length, len(support), len(packet), aggregate, peak, holes, end)


def main():
    print("p k |D| graphs bad bound good totalEnergy bound maxSelf minSupport")
    for p, k, m in [(5,4,4),(7,4,5),(11,4,6),(13,4,7),(17,4,7),(7,6,9)]:
        rng = Random(p*100+k)
        old = rng.sample(range(p**2), m)
        enumerate_graphs(p, k, old)
    print("p k layers |S+S| |packet| cumulativeResidual maxSelf holes endpoint")
    for p, k in [(7,4),(11,4),(17,6),(23,8),(31,10)]:
        rng = Random(p*100+k)
        layers(p, [rng.randrange(p) for _ in range(k)], 32)


if __name__ == "__main__":
    main()
