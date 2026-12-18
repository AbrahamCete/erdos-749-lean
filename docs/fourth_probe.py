"""Independent finite sanity checks for reflection peeling and a three-hit test.

Python >=3.10, standard library. The tiny cyclic alphabet in the second test
uses congruence in place of exact marked-sum equality. The same proof works
because this particular alphabet is Sidon already modulo 13.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt
from random import Random


def convolution(a, b):
    return Counter(x + y for x in a for y in b)


def maximum(a, b):
    return max(convolution(a, b).values(), default=0)


def warehouse(blocks, width):
    size = len(blocks) + 1
    centers = [(2 * width + 1) * (i + 2 * size * i**2) + width for i in range(1, size)]
    points = {z - x for z, block in zip(centers, blocks) for x in block}
    assert len(points) == sum(map(len, blocks))
    return points, centers


def peel(seed, host, cap, k):
    assert cap * len(seed) <= k * (k + 1)
    active, pivot = set(seed), max(seed)
    removed = []
    while active:
        count = convolution(host, active)
        n = max(count, key=count.get)
        if count[n] <= k:
            break
        part = {x for x in active if n - x in host}
        assert len(part) == count[n]
        active -= part
        removed.append({pivot - x for x in part})
        assert maximum(host, removed[-1]) <= cap
    reflected = set().union(*removed)
    assert maximum(host, active) <= k
    assert maximum(host, reflected) <= len(removed) * cap <= k
    answer = active if len(active) >= len(reflected) else reflected
    assert 2 * len(answer) >= len(seed)
    assert maximum(answer, answer) <= 2
    assert maximum(host, answer) <= k
    return len(removed), len(active) < len(reflected), maximum(host, answer)


def upper():
    rng = Random(749)
    print("reflection peeling: p trials k max_rounds flips max_mixed")
    for p in (11, 23, 47, 97, 193):
        v = [2 * p * x + x**2 % p for x in range(p)]
        k = isqrt(4 * p)
        k += k * (k + 1) < 4 * p
        assert maximum(v, v) == 2
        data = []
        for j in range(24):
            rng.shuffle(v)
            step = 1 + j * p // 23
            blocks = [v[i : i + step] for i in range(0, p, step)]
            host, _ = warehouse(blocks, 2 * p**2)
            assert maximum(host, host) <= 4
            data.append(peel(v, host, 4, k))
        print(p, len(data), k, max(a for a, _, _ in data), sum(b for _, b, _ in data),
              max(c for _, _, c in data))


def response_counts(width, size, lines, centers, host):
    acceptable, avoided, sidon = 0, 0, 0
    for b in combinations(range(width), size):
        # Ordered cap <= 3 iff all strictly off-diagonal unordered sums are distinct.
        off = {x + y for x, y in combinations(b, 2)}
        if len(off) < comb(size, 2):
            continue
        acceptable += 1
        sidon += not any(2 * x in off for x in b)
        witness = next((z for u, z in zip(lines, centers) if u.issubset(b)), None)
        if witness is None:
            avoided += 1
        else:
            assert sum(witness - x in host for x in b) >= 3
    return comb(width, size), acceptable, sidon, avoided


def lower():
    q, levels, v = 13, 2, (0, 1, 3, 9)
    width = q * levels
    assert max(Counter((a + b) % q for a in v for b in v).values()) == 2
    lines = sorted(
        {tuple(sorted((z - x) % q + q * y for x, y in zip(letters, high)))
         for z in range(q) for letters in combinations(v, 3)
         for high in product(range(levels), repeat=3)}
    )
    blocks = [frozenset(u) for u in lines]
    cross = max(maximum(u, w) for i, u in enumerate(blocks) for w in blocks[:i + 1])
    host, centers = warehouse(blocks, width)
    cap = maximum(host, host)
    assert cross == 2 and cap == 4
    print("three-hit catalog: width shapes max_cross points self_cap")
    print(width, len(blocks), cross, len(host), cap)
    print("size all ordered_cap_3 sidon_cap_2 avoiding_all_designated_hits_among_cap_3")
    for size in (5, 6, 7):
        row = response_counts(width, size, blocks, centers, host)
        print(size, *row)
        if size == 7:
            assert row[2] > 0 and row[3] == 0


if __name__ == "__main__":
    upper()
    lower()
