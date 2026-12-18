"""Finite demonstration of Sidon multiplicative cubes; no dependencies.

The greedy search below is an illustration, not the proof of the existence
of infinitely many pairs or of the polynomial upper bound on their height.
"""
from itertools import combinations_with_replacement
from math import isqrt


def next_prime(n):
    n = max(3, n | 1)
    while any(n % p == 0 for p in range(3, isqrt(n) + 1, 2)):
        n += 2
    return n


def sidon(points):
    seen = set()
    for x, y in combinations_with_replacement(points, 2):
        if x + y in seen:
            return False
        seen.add(x + y)
    return True


def extend(points, p):
    while True:
        p = next_prime(p)
        test = points + [p * x for x in points]
        if sidon(test):
            return p, test
        p += 2


def main():
    all_products = [1]
    layers = [[1]]
    pairs = []
    start = 41
    for i in range(5):
        while True:
            p, left = extend(all_products, start)
            q, right = extend(left, p + 2)
            if (q - p) * (i + 2) ** 2 <= p:
                break
            start = 2 * q + 1
        pairs.append((p, q))
        start = q + 2
        all_products = right
        layers.append([u * x for x in layers[-1] for u in (p, q)])
        print(f"Pair {i}: ({p},{q}); {len(right)} products; "
              f"layer {len(layers[-1])} in [{min(layers[-1])},{max(layers[-1])}]")
    points = sorted(x for layer in layers for x in layer)
    assert len(set(points)) == len(points) and sidon(points) and sidon(all_products)
    active_steps = 0
    for j in range(1, max(points).bit_length()):
        old = {x for x in points if x < 2**j}
        new = {x for x in points if 2**j <= x < 2**(j + 1)}
        if not new:
            continue
        active_steps += 1
        assert any(new <= {a * x for a in pair for x in old} for pair in pairs)
    print(f"Sidon: {len(all_products)} full products and {len(points)} layered points; "
          f"dyadic reuse verified on {active_steps} nonempty steps")


if __name__ == "__main__":
    main()
