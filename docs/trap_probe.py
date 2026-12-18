"""Exact finite versions of the reflected-pattern and address tests."""

from collections import Counter
from itertools import combinations
from math import comb


def falls(points):
    """For any fixed middle point, its nearest predecessor is the hardest."""
    return all(x + points[-1] < 2 * y for x, y in zip(points, points[1:-1]))


def longest(points):
    """Dynamic programming by last point, then first point of the pattern."""
    best = 0
    for j, z in enumerate(points):
        dp = [0] * j + [1]
        for i in reversed(range(j)):
            dp[i] = 1 + max(dp[t] for t in range(i + 1, j + 1)
                            if points[i] + z < 2 * points[t])
        best = max(best, max(dp))
    return best


def cap(X):
    return max(Counter(x + y for x in X for y in X).values(), default=0)


def test_wall(s=4):
    H = 1 << s
    # Normalize by translation. The empty pattern is immaterial.
    patterns = [T for j in range(1, s + 2) for T in combinations(range(H), j)
                if T[0] == 0 and falls(T)]
    W = len(patterns) + 1
    tags = [i + 2 * W * i * i for i in range(1, W)]
    assert cap(tags) <= 2
    D = {(2 * H + 1) * tag + H - x for tag, T in zip(tags, patterns) for x in T}
    peak = cap(D)
    assert peak <= 4

    # Store every actual mixed sum by the mask of responding positions.
    totals = {}
    for z in D:
        for i in range(H):
            totals[z + i] = totals.get(z + i, 0) | 1 << i
    # Every mixed fiber is a falling pattern; every such pattern occurs.
    masks = set(totals.values())
    assert all(falls([i for i in range(H) if mask >> i & 1]) for mask in masks)
    for T in patterns:
        assert any(sum(1 << x for x in T) & mask == sum(1 << x for x in T) for mask in masks)

    # Enumerate submasks instead of supersets: max_r |mask & r|.
    peaks = [0] * (1 << H)
    for mask in masks:
        peaks[mask] = mask.bit_count()
    for mask in range(1, 1 << H):
        for i in range(H):
            if mask >> i & 1:
                peaks[mask] = max(peaks[mask], peaks[mask ^ (1 << i)])
    extrema = {}
    for mask, k in enumerate(peaks):
        B = [i for i in range(H) if mask >> i & 1]
        assert k == longest(B)
        if k:
            assert len(B) <= sum(comb(s, i) for i in range(k))
        extrema[k] = max(extrema.get(k, 0), len(B))
    print("width", H, "normalized templates", len(patterns), "host size", len(D),
          "diameter", max(D) - min(D), "ordered cap", peak)
    print("all", len(peaks), "response masks: peak = longest falling pattern")
    print("max response size by peak:", sorted(extrema.items()))


def test_words(s=10):
    print("positions k length longest-falling ordered-cap")
    for k in range(4):
        B = sorted(4 * sum(16**i for i in T)
                   for j in range(k + 1) for T in combinations(range(s), j))
        assert len(B) == sum(comb(s, j) for j in range(k + 1))
        assert all((y - x).bit_length() % 4 in (2, 3) for x, y in combinations(B, 2))
        d, c = longest(B), cap(B)
        assert d == k + 1 and c <= 2**(2 * k)
        print(s, k, len(B), d, c)


if __name__ == "__main__":
    test_wall()
    test_words()
