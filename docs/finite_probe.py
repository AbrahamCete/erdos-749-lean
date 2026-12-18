"""Exact integer tables for FiniteTest.test; only small horizons are tested."""

from itertools import product


def frontier(k, cap, length):
    """Count all passing binary prefixes, reusing the ordered convolution."""
    counts = [0] * (length + 1)
    ways = [0] * (2 * length + 1)
    chosen = []

    def step(n, holes):
        counts[n] += 1
        if n == length:
            return

        def extend():
            # No choice above n can affect any of the checked entries.
            missing = holes + (ways[n] == 0)
            if ways[n] <= cap and k * missing <= n + 1:
                step(n + 1, missing)

        extend()
        for x in chosen:
            ways[n + x] += 2
        ways[2 * n] += 1
        chosen.append(n)
        extend()
        last = chosen.pop()
        assert last == n
        ways[2 * n] -= 1
        for x in chosen:
            ways[n + x] -= 2

    step(0, 0)
    assert not chosen and not any(ways)
    return counts


def direct(k, cap, n):
    """Reference: recompute each whole convolution from scratch."""
    count = 0
    for word in product((0, 1), repeat=n):
        ways = [sum(word[x] * word[s - x] for x in range(s + 1))
                for s in range(n)]
        count += all(w <= cap and k * ways[:s + 1].count(0) <= s + 1
                     for s, w in enumerate(ways))
    return count


def main():
    for k in (1, 2, 3, 5, 12):
        for cap in range(6):
            assert frontier(k, cap, 10) == [direct(k, cap, n) for n in range(11)]
    print("330 independent prefix counts matched (including k=1 and cap=0).")
    horizon = 24
    print("k cap first-empty-or->24  passing masks at N=8,16,24")
    for k in (2, 4, 8, 12, 24):
        for cap in range(1, 8):
            c = frontier(k, cap, horizon)
            first = str(c.index(0)) if 0 in c else ">24"
            print(f"{k:2} {cap:2} {first:>8}  {c[8]:6} {c[16]:7} {c[24]:8}")


if __name__ == "__main__":
    main()
