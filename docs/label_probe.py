"""Finite checks for the sharp four-way carry loss and two colored positions."""

from itertools import product

from lift_probe import digit
from probe import triples


def max_palette(values, q, scale):
    pairs = {}
    letters = {x: x // scale % q for x in values}
    for x, y in product(values, repeat=2):
        a, b = letters[x], letters[y]
        if a != b:
            pairs.setdefault(x - y, set()).add((a, b))
    return max(map(len, pairs.values()), default=0)


def saturation():
    digits = [0, 1, 4, 6]
    assert max_palette(digits, 7, 1) == 1
    V = {x + 7*y + 49*z for x, y, z in product(digits, repeat=3)}
    gap = 8
    witnesses = [(56, 48), (336, 328), (50, 42), (302, 294)]
    assert all(x in V and y in V and x - y == gap for x, y in witnesses)
    labels = sorted({(x // 7 % 7, y // 7 % 7) for x, y in witnesses})
    assert len(labels) == max_palette(V, 7, 7) == 4
    print("base 7 alphabet", digits, "gap", gap, "middle pairs", labels)


def six_colors(p):
    row = next(iter(triples(p).values()))
    pieces = [[2*p*x + (a*x*x) % p + i*p for x in range(p)]
              for a, i in product(row, (0, 1))]
    assert len(pieces) == 6 and sorted(set().union(*pieces)) == digit(p, row)
    assert all(max_palette(X, 2*p*p, 1) == 1 for X in pieces)
    return pieces


def colored(p, t):
    q, r = 2*p*p, 2*t*t
    maxima = []
    for A, B in product(six_colors(p), six_colors(t)):
        V = [x + q*y for x, y in product(A, B)]
        maxima.append((max_palette(V, q, 1), max_palette(V, r, q)))
    assert all(a <= 4 and b <= 4 for a, b in maxima)
    print("primes", (p, t), "color pairs", len(maxima),
          "max palettes by position", tuple(map(max, zip(*maxima))))


if __name__ == "__main__":
    saturation()
    colored(11, 13)
