"""Exact finite checks for the dyadic Sidon construction, Python >=3.9.

A pair normalized by its smaller exponent is either (u,v), u <= v,
or (u,2**h*v) with h>0 and u,v odd. Collision after free doubling
is equivalent to equality of odd parts of the two normalized sums.
The gap cutoff in dyadic_sidon is proved in CUBES.md.
"""

from itertools import combinations_with_replacement
from cube_probe import next_prime, sidon


def oddpart(x):
    return x // (x & -x)


def dyadic_sidon(cores):
    assert len(cores) == len(set(cores)) and all(x > 0 and x % 2 for x in cores)
    bits = max(cores).bit_length()
    seen = set()
    for x, y in combinations_with_replacement(cores, 2):
        m = oddpart(x + y)
        if m in seen:
            return False
        seen.add(m)
    for h in range(1, 2 * bits + 2):
        for x in cores:
            for y in cores:
                m = x + (y << h)
                if m in seen:
                    return False
                seen.add(m)
    return True


def normalize(u, n):
    assert 1 <= u <= 2**n
    return u << (n + 1 - u.bit_length())


def main():
    assert not dyadic_sidon([1, 3])  # 1+3=2+2
    assert dyadic_sidon([1])
    cores = [1]
    primes = []
    p = 101
    for _ in range(5):
        while True:
            p = next_prime(p)
            test = cores + [p * x for x in cores]
            p += 2
            if dyadic_sidon(test):
                primes.append(p - 2)
                cores = test
                break
        print(f"Prime {primes[-1]}: {len(cores)} odd cores, "
              f"max bits {max(cores).bit_length()}, all dyadic multiples Sidon")
    # Use a sparse schedule so that all subsets of the five primes
    # are activated. At idle slots the only nonidentity map is doubling.
    levels = [{1}]
    sets = [{1}]
    current = 0
    for p in primes:
        jump = p.bit_length()
        for t in range(1, jump + 1):
            n = current + t
            s = sets[-1].copy()
            if t == jump:
                s.update(p * x for x in sets[current])
            sets.append(s)
            new = {normalize(x, n) for x in s}
            old = levels[-1]
            assert len(new) == len(s) and min(new) >= 2**n and max(new) < 2**(n+1)
            assert new <= {2*x for x in old} | ({p*x for x in old} if t == jump else set())
            levels.append(old | new)
        current += jump
        print(f"Shell {current}: {len(sets[-1])} points; prefix {len(levels[-1])}")
    assert sets[-1] == set(cores) and sidon(sorted(levels[-1]))
    print(f"All {current} transitions and all unordered sums of the final prefix checked")


if __name__ == "__main__":
    main()
