"""Finite hostile-history checks for the mixed convolution (standard library).

The exhaustive examples use small dense masks to illustrate the quantifier
order. They test the finite inequalities separately from the asymptotics.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def cap(a):
    return max(Counter(x + y for x in a for y in a).values(), default=0)


def packed(a):
    return sum(1 << x for x in a)


def sample(M, k, s, B):
    """Every relevant mask choice, with Q=2 and the zero unused removed."""
    count = 0
    worst = Fraction(0)
    for F in combinations(range(M), k*s):
        if cap(F) > B:
            continue
        count += 1
        blocks = [F[s*i:s*(i+1)] for i in range(k)]
        events = [packed(i*(2*M-1) + n - x - 1 for i, x in enumerate(w))
                  for n in range(M, 2*M) for w in product(*blocks)]
        N = 1 << (k*(2*M - 1))
        failure = sum(not any((a & e) == e for e in events) for a in range(N))
        mu = Fraction(len(events), 2**k)
        delta = sum(Fraction(1, 2**(e | f).bit_count())
                    for e in events for f in events if e & f)
        budget = k**3*2 + B*(1 + Fraction(k*2, s))**k
        assert M*delta <= budget*mu**2
        # A rational consequence of exp(-x) <= 1/(1+x).
        assert failure*(1 + mu**2/(4*delta)) <= N
        worst = max(worst, Fraction(failure, N))
    print(f"Q=2 M={M} k={k} s={s} B={B}: {count} responses, {N} masks, max no-hit={worst}")


def hostile(M, m, B, k, size, trials):
    """Sample D first. For each chosen D, allow the best possible F."""
    candidates = [packed(f) for f in combinations(range(M), m) if cap(f) <= B]
    assert candidates
    rng = Random(M*B*m + size)
    best = None
    for _ in range(trials):
        d = tuple(sorted(rng.sample(range(1, 2*M), size)))
        if best and cap(d) >= best[0]:
            continue
        masks = [packed(n - x for x in d if 0 <= n-x < M)
                 for n in range(M, 2*M)]
        if all(any((f & mask).bit_count() >= k for mask in masks) for f in candidates):
            best = (cap(d), d, masks)
    if not best:
        print("not found", M, m, B, k, size, len(candidates))
        return
    c, d, masks = best
    hist = Counter(max((f & mask).bit_count() for mask in masks) for f in candidates)
    assert min(hist) >= k
    print(f"M={M} |F|={m} cap(F)<={B} D={d} cap(D)={c} mixed-hist={sorted(hist.items())}")


def large():
    """Earlier, less conservative trial parameters for the finite test."""
    for k in (8, 10, 16, 32, 128):
        p = k**(20*k)
        M = p*p
        Q = k**3*p
        s = p//k**12
        b = 16*k
        B = k**4
        m = M.bit_length()
        A = k**3*Q + B*(1+k*Q//s)**k
        assert k*Q % s == 0
        assert 4*A*(m*k*s + 2) <= M
        assert 16*M*(2*M*k*k)**b <= Q**(2*b)
        assert 8*M*k//Q == 8*p//k**2
        print(f"k={k} log2(M) floor={m-1} slack floor={M//(4*A*(m*k*s+2))}")
    for k in (2, 4, 8, 24):
        t = 2**(6*k+32)
        M = t**(8*k)
        Q = t**(4*k+1)
        s = t**(4*k-2)
        b = 8*k
        A = k**3*Q + k**4*(1+k*Q//s)**k
        assert 4*A*(M.bit_length()*k*s+2) <= M
        assert 16*M*(2*M*k*k)**b <= Q**(2*b)
        print(f"power k={k} log2(M)={M.bit_length()-1} both tests pass")


def uniform():
    """Exact arithmetic at both extremes of the Lean calibration window."""
    for k, u in ((256, 1), (256, 3), (256, 1024), (384, 17)):
        y = k*u
        for side, P in (("low", 4*y**(20*k)), ("high", y**(64*k))):
            v = k**12*u**2
            s = P//(4*v) + 1
            p = v*s
            M, m = p*p, 128*k*k*u
            Q, B, b = k**3*u*p, y**(2*k), 72*k
            assert y**(20*k) <= p and P <= 4*p and 2*p <= P
            assert (M-1).bit_length() <= m
            assert k*Q == s*(k**16*u**3)
            A = k**3*Q + B*(1+k*Q//s)**k
            slack = M//(4*A*(m*k*s + 2))
            assert slack >= 1
            # Cancel p^(2b) k^(2b) in the self-test before exponentiating.
            assert 16*M*2**b <= (k**4*u**2)**b
            assert k*k*u*(8*M*k//Q) <= 4*P
            for L in (1, u*u, 4*u*u):
                assert 16*L**2*k*s <= (L*P)//k**10
            # A lower bound on (1024 k)! suffices for the upper test.
            upper = y**(68*k)
            assert 4*upper**2*k**(768*k) < k**(1023*k)*u**(1024*k)
            print(f"uniform k={k} u={u} {side}: bits(P)={P.bit_length()} "
                  f"entropy-slack={slack} self/size/windows/factorial pass")


if __name__ == "__main__":
    sample(3, 2, 1, 2)
    sample(4, 2, 1, 2)
    sample(4, 2, 2, 4)
    hostile(12, 4, 2, 3, 8, 3000)
    hostile(15, 5, 2, 3, 9, 3000)
    hostile(16, 5, 4, 3, 11, 1200)
    hostile(20, 6, 2, 3, 9, 1400)
    large()
    uniform()
