"""Exact corank laws, independent small matrix census and two sampling tests."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, isqrt, prod

LARGE = 134217689
DRAWS = 100_000
MASK = 2**64 - 1


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def sur(q, r, k):
    return prod(q**r - q**j for j in range(k))


def gaussian(q, n, k):
    quotient, remainder = divmod(sur(q, n, k), sur(q, k, k))
    check(remainder == 0, (q, n, k))
    return quotient


def dimension(n, kind):
    return (n*n, n*(n+1)//2, n*(n-1)//2)[kind]


def rank_count(q, n, d, kind):
    """Choose the radical, then a non-degenerate form on the quotient."""
    if kind == 0:
        return gaussian(q, n, d) * sur(q, n, d)
    if kind == 2 and d % 2:
        return 0
    count = gaussian(q, n, d) * q**dimension(d, kind)
    for j in range(1, d + 1, 2):
        count, remainder = divmod(count, q**j)
        check(remainder == 0, ("non-integral form count", q, n, d, j))
        count *= q**j - 1
    return count


def corank(a, q):
    """Elimination on a fresh square matrix over a prime field."""
    n = len(a)
    rank = 0
    for j in range(n):
        p = next((i for i in range(rank, n) if a[i][j]), None)
        if p is None:
            continue
        a[rank], a[p] = a[p], a[rank]
        pivot = a[rank]
        inv = pow(pivot[j], -1, q)
        for row in a[rank+1:]:
            if row[j]:
                t = row[j] * inv % q
                for c in range(j, n):
                    row[c] = (row[c] - t*pivot[c]) % q
        rank += 1
    return n - rank


def census(q, n, kind):
    positions = [(i, j) for i in range(n) for j in range(n)
                 if kind == 0 or i < j or (kind == 1 and i == j)]
    counts = [0] * (n + 1)
    for entries in product(range(q), repeat=len(positions)):
        a = [[0] * n for _ in range(n)]
        for (i, j), x in zip(positions, entries):
            a[i][j] = x
            if kind:
                a[j][i] = x if kind == 1 else -x % q
        counts[corank(a, q)] += 1
    return counts


@cache
def map_census(q, r, k):
    """List every map by the images of a basis. Test spanning by elimination."""
    onto = hom = 0
    for entries in product(range(q), repeat=r*k):
        # Zero padding embeds the rectangular array in a square of the same rank.
        side = max(r, k)
        rows = [list(entries[i*k:i*k+k]) + [0]*(side-k) for i in range(r)]
        rows.extend([[0]*side for _ in range(side-r)])
        onto += side-corank(rows, q) == k
        hom += 1
    return onto, hom


def moments(q, n, kind):
    total = q**dimension(n, kind)
    counts = [rank_count(q, n, n-r, kind) for r in range(n+1)]
    check(sum(counts) == total, (q, n, kind, "mass"))
    observed = census(q, n, kind) if total <= 65536 else None
    if observed is not None:
        check(observed == counts, (q, n, kind, "census"))
    maps, all_maps = [], []
    for k in range(n+2):
        maps.append(sum(c * sur(q, r, k) for r, c in enumerate(counts)))
        all_maps.append(sum(c * q**(k*r) for r, c in enumerate(counts)))
        fixed = n*(n-k) if kind == 0 else dimension(n-k, kind)
        expected = Fraction(sur(q, n, k), q**(dimension(n, kind)-fixed)) if k <= n else 0
        check(Fraction(maps[k], total) == expected, (q, n, k, kind, "Sur"))
        if observed is not None and q**(n*n) <= 65536 and k <= n:
            pairs = [map_census(q, r, k) for r in range(n+1)]
            raw = [sum(c*x for c, x in zip(observed, values)) for values in zip(*pairs)]
            check(raw == [maps[k], all_maps[k]], (q, n, kind, k, "map census"))
        via_image = sum(gaussian(q, k, j) * maps[j] for j in range(k+1))
        check(all_maps[k] == via_image, (q, n, k, kind, "Hom"))
    return [q, n, kind, counts, maps, all_maps]


def grid():
    data = []
    for q in (2, 3, 5, 7, LARGE):
        check(all(q % d for d in range(2, isqrt(q)+1)), ("prime", q))
        previous = {}
        for n in range(8):
            for kind in range(3):
                row = moments(q, n, kind)
                data.append(row)
                if kind == 0:
                    for k in range(1, n+1):
                        mean = Fraction(row[4][k], q**(n*n))
                        check(previous.get(k, 0) < mean < 1, ("monotone", q, n, k))
                        previous[k] = mean
    return data


def digits():
    """SplitMix64, seed 0. Discard the unique excess residue before mod 5."""
    state = 0
    while True:
        state = (state + 0x9E3779B97F4A7C15) & MASK
        x = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK
        x ^= x >> 31
        if x != MASK:
            yield x % 5


def sample():
    counts = [0] * 7
    stream = digits()
    for _ in range(DRAWS):
        a = [[next(stream) for _ in range(6)] for _ in range(6)]
        counts[corank(a, 5)] += 1
    check(sum(counts[3:]) == 0, ("sample", counts))
    return counts


def rare():
    q, n = 5, 6
    _, _, _, counts, maps, _ = moments(q, n, 0)
    total = q**(n*n)
    values = []
    for k in (3, 4):
        p = Fraction(sum(counts[k:]), total)
        terms = [Fraction(counts[r]*sur(q, r, k), total) for r in range(k, n+1)]
        check(sum(terms) == Fraction(maps[k], total), ("tail", k))
        # Odd and even partial sums bound the miss probability (1-p)^N.
        partial = [comb(DRAWS, j)*(-p)**j for j in range(7)]
        lo, hi = sum(partial[:6]), sum(partial)
        check(0 < lo < hi < 1, ("miss", k))
        values.append([str(p), str(sum(terms)), list(map(str, terms)), str(lo), str(hi)])
    return values


def rounding():
    q = LARGE
    exact = Fraction(sur(q, 7, 3), q**21)
    gap = 1 - exact
    direct = prod(1.0 - q**(j-7) for j in range(3))
    tail = Fraction(1, q**49)
    check(0 < gap < Fraction(1, 2**54) and float(exact) == direct == 1.0, "rounding")
    check(float(gap) > 0 and 0 < tail < Fraction(1, 2**1075) and float(tail) == 0, "tail")
    return [str(gap), str(tail)]
