"""Cactus codes. A row is the sorted list of weights, with repetitions."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb

from matrices import MASK, check

# Each graph is a list of triangular blocks and a list of bridges.
PAIRS = {
    2: (
        ([(5, 6, 9), (7, 8, 9)], [(0, 4), (4, 7), (1, 8), (2, 8), (3, 9)]),
        ([(5, 7, 9), (6, 8, 9)], [(0, 4), (1, 7), (2, 8), (3, 8), (4, 9)])),
    3: (
        ([(0, 3, 4), (3, 6, 7), (7, 9, 10)],
         [(0, 1), (0, 2), (3, 5), (7, 8), (4, 11), (11, 12)]),
        ([(0, 3, 4), (4, 5, 6), (6, 8, 9)],
         [(0, 1), (0, 2), (6, 7), (9, 10), (4, 11), (11, 12)])),
    4: (
        ([(0, 2, 3), (3, 4, 5), (6, 7, 8), (9, 10, 11)],
         [(0, 1), (5, 6), (5, 9)]),
        ([(2, 3, 4), (0, 5, 6), (5, 7, 8), (9, 10, 11)],
         [(0, 1), (0, 2), (6, 9)]))
}


def bouquet(k, root):
    return ([(0, 2*i+1, 2*i+2) for i in range(k)],
            [(root, j) for j in range(2*k+1, 2*k+6)])


def edges(graph):
    triangles, bridges = graph
    return [e for a, b, c in triangles for e in [(a, b), (b, c), (a, c)]] + bridges


def degree_data(es):
    d = Counter(v for edge in es for v in edge)
    triangles = sorted(sorted((d[a], d[b], d[c]))
                       for a, b, c in combinations(sorted(d), 3)
                       if {(a, b), (b, c), (a, c)} <= set(es))
    return sorted(d.values()), triangles


def mutations():
    """Connected, simple, same n, m and rank. One edge moves in H."""
    es = set(edges(PAIRS[2][1]))
    vertices = range(10)
    seen = set()
    for old, new in product(sorted(es), sorted(set(combinations(vertices, 2)) - es)):
        mutant = (es - {old}) | {new}
        adj = [set() for _ in vertices]
        for a, b in mutant:
            adj[a].add(b)
            adj[b].add(a)
        reached = {0}
        for _ in vertices:
            reached = reached.union(*(adj[u] for u in reached))
        if len(reached) != 10:
            continue
        # Two edge-disjoint triangles have the original cycle code. Two
        # sharing an edge instead have a word of weight four.
        triangles = [set(t) for t in combinations(vertices, 3)
                     if set(combinations(t, 2)) <= mutant]
        if len(triangles) == 2 and len(triangles[0] & triangles[1]) < 2:
            continue
        signature = tuple(sorted(tuple(sorted(len(adj[u]) for u in neighbours))
                                 for neighbours in adj))
        if signature not in seen:
            seen.add(signature)
            yield sorted(mutant)


def binary(es):
    """All edge subsets, with the actual incidence columns, including the hub."""
    boundary = [0]
    for a, b in es:
        column = (1 << a) | (1 << b)
        boundary += [x ^ column for x in boundary]
    fibres = defaultdict(list)
    for mask, x in enumerate(boundary):
        fibres[x].append(mask.bit_count())
    return Counter((x.bit_count(), tuple(sorted(row))) for x, row in fibres.items())


@cache
def multiply(a, b):
    return tuple(sorted(x+y for x in a for y in b))


def combine(left, right, q):
    """Glue at one vertex, deferring that vertex's weight until its charge is final."""
    out = Counter()
    for (x, i, a), c in left.items():
        for (y, j, b), d in right.items():
            out[(x+y) % q, i+j, multiply(a, b)] += c*d
    return out


def factored(graph, q):
    """Exact Hamming histogram, eliminating from the leaves of the block tree."""
    blocks = graph[0] + graph[1]
    used = set()

    def visit(v, parent):
        result = Counter({(0, 0, (0,)): 1})
        for block in blocks:
            if v not in block or block == parent:
                continue
            check(block not in used, ("block cycle", block))
            used.add(block)
            children = [visit(w, block) for w in block if w != v]
            part = Counter()
            for charges in product(range(q), repeat=len(children)):
                if len(charges) == 1:
                    row = (int(charges[0] != 0),)
                else:
                    a, b = charges
                    # Orient locally from v to both children and from a to b.
                    row = tuple(sorted((t != 0) + ((a+t) % q != 0) + ((b-t) % q != 0)
                                       for t in range(q)))
                term = Counter({(-sum(charges) % q, 0, row): 1})
                for y, subtree in zip(charges, children):
                    closed = Counter()
                    for (x, w, weights), count in subtree.items():
                        closed[0, w + ((x+y) % q != 0), weights] += count
                    term = combine(term, closed, q)
                part.update(term)
            result = combine(result, part, q)
        return result

    result = Counter()
    for (x, w, row), count in visit(0, None).items():
        result[w + (x != 0), row] += count
    check(len(used) == len(blocks), "disconnected")
    check(sum(result.values()) == q**(len(edges(graph))-len(graph[0])), "fibre count")
    return result


def ungroup(hist):
    result = Counter()
    for (_, row), count in hist.items():
        result[row] += count
    return result


def macwilliams(hist, n, es, k):
    """Transform the zero row and compare with a direct cut-space census."""
    zero, = [row for (w, row) in hist if w == 0]
    check(Counter(zero) == {3*i: comb(k, i) for i in range(k+1)}, "cycle code")
    cuts = Counter()
    for x in range(1 << (n-1)):
        cuts[sum(((x >> u) ^ (x >> v)) & 1 for u, v in es)] += 1
    for j in range(len(es)+1):
        coefficient = sum((-1)**i * comb(w, i) * comb(len(es)-w, j-i)
                          for w in zero for i in range(j+1))
        check(coefficient == 2**k * cuts[j], ("MacWilliams", j))


def digest(hist):
    value = 14695981039346656037
    for (w, row), count in sorted(hist.items()):
        for byte in bytes((w, *row)) * count:
            value = ((value ^ byte) * 1099511628211) & MASK
    return value


def cases():
    for k, (g, h) in PAIRS.items():
        yield 2, edges(g), edges(h), "sector", k
    for k in (2, 3):
        g, h = PAIRS[k]
        yield 3, edges(g), edges(h), "odd", k
    for k in PAIRS:
        yield 2, edges(bouquet(k, 0)), edges(bouquet(k, 1)), "bouquet", k
    for mutant in mutations():
        yield 2, edges(PAIRS[2][1]), mutant, "control", 2


def sweeps():
    results = []
    rejected = same_triangles = 0
    reference = binary(edges(PAIRS[2][1]))
    for q, g, h, kind, k in cases():
        n = len(g)-k+1
        if kind == "control":
            left, right = reference, binary(h)
            rejected += 1
            if len(degree_data(h)[1]) == 2:
                same_triangles += 1
                check(right[0, (0, 3, 3, 4)] == 1, "shared edge")
        elif kind == "bouquet":
            check(degree_data(g)[0] != degree_data(h)[0], "degrees")
            left, right = binary(g), binary(h)
            for root, rows in enumerate((left, right)):
                check(rows == factored(bouquet(k, root), q), "bouquet factorisation")
        else:
            dg, tg = degree_data(g)
            dh, th = degree_data(h)
            check(dg == dh and tg != th, ("triangle triples", k))
            left, right = (factored(graph, q) for graph in PAIRS[k])
            if q == 2:
                for es, rows in ((g, left), (h, right)):
                    check(binary(es) == rows, ("binary factorisation", k))
                    macwilliams(rows, n, es, k)
        for rows in (left, right):
            check(sum(rows.values()) == q**(n-1) and all(len(r) == q**k for w, r in rows),
                  ("row sizes", kind, k))
        plain, grouped = ungroup(left) == ungroup(right), left == right
        check(plain == (kind != "control") and grouped == (kind == "sector"), (kind, k))
        results.append([q, n, len(g), sum(left.values()), len(left), len(right),
                        int(plain), int(grouped), digest(left), digest(right)])
    check(rejected >= 64 and same_triangles > 0, "controls")
    return results


def complete_checks(graph, q):
    """Keep symbols. The coefficient of X_0^(m-2) X_1^2 counts unit pairs."""
    es = edges(graph)
    n, k = len(es)-len(graph[0])+1, len(graph[0])

    def charge(vector):
        x = [0]*n
        for (u, v), a in zip(es, vector):
            x[u] -= a
            x[v] += a
        return sum(t % q != 0 for t in x)

    units = 0
    for i, j in combinations(range(len(es)), 2):
        y = [0]*len(es)
        y[i] = y[j] = 1
        units += charge(y) == 2
    # All triangles use the same coordinates (ab, bc, ac). Verify the
    # entire common kernel in those coordinates, then negate one column.
    complete, reversed_edge = Counter(), Counter()
    for values in product(range(q), repeat=k):
        word = [a for v in values for a in (v, v, -v % q)] + [0]*len(graph[1])
        check(charge(word) == 0, "cycle orientation")
        complete[tuple(word.count(t) for t in range(q))] += 1
        word[2] = -word[2] % q
        reversed_edge[tuple(word.count(t) for t in range(q))] += 1
    key = (len(es)-3, 3) + (0,)*(q-2)
    return units, complete, complete[key], reversed_edge[key]


def odd_cases():
    for q in (3, 5):
        for k, (g, h) in PAIRS.items():
            yield q, edges(g), edges(h), k


def components(es):
    """Counts of four marked vertices within one component or split in pairs."""
    out = Counter()
    for i in range(6):
        for subset in combinations(es, i):
            parts = []
            for u, v in subset:
                merged = {u, v}
                rest = []
                for part in parts:
                    if merged & part:
                        merged.update(part)
                    else:
                        rest.append(part)
                parts = rest + [merged]
            sizes = list(map(len, parts))
            h = i - sum(sizes) + len(sizes)
            out[i, h, 0] += sum(comb(x, 4) for x in sizes)
            out[i, h, 1] += sum(comb(x, 2)*comb(y, 2) for x, y in combinations(sizes, 2))
    return out


def symbolic_difference(k):
    # All smaller supports cancel in inclusion-exclusion. The residual
    # coefficients multiply q^h times the two charge counts in the README.
    g, h = PAIRS[k]
    delta = components(edges(g))
    delta.subtract(components(edges(h)))
    a, b = (-5, 2) if k in (2, 3) else (11, -2)
    check({key: x for key, x in delta.items() if x} ==
          {(5, 0, 0): a, (5, 0, 1): -a, (5, 1, 0): b, (5, 1, 1): -b},
          ("component sums", k))
    return a, b


def odd():
    out = []
    factors = {k: symbolic_difference(k) for k in PAIRS}
    for q, _, _, k in odd_cases():
        left, right = (factored(graph, q) for graph in PAIRS[k])
        check(ungroup(left) == ungroup(right) and left != right, ("odd sectors", q, k))
        # A differing sum of row coefficients suffices to exclude a matching.
        a, b = [sum(c * row.count(5) for (w, row), c in side.items() if w == 4)
                for side in (left, right)]
        u, v = factors[k]
        check(a-b == (u+v*q)*(q-1)*(q-2)**2, ("symbolic difference", q, k))
        c, kernel_g, z, _ = complete_checks(PAIRS[k][0], q)
        d, kernel_h, t, flip = complete_checks(PAIRS[k][1], q)
        check(a != b and c != d and kernel_g == kernel_h and z == t == 0 and flip == 1,
              ("odd witness", q, k))
        out.append([q, k, a, b, c, d, z, t, flip])
    return out
