"""Recover the two higher-rank pairs from rooted cacti of the indicated sizes."""

from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fibres import PAIRS, degree_data, edges, factored
from matrices import check


@cache
def branches(k, b):
    # A branch has one child over a bridge or two over a triangle.
    out = [(t,) for t in trees(k, b-1)] if b else []
    out.extend((x, y) for i in range(k) for j in range(b+1)
               for x in trees(i, j) for y in trees(k-1-i, b-j) if x <= y)
    return out


@cache
def trees(k, b):
    if k == b == 0:
        return [()]
    return [(head,) + tail for i in range(k+1) for j in range(b+1) if i+j
            for head in branches(i, j) for tail in trees(k-i, b-j)
            if not tail or head <= tail[0]]


def labelled(tree):
    triangles, bridges = [], []
    vertex = 1

    def walk(node, root):
        nonlocal vertex
        for branch in node:
            first = vertex
            vertex += len(branch)
            if len(branch) == 1:
                bridges.append((root, first))
            else:
                triangles.append((root, first, first+1))
            for i, child in enumerate(branch):
                walk(child, first+i)

    walk(tree, 0)
    return triangles, bridges


def search(k, b):
    n = 2*k+b+1
    z = 2**n
    u = z**(n+1)
    v = u**(b+1)

    def polynomial(tree):
        # Value with the root receiving charge 0 or 1 from its parent.
        even, odd = 1, 0
        for branch in tree:
            a, c = polynomial(branch[0])
            if len(branch) == 1:
                c *= u
            else:
                d, e = polynomial(branch[1])
                a, c = a*d+v*c*e, v*(a*e+c*d)
            even, odd = even*a+odd*c, even*c+odd*a
        return even+z*odd, odd+z*even

    seen = {}
    for tree in trees(k, b):
        key, _ = polynomial(tree)
        if key not in seen:
            seen[key] = tree
            continue
        g, h = labelled(tree), labelled(seen[key])
        if degree_data(edges(g))[1] != degree_data(edges(h))[1]:
            check(factored(g, 2) == factored(h, 2), "packed polynomial")
            return g, h
    raise ArithmeticError(("no pair", k, b))


if __name__ == "__main__":
    for rank, bridges in ((3, 6), (4, 3)):
        pair = search(rank, bridges)
        check(pair == PAIRS[rank], ("witness changed", rank))
        print(rank, pair)
