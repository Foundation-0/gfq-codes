# Finite-field moments and cycle-code fibres

A matrix sample can miss almost the entire contribution to a moment. A cycle
code can retain its entire list of coset weight enumerators while losing the
matching between output weights. In both examples the distinction is visible
once we keep the counts before averaging.

The rank-two calculation replicates the pair in
[An exact counterexample to IQP circuit distinguishability](https://github.com/Quantum4242/An-Exact-Counterexample-to-Probability-Multiplicity-Equivalence-in-IQP-Circuits/blob/1ab64476c73bdf2a4568fe340877f993291014dc/paper/paper.tex).
The higher-rank witnesses and field comparison are claimed results.
The formal scope is below. There is no claim of priority, a new distance
bound or an arithmetic class-group theorem.

## Replay

Run from this directory on Linux with Python 3.10+, a C11 compiler with ASan
and UBSan, GMP development headers and Lean 4.36.0 with `leanchecker`.

```sh
python3 -I -B check.py
```

The replay checks both modules with `leanchecker --fresh Moments` and
`leanchecker --fresh Fibres`, rediscovers the higher-rank pairs and compares
the complete JSON from Python
(`-I -B`, `-I -O -B` and `-I -B -W error`) and C (`-O3` and sanitised `-O1`).
It builds in a temporary directory. Timings go to stderr and depend on the
machine. The C rate counts one edge assignment per graph, including both
members of every pair. The second rate includes sorting and comparison.

```sh
python3 -I -B discover.py
python3 -I -B verify.py | python3 -m json.tool
```

`matrices` records `[q,n,class,counts,Sur,Hom]`. Class 0 is ordinary, 1
symmetric and 2 alternating. Divide each integer array by the sum of the
counts. Counts start at corank zero and the moments run from 0 through
$n+1$. `rare` gives the tail mass, mean, contributions by increasing
corank and two bounds on the miss probability. `rounding` gives the exact
gap and the zero-matrix probability. `sample` is the corank histogram.

`fibres` records the field size, vertex and edge counts, number of reachable
boundaries, two class counts, equality flags without and with output weight,
then two FNV-1a fingerprints. Comparisons use the actual rows. `odd` records
$q,k$, the two counts in each of the last two columns of the field table,
then three zero-boundary coefficients for $G,H$ and $H$ with one edge reversed.

## What the boundary remembers

Orient edges from the smaller label to the larger. The column for $a\to b$
is $e_b-e_a$. For each output $x$ keep the polynomial

$$
F_x(r)=\sum_{\partial y=x} r^{\mathrm{wt}(y)}.
$$

The unrestricted comparison keeps the multiset of rows $F_x$. The stronger
comparison keeps $(\mathrm{wt}(x),F_x)$. All graphs here are connected, so
the reachable outputs are precisely the vectors with coordinate sum zero.
The omitted empty rows therefore agree in every sector.

[The fixtures](fibres.py) give each graph as triangles followed by bridges.
[The search](discover.py) splits a rooted cactus into unordered branches,
allocating the remaining triangles and bridges among the children. It stops
at a matching polynomial with distinct lists of triangle degree triples.
Each binary check also enumerates every edge subset directly on both graphs.

| Cycle rank | Vertices | Edges | Subsets per graph | Reachable rows | Distinct sector classes | Edges joining two degree-two vertices, G / H |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 10 | 11 | 2,048 | 512 | 43 | 1 / 0 |
| 3 | 13 | 15 | 32,768 | 4,096 | 87 | 1 / 0 |
| 4 | 12 | 15 | 32,768 | 2,048 | 55 | 2 / 3 |

The final column rules out an isomorphism. Equal sector data actually
**force the same degree sequence**. In the binary case

$$
\sum_x (n-2\,\mathrm{wt}(x))F_x(r)
=\sum_v (1-r)^{d_v}(1+r)^{m-d_v}.
$$

Each vertex contributes a sign for each incident edge selected. Dividing by
$(1+r)^m$ gives the degree polynomial at $(1-r)/(1+r)$. This also explains
the separate examples `bouquet(k, root)`. Moving five leaves from the hub to
a tip changes the maximum degree and preserves the unrestricted rows, but
the output-weight comparison separates them.

### Binary factorisation

Cut the graph into its blocks. A bridge has one edge value for a prescribed
local boundary. A triangle has two complementary representatives. Their
weights are 0 and 3 for zero local boundary, 1 and 2 otherwise. Local
boundaries determine the global boundary by addition at shared vertices.
Conversely one can peel off a leaf block, recovering its charge at the shared
vertex from the other charges since their sum is zero. Thus with $b$ selected
bridges and $t$ active triangles every row is

$$
R_{b,t}(r)=r^b(1+r^3)^{k-t}(r+r^2)^t.
$$

The search and [Lean recurrence](Fibres.lean) keep the root charge open,
counting output weight $w$ only as vertices close. At a join the root bits
add modulo two. The coefficient for $(w,b,t)$ occupies digit
$w+(n+1)(b+(B+1)t)$ in base $2^n$, where $B$ counts all bridges.
The indices are distinct and at most $2^{n-1}$ reachable outputs contribute
to any digit, so no carry is possible. Equality gives a matching within
every sector. Under this single output permutation the IQP amplitudes
$\sum_j [r^j]F_x(r)\,(is)^j c^{m-j}$ agree at every angle, including $c=0$.

Each pair generates a family of the same cycle rank. Attach a fresh leaf to
every vertex. A core output $x$ and leaf string $y$ give $(x+y,y)$ with row
$r^{\mathrm{wt}(y)}F_x(r)$. For each matched $x,x'$ use a permutation taking
$x$ to $x'$ on the leaf string as well. This preserves both weights.
Deleting all leaves recovers the previous pair, so iteration preserves
non-isomorphism. This is the leaf case of the source's rooted attachment
argument.

The zero row is $(1+r^3)^k$. Its binary MacWilliams transform agrees with
a separate enumeration of cuts. The 109 negative controls each move one edge
in $H_2$ while keeping a connected simple graph of the same order, size
and rank. In 73 cases one triangle remains. In 36 cases the two triangles
share an edge, so their sum has weight four instead of six. Neighbour
degree lists distinguish the mutations. All 109 fail even the unrestricted
comparison.

### Changing the field

For each sorted triangle $(a,b,c)$ order the edges as $ab,bc,ac$. Its
kernel consists of $(s,s,-s)$, and bridges have value zero in the kernel.
The edge-disjoint triangle generators are independent and number $m-n+1$.
Thus the two kernels agree in these coordinates. Their cosets give
identical unrestricted Hamming **and complete** rows. This argument works
over every finite field. Complete rows mark each symbol $j$ separately
by $X_j$.

Grouping by output Hamming weight changes the answer. Each entry below
sums one coefficient over a sector. Unequal sums preclude any matching
inside that sector.

| Field | Rank | $[r^5]$ at output weight 4, G / H | $[X_0^{m-2} X_1^2]$ at output weight 2, G / H |
|---:|---:|---:|---:|
| 3 | 2 | 2,116 / 2,114 | 7 / 6 |
| 3 | 3 | 7,770 / 7,768 | 15 / 18 |
| 3 | 4 | 6,614 / 6,604 | 16 / 12 |
| 5 | 2 | 29,272 / 29,092 | 7 / 6 |
| 5 | 3 | 89,596 / 89,416 | 15 / 18 |
| 5 | 4 | 69,140 / 69,104 | 16 / 12 |

Reversing $ac$ on the first triangle of $H$ preserves Hamming weights by
negating that coordinate. Over both odd fields it changes
$[X_0^{m-3} X_1^3]$ in the zero row from 0 to 1. Only this row contains
the zero word, so even the unrestricted complete comparison now fails.

Python computes all Hamming rows with multiplicities by combining blocks.
For local child charges $a,b$ it uses weights of $(a+s,b-s,s)$ for every
$s$ in the field. C independently visits all binary words and all ternary
words for ranks two and three. It checks the displayed coefficients directly
by small-support enumeration in all six cases. Neither implementation needs
to list $5^{15}$ words.

### Why every field of size greater than two separates these sectors

For an edge set $T$ of size $i\le5$, allow words supported anywhere
inside $T$. Write $h$ for the cycle rank of $T$ and $d_j$ for its
component sizes. Put $U=\sum_j\binom{d_j}{4}$ and
$V=\sum_{j<l}\binom{d_j}{2}\binom{d_l}{2}$. Each attainable boundary
has $q^h$ lifts. Four nonzero charges in one component sum to zero in
$A=(q-1)^3-(q-1)(q-2)$ ways. Two pairs in separate components give
$D=(q-1)^2$ choices. This gives $q^h(AU+DV)$ words with output weight four.

To require exactly five nonzero edges, sum over $T$ with multiplier
$(-1)^{5-i}\binom{m-i}{5-i}$. The function `symbolic_difference` checks
the component sums for every $i,h$. All differences cancel below five.
At five the differences in $(U,V)$ are $(a,-a)$ for $h=0$ and
$(b,-b)$ for $h=1$, with no other terms. The pairs $(a,b)$ are $(-5,2)$
at ranks two and three and $(11,-2)$ at rank four. Hence the first
coefficient difference in the table is

$$
(a+bq)(A-D)=(a+bq)(q-1)(q-2)^2.
$$

Neither $2q-5$ nor $11-2q$ has an integer root. This proves separation for
these pairs over every finite field with $q>2$.

## Finite Cohen–Lenstra moments

Let $S(r,k)=\prod_{j<k}(q^r-q^j)$ count ordered independent rows. It
vanishes for $k>r$. For an ordinary uniform $n$ by $n$ matrix, fix a
surjection to dimension $k$. To descend to the cokernel it must kill
all $n$ columns, each with probability $q^{-k}$. Consequently

$$
\mathbb E\,\#\mathrm{Sur}(\mathrm{coker}\,M,\mathbb F_q^k)
= S(n,k)q^{-nk}=\prod_{j<k}(1-q^{j-n}).
$$

At fixed positive $k$ each factor increases to one once $n\ge k$.
The ordinary mean therefore increases to one, with the empty product
already equal to one at $k=0$.

For symmetric or alternating forms a change of basis by congruence
requires the first $k$ rows and columns to vanish. The remaining
$(n-k)$-dimensional form is free. Relative to the ordinary answer the
factors are $q^{k(k-1)/2}$ and $q^{k(k+1)/2}$ respectively. Alternating
means skew-symmetric with zero diagonal, including in characteristic two.

Writing $\binom{k}{j}_q=S(k,j)/S(j,j)$ for the number of possible images,
grouping maps by image gives

$$
\mathbb E\,q^{k\,\mathrm{corank}(M)}
=\sum_{j=0}^k \binom{k}{j}_q\,\mathbb E\,\#\mathrm{Sur}(\mathrm{coker}\,M,\mathbb F_q^j).
$$

Python counts matrices of rank $d$ by choosing the image and a surjection,
giving $\binom{n}{d}_q S(n,d)$. For forms it chooses the radical and
counts nonsingular quotient forms. The latter count is
$q^{D(d)}\prod_{j\le d,\ j\ \mathrm{odd}}(1-q^{-j})$ with
$D(d)=d(d+1)/2$ for symmetric and $d(d-1)/2$ for alternating forms.
Odd alternating ranks have count zero. C derives the counts independently
by adjoining columns or bordering a form. A border outside the column
space adds two to the rank. Inside, the remaining scalar decides whether
the rank increases by one, and is always zero for an alternating form.

The grid covers $q=2,3,5,7,134217689$ and $0\le n\le7$. Elimination
checks every class containing at most 65,536 matrices, 308,449 matrices
in total. Where $q^{n^2}\le65536$ it also enumerates maps directly for
$0\le k\le n$ and tests spanning.

### Two ways an estimate loses the answer

For $q=5,n=6$ the seeded run of 100,000 matrices gave corank counts
`[75961,23809,230,0,0,0,0]`. Both empirical surjection moments were zero.

| $k$ | Exact mean | Probability of corank at least $k$ | Probability of missing it in 100,000 independent draws |
|---:|---:|---:|---:|
| 3 | 30457050624 / 30517578125 | 623416498118569 / 931322574615478515625 | ≈ 0.935252382 |
| 4 | 3776674277376 / 3814697265625 | 992648482181 / 116415321826934814453125 | ≈ 0.999999147 |

The corank-three term alone contributes about 0.9960372 to the first
mean. The exact terms are in `rare`. For tail mass $p$, the miss
probability is $(1-p)^{100000}$. Partial inclusion–exclusion sums through
orders five and six bound it from below and above. The deterministic
example uses SplitMix64 with seed zero, rejecting the largest unsigned
word before reducing modulo five. The bounds concern independent uniform
draws and make no independence claim about a pseudorandom stream.

At the prime $q=134217689$, $n=7,k=3$, the finite mean falls short of
one by about $2.296\times10^{-41}$. Converting the exact gap to
binary64 gives a positive value. The product rounds to one, so subtracting from
one loses the gap. Separately, the probability $q^{-49}$ of the zero
matrix lies below $2^{-1075}$ and underflows to zero.

## Formal scope

[Moments.lean](Moments.lean) proves normalisation and the ordinary
surjection identity for the general column recurrence after clearing
denominators, plus finite witnesses, union bounds and exact midpoint
inequalities. [Fibres.lean](Fibres.lean) proves the triangle bijection,
the packed binary generating-function identities and their row tests,
and non-isomorphism for all six pairs. All 65 theorem declarations
use only `Init` and report no axioms.

The interpretation of these recurrences as matrix and incidence counts,
the bound excluding carries, the complex amplitude substitution and the
field-size argument are given here. The structured matrix laws, Hom sums,
sampling and floating-point behaviour are checked computationally.
