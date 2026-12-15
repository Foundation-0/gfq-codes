# Trifference, fourth moments and binary decoding bounds

Ahraz Arifuddin

## Ternary fourth moment

Map the three symbols to 00, 10 and 01 in the binary plane. Four symbols
have zero XOR exactly when they split into two equal pairs. The three
nontrivial characters therefore contribute a total of 3 on paired
quadruples and −1 otherwise.

For the ternary tetracode, take all nine words
`(a,b,a+b,a+2b)` modulo 3. Every one of the 84 unordered triples has a
coordinate containing all three symbols. The zero word has weight zero
and the eight remaining words have weight three.

For each frequency vector, sum its character over the nine words, raise
the sum to the fourth power and group by the number of nonzero frequency
coordinates. Enumerating all 256 vectors gives

```text
F(t) = 6561 + 972t + 54t² + 28332t³ + 21681t⁴.
```

For natural numbers p ≤ q, the difference between 729(2q + 2p)⁴ and the
homogeneous polynomial with coefficients above is

```text
5103q⁴ + 45684pq³ + 69930p²q² + 8307p³q + 10017p³(q − p).
```

Each term is nonnegative. For q > 0 this proves the bound at every rational
t = p/q in [0,1]. At t = 1/3 the moment is 8208 and the bound is 36864,
a ratio of 57/256. The one-coordinate alphabet gives 82 ≤ 216. Its full
fourfold product fails the proposed bound, with 45,212,176 > 2,985,984.

## Binary symmetric channel

Write x = u² + v² and y = 2uv for 0 ≤ u ≤ v, v > 0. The crossover
probability is u²/x and the Bhattacharyya parameter Z is y/x.
For a binary linear code C, the pair energy B is the sum of Z raised to
the weight of each nonzero codeword. The error event includes ties with
the transmitted word.

For length-three repetition, the error numerator over x³ is
3u⁴v² + u⁶. It is at most 4u³v³, half the numerator of Z³. This gives
strict inequality against Z³ for u > 0 and proves 3Pₑ² ≤ Z⁶.
For length five, 5Pₑ² ≤ Z¹⁰ holds at (1,2) and fails at (1,1).

Lean enumerates the noise masks and nonzero codewords to check Pₑ ≤ B
for repetition lengths 3, 5 and 7, Hamming [7,4,3], Simplex [7,3,4]
and extended Hamming [8,4,4]. Each code uses (1,2), (1,3), (1,4),
(2,3) and (1,5). These 30 comparisons cover only those inputs.

## MacWilliams identities

The integer polynomial identities hold for arbitrary x and y. They cover
the self-dual tetracode and extended Hamming code, and both directions
of Hamming–Simplex duality. Substituting the channel parameters gives
the Hamming identity

```text
W_Simplex(x+y,x−y) = 8 W_Hamming(x,y) = 8x⁷(1+B).
```

## Verification

The Lean 4.36.0 module uses only Init. All 67 theorems are formally
verified with empty axiom lists. The module proves the polynomial
identities by normalizing natural expressions and representing signed
values as differences. The separate Python checks use exact integer and
rational arithmetic. They include direct Fourier sums, kernel evaluations
and interpolation. Finite samples alone cannot establish a universal bound.

Run from this directory with Lean 4.36.0 and Python 3 installed.

```sh
python3 -I -B verify_trifference_bsc_coding.py
python3 -I -O -B verify_trifference_bsc_coding.py
python3 -I -B -W error verify_trifference_bsc_coding.py
sha256sum -c SHA256SUMS
cd lean
lake build
lake env leanchecker --fresh TrifferenceBscCoding
```

Each Python run regenerates the same certificate and reports 1,975 checks
with zero failures. The checksums cover the source, configuration,
certificate and this document.
