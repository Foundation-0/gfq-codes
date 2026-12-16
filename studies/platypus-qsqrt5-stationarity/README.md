# Exact stationarity for the symmetric platypus channel

Ahraz Arifuddin · Palomar entry `PALOMAR-2026-12-15-000065`

The isometry has columns (|00⟩ + |11⟩)/√2, |20⟩ and |21⟩, with output first.
For the input diag(p, 0, 1−p), put a = p/2, b = 1−a and c = 1−p.
The output and environment spectra are (a, a, c) and (a, b).
In nats the coherent information is −a ln a − c ln c + b ln b.
Its derivative is ½ ln(c²/(ab)), strictly decreasing on (0, 1).

The stationary point p = 1−1/√5 satisfies c² = ab. With φ = (1+√5)/2,
a = c/φ and b = cφ. Since a+b = 1 and a+c = b, the value is log₂ φ bits.

## Scope

Lean uses only Init. Channel proves the scaled Gram identities, two-copy
factorization and diagonal contractions over ℤ[√2]. Platypus checks the
stationary weights and logarithm coefficients by cross multiplication
over ℚ(√5). Golden proves the Fibonacci power formula and checks
2^6942 < φ^10000 < 2^6943 by integer comparisons and repeated squaring.
The Python verifier independently checks exact identities and rational
examples. The calculus above is informal. These checks establish no
global capacity or additivity theorem.

## Reproduce

Run in this directory with Lean 4.36.0, leanchecker and Python 3.

```sh
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Platypus
python3 -I -B verify_platypus_qsqrt5.py
sha256sum -c SHA256SUMS
```

Every theorem should report no dependencies on axioms. The verifier
rewrites PLATYPUS_QSQRT5_CERT.json and reports 44 checks.
