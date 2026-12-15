#!/usr/bin/env python3
"""
Zero-Shared-Code Independent Verifier for `packages/gf7-delsarte-sharpness-lean`.

Imports NOTHING from `verify_gf7_delsarte_sharpness.py`. Independently computes Krawtchouk
polynomials via the generating product `(1 - T)^x * (1 + (q - 1)*T)^(n - x)` (distinct from
the generator's alternating binomial sum), verifies primal non-negativity across all 56 degrees,
dual tail non-positivity, zero duality gap, strict exclusion/impossibility inequalities,
tamper negative controls, and static AST/Lean hygiene (zero floats, zero bare asserts).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(tok: str) -> None:
    raise VerificationError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


def krawtchouk_row_generating(n: int, q: int, x: int) -> list[int]:
    """Independent polynomial product `(1 - T)^x * (1 + (q - 1)*T)^(n - x)`."""
    poly = [1]
    for _ in range(x):
        nxt = [0] * (len(poly) + 1)
        for idx, c in enumerate(poly):
            nxt[idx] += c
            nxt[idx + 1] -= c
        poly = nxt
    m = q - 1
    for _ in range(n - x):
        nxt = [0] * (len(poly) + 1)
        for idx, c in enumerate(poly):
            nxt[idx] += c
            nxt[idx + 1] += m * c
        poly = nxt
    require(len(poly) == n + 1 and poly[0] == 1, "Generating row degree mismatch")
    return poly


def verify_primal_dual_block(block: dict) -> dict:
    n = int(block["n"])
    q = int(block["q"])
    d = int(block["d"])
    opt = Fraction(block["exact_lp_optimum"])
    primal_b = {int(k): int(v) for k, v in block["cleared_primal_B"].items()}
    dual_a = [int(v) for v in block["cleared_dual_a"]]

    require(0 in primal_b and primal_b[0] > 0, "Missing or non-positive B_0")
    for w, val in primal_b.items():
        require(val >= 0, f"Negative primal weight at w={w}")
        require(w == 0 or (d <= w <= n), f"Primal weight w={w} violates distance gap [1, {d - 1}]")

    moments = [0] * (n + 1)
    for w, val in primal_b.items():
        row = krawtchouk_row_generating(n, q, w)
        for j in range(n + 1):
            moments[j] += val * row[j]
    for j, mom in enumerate(moments):
        require(mom >= 0, f"Negative Krawtchouk moment j={j}: {mom}")

    primal_ratio = Fraction(sum(primal_b.values()), primal_b[0])
    require(primal_ratio == opt, f"Primal objective {primal_ratio} != {opt}")

    require(len(dual_a) >= 2 and dual_a[0] > 0, "Invalid dual polynomial header")
    for j, aj in enumerate(dual_a):
        require(aj >= 0, f"Negative dual Krawtchouk coefficient at j={j}")

    row0 = krawtchouk_row_generating(n, q, 0)
    f0 = sum(dual_a[j] * row0[j] for j in range(len(dual_a)))
    dual_ratio = Fraction(f0, dual_a[0])
    require(dual_ratio == opt, f"Dual objective {dual_ratio} != {opt}")

    for x in range(d, n + 1):
        rx = krawtchouk_row_generating(n, q, x)
        fx = sum(dual_a[j] * rx[j] for j in range(len(dual_a)))
        require(fx <= 0, f"Dual tail positive at x={x}: {fx}")

    return {
        "primal_ratio": str(primal_ratio),
        "dual_ratio": str(dual_ratio),
        "moments_verified": n + 1,
        "tail_points_verified": n - d + 1,
    }


def verify_tamper_controls(d39_block: dict) -> dict:
    # 1. Corrupting primal weight 54 -> negative Krawtchouk moment must be caught
    tampered_p = dict(d39_block)
    bad_b = dict(d39_block["cleared_primal_B"])
    bad_b["54"] = str(int(bad_b["54"]) + 10**13)
    tampered_p["cleared_primal_B"] = bad_b
    caught_p = False
    try:
        verify_primal_dual_block(tampered_p)
    except VerificationError:
        caught_p = True
    require(caught_p, "Tampered primal distribution was not rejected")

    # 2. Using d=40 dual polynomial on d=39 tail (f(39) > 0) must be caught
    bad_d = {
        "n": 55,
        "q": 7,
        "d": 39,
        "exact_lp_optimum": "317755831120/1357",
        "cleared_primal_B": {"0": 1357, "40": 317755829763},
        "cleared_dual_a": [3582480, 2011428, 438976, 87849, 13572, 1770, 160, 10],
    }
    caught_d = False
    try:
        verify_primal_dual_block(bad_d)
    except VerificationError:
        caught_d = True
    require(caught_d, "d=40 polynomial applied to d=39 was not rejected")
    return {"tampered_primal_rejected": True, "d40_poly_at_d39_rejected": True}


def verify_hygiene(study_dir: Path) -> dict:
    py_files = sorted(study_dir.glob("*.py"))
    require(len(py_files) == 2, f"Expected 2 Python files, got {len(py_files)}")
    for pf in py_files:
        src = pf.read_text(encoding="utf-8")
        require(re.search(r"/home/[A-Za-z0-9_.-]+", src) is None, f"Host path leak in {pf.name}")
        tree = ast.parse(src, filename=str(pf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerificationError(f"Bare assert forbidden in {pf.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {pf.name}:{node.lineno}")

    pkg_dir = study_dir.parent
    proof_files = sorted(
        [pkg_dir / "Solution.lean", pkg_dir / "GF7Delsarte.lean", *(pkg_dir / "GF7Delsarte").glob("*.lean")]
    )
    require(len(proof_files) == 8, f"Expected 8 proof Lean files, got {len(proof_files)}")
    for lf in proof_files:
        lean_src = lf.read_text(encoding="utf-8")
        require(re.search(r"/home/[A-Za-z0-9_.-]+", lean_src) is None, f"Host path leak in {lf.name}")
        code_no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_no_block)
        for tok in (
            r"\bsorry\b",
            r"\badmit\b",
            r"\baxiom\b",
            r"\bnative_decide\b",
            r"\bClassical\b",
            r"\bset_option\b",
            r"\bunsafe\b",
            r"\bopaque\b",
        ):
            require(re.search(tok, code_only) is None, f"Forbidden token {tok} in {lf.name}")
    challenge_path = pkg_dir / "Challenge.lean"
    require(challenge_path.is_file(), "Missing Challenge.lean")
    return {
        "python_files_audited": len(py_files),
        "lean_proof_files_audited": len(proof_files),
        "float_literals": 0,
        "bare_asserts": 0,
    }


def main() -> int:
    study_dir = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="gf7_delsarte_indep_") as tmp_dir:
        cert_path = Path(tmp_dir) / "cert.json"
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", str(study_dir / "verify_gf7_delsarte_sharpness.py"), "--out", str(cert_path)],
            cwd=str(study_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(proc.returncode == 0, f"Generator failed: {proc.stderr or proc.stdout}")
        raw = cert_path.read_bytes()
        cert_sha256 = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw.decode("utf-8"), parse_float=reject_float)

    require(data.get("schema_version") == "gf7-delsarte-primal-dual-sharpness-v1", "Schema mismatch")
    v40 = verify_primal_dual_block(data["d40_excluded_optimum"])
    v39 = verify_primal_dual_block(data["d39_sharp_lp_wall"])
    v53 = verify_primal_dual_block(data["n53_d39_punctured_exclusion"])

    q10 = Fraction(7**10)
    q11 = Fraction(7**11)
    require(Fraction(v40["primal_ratio"]) < q10, "d=40 must lie strictly below 7^10")
    require(Fraction(v39["primal_ratio"]) > q11, "d=39 LP wall must strictly exceed 7^11 > 7^10")
    require(Fraction(v53["primal_ratio"]) < q10, "n=53, d=39 must lie strictly below 7^10")
    require(
        Fraction(v39["primal_ratio"]) == 49 * Fraction(v53["primal_ratio"]),
        "7^2 = 49x puncturing identity failed",
    )

    neg = verify_tamper_controls(data["d39_sharp_lp_wall"])
    hyg = verify_hygiene(study_dir)
    out = {
        "verdict": "PASS",
        "cert_sha256": cert_sha256,
        "d40_optimum_verified": v40["primal_ratio"],
        "d39_sharp_wall_verified": v39["primal_ratio"],
        "n53_d39_punctured_verified": v53["primal_ratio"],
        "binary53_false_infeasible_degrees_at_d39": data["d39_sharp_lp_wall"]["binary53_false_infeasible_count"],
        "negative_controls": neg,
        "hygiene": hyg,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
