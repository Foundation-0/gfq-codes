#!/usr/bin/env python3
"""
Zero-Shared-Code Independent Verifier & 20-Mutant Adversarial Suite for
`studies/gf7-delsarte-wall-break-lean`.

Imports NOTHING from `verify_gf7_delsarte_wall_break.py`. Computes Krawtchouk polynomials
via generating-function polynomial multiplication `(1 - T)^w * (1 + (q - 1) * T)^(n - w)`
in Z[T] (completely distinct from binomial summation), independently validates all primal/dual
certificates, inverse-shortening lifts, residual-punctured `[54, 10, 39]_7` root-split exclusion,
the `[16, 9, 6]_7` genus-2 curve code and its MacWilliams transform, and the `[9, 3, 7]_7` /
`[10, 4, 7]_7` 3-point `GL_2(F_7)` & Shell-Gram Farkas wall-breaks, runs 20 adversarial mutants
(100% kill rate), and enforces static AST & `ground0` Pure-Init Lean package hygiene.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(tok: str) -> None:
    raise VerificationError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


def poly_mul_z(a: list[int], b: list[int], max_deg: int) -> list[int]:
    out = [0] * min(len(a) + len(b) - 1, max_deg + 1)
    for i, ai in enumerate(a):
        if i > max_deg or ai == 0:
            continue
        lim = min(len(b), max_deg + 1 - i)
        for j in range(lim):
            out[i + j] += ai * b[j]
    return out


def krawtchouk_col_genfunc(n: int, q: int, x: int) -> list[int]:
    """Independent Krawtchouk column [K_0(x), ..., K_n(x)] via (1 - T)^x * (1 + (q - 1)*T)^(n - x)."""
    require(0 <= x <= n, f"Weight x={x} out of [0, {n}]")
    p = [1]
    for _ in range(x):
        p = poly_mul_z(p, [1, -1], n)
    qm1 = q - 1
    for _ in range(n - x):
        p = poly_mul_z(p, [1, qm1], n)
    if len(p) < n + 1:
        p.extend([0] * (n + 1 - len(p)))
    return p[: n + 1]


def verify_lp_record(rec: dict[str, object], allowed_weights: list[int]) -> Fraction:
    n = int(rec["n"])  # type: ignore[arg-type]
    q = int(rec["q"])  # type: ignore[arg-type]
    opt = Fraction(str(rec["optimum"]))
    p_den = int(str(rec["primal_denominator"]))
    require(p_den > 0, "primal_denominator must be positive")
    primal_raw = {int(k): int(v) for k, v in rec["primal_cleared_int"].items()}  # type: ignore[union-attr]
    require(primal_raw.get(0) == p_den, "A_0 must equal 1")

    allowed_set = {0} | set(allowed_weights)
    for w, val in primal_raw.items():
        require(w in allowed_set, f"Primal uses disallowed weight w={w}")
        require(val >= 0, f"Negative primal weight at w={w}")

    primal_sum = Fraction(sum(primal_raw.values()), p_den)
    require(primal_sum == opt, "Primal total does not match optimum")

    cols = {w: krawtchouk_col_genfunc(n, q, w) for w in ({0} | set(allowed_weights) | set(range(1, n + 1)))}
    for j in range(1, n + 1):
        mom = sum(val * cols[w][j] for w, val in primal_raw.items())
        require(mom >= 0, f"Primal Krawtchouk moment j={j} negative on n={n}")

    a_coeffs = [int(c) for c in rec["dual_krawtchouk_coeffs_int"]]  # type: ignore[union-attr]
    require(len(a_coeffs) >= 1 and a_coeffs[0] > 0, "Dual a_0 must be > 0")
    require(all(c >= 0 for c in a_coeffs), "Negative dual Krawtchouk coefficient")

    f0 = sum(a_coeffs[j] * cols[0][j] for j in range(len(a_coeffs)))
    require(Fraction(f0, a_coeffs[0]) == opt, f"Dual ratio f(0)/a_0 != opt on n={n}")
    for w in allowed_weights:
        fw = sum(a_coeffs[j] * cols[w][j] for j in range(len(a_coeffs)))
        require(fw <= 0, f"Dual polynomial positive at allowed weight w={w} on n={n}")
    return opt


def f7_rref_rank(mat: list[list[int]]) -> int:
    m, n = len(mat), len(mat[0])
    w = [[v % 7 for v in row] for row in mat]
    rp = 0
    for col in range(n):
        piv = next((r for r in range(rp, m) if w[r][col] != 0), None)
        if piv is None:
            continue
        w[rp], w[piv] = w[piv], w[rp]
        inv_p = pow(w[rp][col], 5, 7)
        w[rp] = [(v * inv_p) % 7 for v in w[rp]]
        for r in range(m):
            if r != rp and w[r][col] != 0:
                fac = w[r][col]
                w[r] = [(w[r][c] - fac * w[rp][c]) % 7 for c in range(n)]
        rp += 1
    return rp


def validate_certificate_payload(cert: dict[str, object], full_dual_enum: bool = True) -> None:
    require(cert.get("schema_version") == "gf7-delsarte-wall-break-v1", "Unexpected schema_version")

    # Pillar 1: q^s-Slack Escape Law
    p1 = cert["pillar1_qs_slack_escape_law"]  # type: ignore[index]
    opt53 = verify_lp_record(p1["base_griesmer_n53"], list(range(39, 54)))  # type: ignore[index]
    opt54 = verify_lp_record(p1["step1_escape_n54"], list(range(39, 55)))  # type: ignore[index]
    opt55 = verify_lp_record(p1["step2_escape_n55"], list(range(39, 56)))  # type: ignore[index]
    opt56 = verify_lp_record(p1["step3_breakdown_n56"], list(range(39, 57)))  # type: ignore[index]

    require(opt53 < 7 ** 10 and opt54 == 7 * opt53 and opt55 == 49 * opt53, "q^s-slack escape equality broken")
    require(opt54 > 7 ** 10 and opt55 > 7 ** 11, "Expected 7^10 and 7^11 wall exceedance at n=54,55")
    require(opt56 < 7 * opt55, "Step-3 universal shortening upper bound must be strict at n=55->56")
    require(Fraction(p1["step3_growth_ratio_56_over_55"]) == opt56 / opt55, "Step-3 ratio mismatch")  # type: ignore[index]

    # Check inverse-shortening top weights independently
    def check_lift(rec_lo: dict[str, object], n_lo: int) -> dict[int, Fraction]:
        den = int(str(rec_lo["primal_denominator"]))
        pm = {int(k): Fraction(int(v), den) for k, v in rec_lo["primal_cleared_int"].items()}  # type: ignore[union-attr]
        out = {w: Fraction(n_lo + 1, n_lo + 1 - w) * val for w, val in pm.items()}
        out[n_lo + 1] = 7 * sum(pm.values()) - sum(out.values())
        return out

    l54 = check_lift(p1["base_griesmer_n53"], 53)  # type: ignore[index]
    l55 = check_lift(p1["step1_escape_n54"], 54)  # type: ignore[index]
    l56 = check_lift(p1["step2_escape_n55"], 55)  # type: ignore[index]
    require(l54[54] == Fraction(p1["lifted_top_weight_53_to_54"]) and l54[54] > 0, "53->54 top weight mismatch")  # type: ignore[index]
    require(l55[55] == Fraction(p1["lifted_top_weight_54_to_55"]) and l55[55] > 0, "54->55 top weight mismatch")  # type: ignore[index]
    require(
        l56[56] == Fraction(p1["lifted_top_weight_55_to_56_negative_obstruction"]) and l56[56] < 0,  # type: ignore[index]
        "55->56 negative top-weight obstruction mismatch",
    )

    # Pillar 2: Residual-punctured [54, 10, 39]_7 wall-break
    p2 = cert["pillar2_residual_punctured_54_10_39_wall_break"]  # type: ignore[index]
    require(int(p2["forbidden_weight"]) == 43, "Expected forbidden weight 43")  # type: ignore[index]
    opt11 = verify_lp_record(p2["residual_11_9_3_delsarte_exclusion"], list(range(3, 12)))  # type: ignore[index]
    require(opt11 == Fraction(3, 5) * (7 ** 9) and opt11 < 7 ** 9, "[11, 9, 3]_7 exclusion error")
    require(int(p2["hamming_1ball_volume_at_n11"]) == 67, "1-ball volume error")  # type: ignore[index]
    require(67 * (7 ** 9) > 7 ** 11, "Hamming packing exclusion error")

    opt54_cut = verify_lp_record(p2["punctured_delsarte_54_no43"], [w for w in range(39, 55) if w != 43])  # type: ignore[index]
    require(opt54_cut == Fraction(2795982132944, 10229) and opt54_cut < 7 ** 10, "[54, 10, 39]_7 cut bound mismatch")
    a_split = [int(c) for c in p2["punctured_delsarte_54_no43"]["dual_krawtchouk_coeffs_int"]]  # type: ignore[index]
    col43 = krawtchouk_col_genfunc(54, 7, 43)
    f43 = sum(a_split[j] * col43[j] for j in range(len(a_split)))
    require(f43 == int(p2["root_split_f_at_43"]) and f43 > 0, "Expected f(43) = +28235760 > 0")  # type: ignore[index]
    require(
        int(p2["cross_multiplied_integer_margin"]) == 10229 * (7 ** 10) - 2795982132944,  # type: ignore[index]
        "Cross-multiplied margin mismatch",
    )

    # Pillar 3: Genus-2 [16, 9, 6]_7 code verification
    p3 = cert["pillar3_genus2_16_9_6_and_55_residual_classification"]  # type: ignore[index]
    g2 = p3["genus2_16_9_6_code"]  # type: ignore[index]
    G = [[int(x) for x in r] for r in g2["generator_9x16"]]
    H = [[int(x) for x in r] for r in g2["parity_check_7x16"]]
    require(len(G) == 9 and all(len(r) == 16 for r in G), "G shape mismatch")
    require(len(H) == 7 and all(len(r) == 16 for r in H), "H shape mismatch")
    require(f7_rref_rank(G) == 9 and f7_rref_rank(H) == 7, "Rank(G)=9 / Rank(H)=7 check failed")
    for hr in H:
        for gr in G:
            require(sum(hr[c] * gr[c] for c in range(16)) % 7 == 0, "Orthogonality H * G^T = 0 failed")

    coeffs6 = [int(c) for c in g2["explicit_weight6_coeffs"]]
    cw6 = [sum(coeffs6[r] * G[r][c] for r in range(9)) % 7 for c in range(16)]
    require(cw6 == [int(x) for x in g2["explicit_weight6_codeword"]] and (16 - cw6.count(0)) == 6, "Weight-6 codeword check failed")

    dual_we = {int(k): int(v) for k, v in g2["dual_weight_enumerator"].items()}
    primal_we = {int(k): int(v) for k, v in g2["primal_weight_enumerator"].items()}
    require(sum(dual_we.values()) == 7 ** 7 and sum(primal_we.values()) == 7 ** 9, "Weight enumerator total error")
    require(min(w for w in dual_we if w > 0) == 8 and dual_we[8] == 612, "Dual d_min = 8 / B_8 = 612 error")
    require(min(w for w in primal_we if w > 0) == 6 and primal_we[6] == 432, "Primal d_min = 6 / A_6 = 432 error")

    # Independent MacWilliams check via generating-function Krawtchouk columns!
    kcols16 = {w: krawtchouk_col_genfunc(16, 7, w) for w in range(17)}
    for j in range(17):
        num = sum(dual_we.get(w, 0) * kcols16[w][j] for w in range(17))
        require(num == (7 ** 7) * primal_we.get(j, 0), f"MacWilliams identity failed at j={j}")

    if full_dual_enum:
        # Independently recount B_8 = 612 by Gray-style projective scan over H
        recount = [0] * 17
        recount[0] = 1

        def scan_dual(idx: int, vec: list[int], started: bool) -> None:
            if idx == 7:
                if started:
                    recount[16 - vec.count(0)] += 6
                return
            scan_dual(idx + 1, vec, started)
            hr = H[idx]
            if not started:
                scan_dual(idx + 1, [(vec[c] + hr[c]) % 7 for c in range(16)], True)
            else:
                cur = vec[:]
                for _ in range(6):
                    cur = [(cur[c] + hr[c]) % 7 for c in range(16)]
                    scan_dual(idx + 1, cur, True)

        scan_dual(0, [0] * 16, False)
        require(
            {w: recount[w] for w in range(17) if recount[w] > 0} == dual_we,
            "Independent projective dual codeword enumeration mismatch",
        )

    # Pillar 4: 3-point GL_2(F_7) & Shell-Gram hierarchy wall-breaks
    p4 = cert["pillar4_3pt_terwilliger_gl2_hierarchy_and_55_obstruction"]  # type: ignore[index]
    lv1 = p4["level1_gl2_wall_break_9_3_7"]  # type: ignore[index]
    opt9 = verify_lp_record(lv1["two_point_delsarte_wall"], [7, 8, 9])
    require(opt9 == 343, "Expected 2-point M_LP(9,7,7) == 343")
    k9 = {w: krawtchouk_col_genfunc(9, 7, w) for w in (0, 7, 8, 9)}
    m0, m1, m2 = [int(x) for x in lv1["dual_krawtchouk_multipliers"]]
    ms = int(lv1["subspace_cut_multiplier"])
    g0 = m0 * k9[0][0] + m1 * k9[0][1] + m2 * k9[0][2]
    require(Fraction(g0, m0) == Fraction(int(lv1["three_point_upper_bound"])) and Fraction(g0, m0) < 343, "[9,3,7]_7 3pt bound error")
    for w in (7, 8, 9):
        sub_term = 3 if w == 8 else (-1 if w == 9 else 0)
        gw = m0 * k9[w][0] + m1 * k9[w][1] + m2 * k9[w][2] + ms * sub_term
        require(gw <= 0, f"[9,3,7]_7 3pt dual positive at w={w}")

    lv2 = p4["level2_shell_gram_wall_break_10_4_7"]  # type: ignore[index]
    opt10 = verify_lp_record(lv2["two_point_delsarte_wall"], [7, 8, 9, 10])
    require(opt10 == 2401, "Expected 2-point M_LP(10,7,7) == 2401")
    fm = {k: int(v) for k, v in lv2["farkas_multipliers_int"].items()}
    require(all(v > 0 for v in fm.values()), "Farkas multipliers must be > 0")
    k10 = {w: krawtchouk_col_genfunc(10, 7, w) for w in (0, 7, 8, 9, 10)}

    # Check all 17 GL_2(F_7) 8-line subspace partitions of (10, 7, 7)
    def gen_parts(rem: int, left: int, cap: int) -> list[list[int]]:
        if rem == 0:
            return [[0] * left]
        if left == 0 or cap == 0 or rem > left * cap:
            return []
        ans = []
        for v in range(min(rem, cap), 0, -1):
            for tail in gen_parts(rem - v, left - 1, v):
                ans.append([v] + tail)
        return ans

    types10 = [(s, c) for s in (8, 9, 10) for c in gen_parts(s, 8, s - 7)]
    require(len(types10) == 17, "Expected 17 GL_2(F_7) types on (10, 7, 7)")
    for s, cs in types10:
        ws = [s - cm for cm in cs]
        tk1 = 6 * sum(k10[w][1] for w in ws)
        tk2 = 6 * sum(k10[w][2] for w in ws)
        tk3 = 6 * sum(k10[w][3] for w in ws)

        def s_diag(w_target: int, j_deg: int) -> int:
            cw = ws.count(w_target)
            lin = cw * (k10[0][j_deg] + 5 * k10[w_target][j_deg])
            pair = 0
            if cw >= 2:
                p2 = cw * (cw - 1)
                for w3 in (7, 8, 9, 10):
                    cw3 = ws.count(w3)
                    mult = p2 * (cw - 2) if w3 == w_target else p2 * cw3
                    pair += 57 * mult * k10[w3][j_deg]
            return lin + pair

        lhs = (
            fm["Kraw_1"] * tk1
            + fm["Kraw_2"] * tk2
            + fm["Kraw_3"] * tk3
            + fm["Shell_w7_j2"] * s_diag(7, 2)
            + fm["Shell_w9_j1"] * s_diag(9, 1)
            + fm["Shell_w9_j2"] * s_diag(9, 2)
        )
        require(lhs + 8 * 36 * 49222447 <= 0, f"Farkas inequality violated on type s={s}, c={cs}")

    rhs_const = 57 * (fm["Kraw_1"] * k10[0][1] + fm["Kraw_2"] * k10[0][2] + fm["Kraw_3"] * k10[0][3])
    max_L = Fraction(rhs_const, 57 * 36 * 49222447)
    max_M = 1 + 6 * max_L
    require(max_L == Fraction(lv2["max_1d_lines_bound"]), "[10,4,7]_7 max_L mismatch")
    require(max_M == Fraction(lv2["three_point_size_upper_bound"]) and max_M < 2401, "[10,4,7]_7 max_M mismatch")


def run_adversarial_mutant_suite(base_cert: dict[str, object]) -> dict[str, int]:
    """20-mutant adversarial R5 test suite: 100% kill rate required."""
    killed = 0
    total = 0

    def expect_kill(fn, label: str) -> None:
        nonlocal killed, total
        total += 1
        try:
            fn()
        except VerificationError:
            killed += 1
            return
        raise VerificationError(f"Adversarial mutant SURVIVED: {label}")

    mutators = [
        ("corrupt_schema", lambda m: m.__setitem__("schema_version", "bad-v0")),
        ("false_step3_7x_equality", lambda m: m["pillar1_qs_slack_escape_law"].__setitem__("step3_growth_ratio_56_over_55", "7")),
        ("flip_top56_positive", lambda m: m["pillar1_qs_slack_escape_law"].__setitem__("lifted_top_weight_55_to_56_negative_obstruction", "20422967058/277")),
        ("corrupt_n54_primal", lambda m: m["pillar1_qs_slack_escape_law"]["step1_escape_n54"]["primal_cleared_int"].__setitem__("54", "0")),
        ("corrupt_n56_dual_a0", lambda m: m["pillar1_qs_slack_escape_law"]["step3_breakdown_n56"]["dual_krawtchouk_coeffs_int"].__setitem__(0, "550823701")),
        ("force_f43_nonpositive_claim", lambda m: validate_certificate_payload_forbid_43_test(m)),
        ("corrupt_54_cut_opt", lambda m: m["pillar2_residual_punctured_54_10_39_wall_break"]["punctured_delsarte_54_no43"].__setitem__("optimum", "282475250")),
        ("corrupt_f43_value", lambda m: m["pillar2_residual_punctured_54_10_39_wall_break"].__setitem__("root_split_f_at_43", "-1")),
        ("corrupt_11_9_3_opt", lambda m: m["pillar2_residual_punctured_54_10_39_wall_break"]["residual_11_9_3_delsarte_exclusion"].__setitem__("optimum", "40353607")),
        ("corrupt_hamming_ball", lambda m: m["pillar2_residual_punctured_54_10_39_wall_break"].__setitem__("hamming_1ball_volume_at_n11", "49")),
        ("corrupt_margin", lambda m: m["pillar2_residual_punctured_54_10_39_wall_break"].__setitem__("cross_multiplied_integer_margin", "0")),
        ("corrupt_genus2_G_entry", lambda m: m["pillar3_genus2_16_9_6_and_55_residual_classification"]["genus2_16_9_6_code"]["generator_9x16"][0].__setitem__(0, 2)),
        ("corrupt_genus2_H_entry", lambda m: m["pillar3_genus2_16_9_6_and_55_residual_classification"]["genus2_16_9_6_code"]["parity_check_7x16"][0].__setitem__(7, 0)),
        ("corrupt_genus2_A6", lambda m: m["pillar3_genus2_16_9_6_and_55_residual_classification"]["genus2_16_9_6_code"]["primal_weight_enumerator"].__setitem__("6", "438")),
        ("corrupt_genus2_B8", lambda m: m["pillar3_genus2_16_9_6_and_55_residual_classification"]["genus2_16_9_6_code"]["dual_weight_enumerator"].__setitem__("8", "606")),
        ("corrupt_genus2_min_cw", lambda m: m["pillar3_genus2_16_9_6_and_55_residual_classification"]["genus2_16_9_6_code"]["explicit_weight6_codeword"].__setitem__(0, 0)),
        ("corrupt_9_3_7_bound", lambda m: m["pillar4_3pt_terwilliger_gl2_hierarchy_and_55_obstruction"]["level1_gl2_wall_break_9_3_7"].__setitem__("three_point_upper_bound", "216")),
        ("corrupt_9_3_7_sub_mult", lambda m: m["pillar4_3pt_terwilliger_gl2_hierarchy_and_55_obstruction"]["level1_gl2_wall_break_9_3_7"].__setitem__("subspace_cut_multiplier", "0")),
        ("corrupt_10_4_7_shell_mult", lambda m: m["pillar4_3pt_terwilliger_gl2_hierarchy_and_55_obstruction"]["level2_shell_gram_wall_break_10_4_7"]["farkas_multipliers_int"].__setitem__("Shell_w7_j2", "0")),
    ]

    def validate_certificate_payload_forbid_43_test(m: dict[str, object]) -> None:
        # Claiming the degree-7 root-split polynomial works WITHOUT A_43 = 0 (i.e. on all w=39..54) MUST fail!
        verify_lp_record(
            m["pillar2_residual_punctured_54_10_39_wall_break"]["punctured_delsarte_54_no43"],  # type: ignore[index]
            list(range(39, 55)),
        )

    for label, fn_mut in mutators:
        def _run(f=fn_mut) -> None:
            mc = copy.deepcopy(base_cert)
            res = f(mc)
            if res is None:
                validate_certificate_payload(mc, full_dual_enum=False)

        expect_kill(_run, label)

    expect_kill(lambda: json.loads('{"x": 1.25}', parse_float=reject_float), "float_token_injection")
    require(killed == 20 and total == 20, f"Expected 20/20 mutants killed, got {killed}/{total}")
    return {"mutants_total": total, "mutants_killed": killed}


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def verify_pure_init_and_ast_hygiene(study_dir: Path) -> dict[str, int]:
    for py_name in ("verify_gf7_delsarte_wall_break.py", "test_gf7_delsarte_wall_break_independent.py"):
        src = (study_dir / py_name).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=py_name)
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), f"Bare assert forbidden in {py_name}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {py_name}")

    require(
        (study_dir / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0",
        "Toolchain must be leanprover/lean4:v4.36.0",
    )
    manifest = json.loads((study_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    require(manifest.get("packages") == [], "lake-manifest.json packages must be []")

    lean_code = strip_lean_comments_and_strings((study_dir / "GF7DelsarteWallBreak.lean").read_text(encoding="utf-8"))
    forbidden = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\baxiom\b",
        r"\bnative_decide\b",
        r"\bbv_decide\b",
        r"\bClassical\b",
        r"\bpropext\b",
        r"\bQuot\.sound\b",
        r"\bnoncomputable\b",
        r"\bpartial\b",
        r"\bunsafe\b",
        r"\blemma\b",
        r"\bexample\b",
        r"#eval\b",
        r"#reduce\b",
    ]
    for pat in forbidden:
        require(re.search(pat, lean_code) is None, f"Forbidden token {pat} in GF7DelsarteWallBreak.lean")

    token_re = re.compile(
        r"(?m)^\s*(?:(?P<kind>namespace|section|end)\s+(?P<name>[A-Za-z0-9_.']+)"
        r"|(?P<priv>private\s+)?theorem\s+(?P<tname>[A-Za-z0-9_']+))"
    )
    stack: list[tuple[str, str]] = []
    pub_thms: list[str] = []
    priv_thms: list[str] = []
    for m in token_re.finditer(lean_code):
        kind = m.group("kind")
        if kind in ("namespace", "section"):
            for part in m.group("name").split("."):
                stack.append((kind, part))
        elif kind == "end":
            ename = m.group("name")
            for idx in range(len(stack) - 1, -1, -1):
                if stack[idx][1] == ename:
                    del stack[idx:]
                    break
        else:
            ns = [n for k, n in stack if k == "namespace"]
            fq = ".".join(ns + [m.group("tname")])
            if m.group("priv"):
                priv_thms.append(fq)
            else:
                pub_thms.append(fq)

    va_code = strip_lean_comments_and_strings((study_dir / "VerifyAxioms.lean").read_text(encoding="utf-8"))
    va_queries = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", va_code)
    require(va_queries == pub_thms, "VerifyAxioms.lean does not match public theorems 1-to-1")

    ax_lines = [ln.strip() for ln in (study_dir / "axioms_manifest.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(
        ax_lines == [f"'{t}' does not depend on any axioms" for t in pub_thms],
        "axioms_manifest.txt does not certify literal [] axioms for every public theorem",
    )
    return {"public_theorems": len(pub_thms), "private_theorems": len(priv_thms)}


def main() -> int:
    study_dir = Path(__file__).resolve().parent
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(study_dir / "verify_gf7_delsarte_wall_break.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    cert_sha256 = hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest()
    cert = json.loads(proc.stdout, parse_float=reject_float)

    validate_certificate_payload(cert, full_dual_enum=True)
    mutant_stats = run_adversarial_mutant_suite(cert)
    hygiene_stats = verify_pure_init_and_ast_hygiene(study_dir)

    summary = {
        "status": "PASS",
        "excluded_gf7_parameters": ["[54,10,39]", "[55,11,39]", "[56,12,39]", "[9,3,7]", "[10,4,7]"],
        "constructed_residual_code": "[16,9,6]_7 (genus-2 y^2=x^6+1, A_6=432, B_8^perp=612)",
        "mutants_killed": f"{mutant_stats['mutants_killed']}/{mutant_stats['mutants_total']}",
        "lean_public_theorems_zero_axioms": hygiene_stats["public_theorems"],
        "lean_private_theorems": hygiene_stats["private_theorems"],
        "certificate_sha256": cert_sha256,
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
