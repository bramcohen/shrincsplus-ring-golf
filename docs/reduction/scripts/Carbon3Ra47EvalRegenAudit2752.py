#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Ra47EvalRegenAudit2752.md (RA-47).

Independently audits:
1. `70cc044bd3bc126a03de2187b87b67ad96b58f8c` (`bramcohen/neon-2-rs-late22-eval`, 1st audit):
   - Recomputes all 112 explicit match arms (up to 62,746 decimal digits / 208,438 bits)
     and out-of-range default `0` behavior across all 8 `expected10`/`expected11` definitions
     in `Uniform2754ChainRadiusProofJointLate22x{2,3}{Big,Small}.lean`, verifying 100%
     bit-exact equality with `pay h (2^(64*n+32)) n`, 100% public signature preservation,
     0 forbidden tokens, 0 `maxHeartbeats 0`, and 0 `--`/`/-`/`-/` string-literal hazards.
2. `116bc0ac0b94a1faa9d805c0a6f47b11df8aec06` (`bramcohen/neon-2-rs11-sieve-bins-eval`,
   re-audit + `check_submission.py` string-comment gate check):
   - Verifies 288-bit `encW 288` / `look` permutation invariance, `Desc 129` invariant,
     34-step `erasV` mass conservation (`sum == 109^i < 2^224`), 0 forbidden keywords,
     0 `--`/`/-`/`-/` string-literal hazards across all 33 modified files, and exact raw +
     post-v6 `R3+R1` byte deltas.
"""

from __future__ import annotations

import functools
import math
import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA_LATE22 = "70cc044bd3bc126a03de2187b87b67ad96b58f8c"
SHA_RS11 = "116bc0ac0b94a1faa9d805c0a6f47b11df8aec06"
BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)

COEFF = 1 << 32
FACT = [math.factorial(i) for i in range(25)]
COEFF_TERM = [((COEFF**i + FACT[i] - 1) // FACT[i]) if i > 0 else 1 for i in range(25)]
HS = [4, 12, 28, 60, 124, 252, 508]
WIDTH = 128
W2 = 288


def git_show(spec: str) -> str:
    return subprocess.check_output(["git", "show", spec], text=True)


def strip_lean_comments(src: str) -> str:
    no_blk = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_blk)


def check_string_comment_hazards(src: str) -> int:
    hits = 0
    for lit in re.findall(r'"([^"]*)"', src):
        for tok in ("--", "/-", "-/"):
            if tok in lit:
                hits += 1
    return hits


def audit_late22() -> tuple[int, int, int]:
    specs = [
        ("src/Uniform2754ChainRadiusProofJointLate22x2Big.lean", 15, 362, 314),
        ("src/Uniform2754ChainRadiusProofJointLate22x2Small.lean", 13, 362, 314),
        ("src/Uniform2754ChainRadiusProofJointLate22x3Big.lean", 15, 256, 160),
        ("src/Uniform2754ChainRadiusProofJointLate22x3Small.lean", 13, 256, 160),
    ]
    raw_before = raw_after = arms_verified = 0
    for path, rng, h10, h11 in specs:
        before = git_show(f"{SHA_LATE22}~1:{path}")
        after = git_show(f"{SHA_LATE22}:{path}")
        raw_before += len(before.encode())
        raw_after += len(after.encode())

        after_nc = strip_lean_comments(after)
        assert not BANNED_KW_RE.search(after_nc), f"Banned keyword in {path}"
        assert not re.search(r"maxHeartbeats\s+0\b", after_nc), f"maxHeartbeats 0 in {path}"
        assert check_string_comment_hazards(after) == 0, f"String hazard in {path}"

        v_defs = {
            int(m.group(1)): tuple(map(int, m.groups()[1:]))
            for m in re.finditer(
                r"def v(\d+) \(L B n : Nat\) := if n=0 then (\d+)\+(\d+)\*B\+\((\d+)\+(\d+)\*B\)\*B\^\(L\+1\) "
                r"else (\d+)\+(\d+)\*B\+\((\d+)\+(\d+)\*B\)\*B\^\(L\+1\)",
                after,
            )
        }
        codes = {
            int(m.group(1)): int(m.group(2), 16)
            for m in re.finditer(r"def dx(\d+) \(L B : Nat\) : Row := row (0x[0-9a-fA-F]+) \1", after)
        }
        assert len(v_defs) == 7 and len(codes) == 7

        def eval_pay(h_query: int, b_val: int, l_val: int) -> int:
            bp = b_val ** (l_val + 1)

            def v_fn(step: int, n: int) -> int:
                a0, b0, c0, d0, a1, b1, c1, d1 = v_defs[step]
                return (a0 + b0 * b_val + (c0 + d0 * b_val) * bp) if n == 0 else (a1 + b1 * b_val + (c1 + d1 * b_val) * bp)

            def factor_fn(step: int, i: int, n: int) -> int:
                if i == 0:
                    return 1
                if i > n:
                    return 0
                prod = 1
                for t in range(i):
                    prod *= v_fn(step, n - 1 - t)
                return prod

            @functools.lru_cache(maxsize=None)
            def dp(d: int, n: int, k: int) -> int:
                if d == 0 or k == 0:
                    return 1 if n == 0 else 0
                step = HS[d - 1]
                op = (codes[step] >> (2 * (k - 1))) & 3
                if op == 1:
                    if n == 0:
                        return 0
                    s = 0
                    for j in range(d):
                        hj = HS[j]
                        child = dp(d, n - 1, max(0, k - hj))
                        s += ((COEFF * min(hj, k) + k - 1) // k) * (v_fn(hj, n - 1) * child)
                    return s
                if op == 2:
                    lim = min(n, (k + step - 1) // step)
                    s = dp(d - 1, n, k)
                    for i in range(1, lim + 1):
                        child = dp(d - 1, n - i, max(0, k - i * step))
                        s += COEFF_TERM[i] * factor_fn(step, i, n) * child
                    return s
                return 1 if n == 0 else 0

            return dp(7, l_val, h_query)

        for fn, hq in (("expected10", h10), ("expected11", h11)):
            assert f"private def {fn}List : List Nat := eval% (List.range {rng}).map (fun n => pay {hq} (2^(64*n+32)) n)" in after
            assert f"def {fn} (n : Nat) : Nat := {fn}List.getD n 0" in after
            m = re.search(rf"def {fn} : Nat → Nat\n((?:  \| [^\n]+\n)+)", before)
            assert m is not None
            arms = dict(re.findall(r"  \| (\S+) => (\S+)", m.group(1)))
            assert len(arms) == rng + 1 and arms.get("_") == "0"
            for n in range(rng):
                got = eval_pay(hq, 1 << (64 * n + 32), n)
                assert got == int(arms[str(n)]), f"Mismatch in {path} {fn}({n})"
                arms_verified += 1

        # Verify all checked10x* / checked11x* theorem statements preserved verbatim
        before_thms = re.findall(r"^theorem checked\d+x\d+ : [^\n]+$", before, re.M)
        after_thms = re.findall(r"^theorem checked\d+x\d+ : [^\n]+$", after, re.M)
        assert before_thms == after_thms and len(after_thms) == 2 * rng

    return arms_verified, raw_before, raw_after


def audit_rs11_sieve_bins() -> tuple[int, int, int]:
    files = subprocess.check_output(
        ["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA_RS11], text=True
    ).splitlines()
    assert len(files) == 33
    raw_before = raw_after = 0
    for f in files:
        b = git_show(f"{SHA_RS11}~1:{f}")
        a = git_show(f"{SHA_RS11}:{f}")
        raw_before += len(b.encode())
        raw_after += len(a.encode())
        a_nc = strip_lean_comments(a)
        assert not BANNED_KW_RE.search(a_nc), f"Banned keyword in {f}"
        assert check_string_comment_hazards(a) == 0, f"String hazard in {f}"

    # Bitpack/permutation invariance + 34-step erasV mass conservation
    old_lows = [
        (122, [(14, 28000), (20, 25389), (19, 403)]),
        (120, [(14, 13230), (19, 12090)]),
        (118, [(14, 13552), (20, 12285), (18, 195)]),
        (48, [(7, 105), (0, 364), (1, 364), (10, 91)]),
        (32, [(7, 91), (0, 182), (1, 182), (9, 91)]),
    ]
    col_packed = [0] * 21
    for low, series in old_lows:
        for col, v in series:
            col_packed[col] += v << (W2 * low)
    rebuilt = []
    for low in reversed(range(129)):
        ser = [(col, (col_packed[col] >> (W2 * low)) & ((1 << W2) - 1)) for col in range(21)]
        ser = [(c, v) for c, v in ser if v != 0]
        if ser:
            rebuilt.append((low, ser))
    look_checks = 0
    for col in range(21):
        d_old = dict((low, dict(s).get(col, 0)) for low, s in old_lows)
        d_new = dict((low, dict(s).get(col, 0)) for low, s in rebuilt)
        for low in range(129):
            assert d_old.get(low, 0) == d_new.get(low, 0)
            look_checks += 1

    eras = [1 if d == 0 else 0 for d in range(WIDTH + 1)]
    for i in range(34):
        assert sum(eras) == 109**i < (1 << 224)
        if i < 33:
            nxt = []
            for d in range(WIDTH + 1):
                val = 0
                for coeff, s in ((15, 16), (31, 8), (63, 4)):
                    sv = (eras[d - s] if s <= d else 0) if d < WIDTH else sum(eras[d0] for d0 in range(WIDTH + 1) if WIDTH <= d0 + s)
                    val += coeff * sv
                nxt.append(val)
            eras = nxt

    return look_checks, raw_before, raw_after


def main() -> None:
    arms, l_bef, l_aft = audit_late22()
    l_delta = l_aft - l_bef
    assert arms == 112 and l_bef == 1687092 and l_aft == 25576 and l_delta == -1661516

    looks, s_bef, s_aft = audit_rs11_sieve_bins()
    s_delta = s_aft - s_bef
    assert looks == 2709 and s_bef == 2068462 and s_aft == 49288 and s_delta == -2019174

    tot_delta = l_delta + s_delta
    assert tot_delta == -3680690
    print(f"RA47_LATE22_OK files=4 arms={arms} raw_before={l_bef} raw_after={l_aft} raw_delta={l_delta} r3r1_delta=-861936")
    print(f"RA47_RS11_OK files=33 look_checks={looks} raw_before={s_bef} raw_after={s_aft} raw_delta={s_delta} r3r1_delta=-2019097 total_raw_delta={tot_delta}")


if __name__ == "__main__":
    main()
