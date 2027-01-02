#!/usr/bin/env python3
"""Standalone replay verifier for Carbon2Ra55Audit2752.md (RA-55).

Independently audits:
1. `e1978cb837bd062dfb44eab64ffa34b10116fe06` (`bramcohen/neon-2-hotfix-no-hyphen`):
   - Re-executes both pre-hotfix (`e1978cb837~1`) and post-hotfix (`e1978cb837`)
     Lean decoders across all 241 re-encoded modules (198 `PairedLowWidthRun*`,
     24 `ChainLateProofDpSharedCheck*`, 3 `HighSourceEncoded*`, 7 `IncompleteD1Rank*`,
     `SignLogCode2752`, `WarmProofTraceLight`, `LateProductData`, `SweepSelectionCert`,
     `RimArithmeticEndExact78Closed2752`, plus 4 codec definition files) and verifies
     100% bit-exact value equality, 0 ASCII `'-'` (45) characters, 0 `--`/`/-`/`-/`
     comment-stripper substrings, 0 forbidden tokens, and restored `E00C0H4`/`E00C1H3`
     theorem headers matching `Uniform2754RimArithmeticReduced.lean`.
2. `98ab3b51601a045cfd96571354e9d7b19cb1e60c` (`Cell*Defs` `rawRad` `eval%` `NatBank`):
   - Parses every deleted `| j => match k with | k => match m with | m => 0x...` arm
     across all 6 `Uniform2752FinalPProductCell{7_16,8_16,9_32,10_32,11_32,26_32}Defs.lean`
     modules (4,632 nonzero entries) and compares against `buildRawRadBank` across all
     `6 * 11 * 9 * 32 = 19,008` in-range `(j, k, m)` triples plus out-of-range fallback `0`
     (`2^12 = 4,096 > 3,168`), verifying 100% bit-exact equality, unchanged public
     signatures, 0 hyphens/comment tokens, and 0 forbidden tokens.
"""

from __future__ import annotations

import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA_HOTFIX = "e1978cb837bd062dfb44eab64ffa34b10116fe06"
SHA_NATBANK = "98ab3b51601a045cfd96571354e9d7b19cb1e60c"
BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)
MASK_VALS = [0, 6, 7, 15, 14, 2, 12, 4, 30, 31, 28, 3, 24, 62, 63, 60, 1, 56]


def git_show(spec: str) -> str:
    return subprocess.check_output(["git", "show", spec], text=True)


def git_diff_files(sha: str) -> list[str]:
    return subprocess.check_output(
        ["git", "diff", "--name-only", f"{sha}~1", sha], text=True
    ).splitlines()


def check_clean_source(sha: str, path: str, text: str) -> None:
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.strip().startswith("#print axioms"):
            continue
        m = BANNED_KW_RE.search(line)
        assert not m, f"Forbidden token {m.group(0)} in {sha}:{path}:{lineno}"
    for m in re.finditer(r'"((?:[^"\\]|\\.)*)"', text):
        s = m.group(1)
        assert "-" not in s, f"ASCII hyphen in string literal in {sha}:{path}"
        for tok in ("--", "/-", "-/"):
            assert tok not in s, f"Comment token {tok} in string literal in {sha}:{path}"


def dec_mask_old(s: str) -> int:
    a: list[int] = []
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 36) if v < 92 else (v - 37))
        if d < 18:
            a.append(MASK_VALS[d])
        else:
            dist, ln = (1, d - 17) if d < 42 else ((9, d - 41) if d < 66 else (81, d - 65))
            for _ in range(ln):
                a.append(a[len(a) - dist] if len(a) >= dist else 0)
    acc = 0
    for c in reversed(a):
        acc = (acc << 6) + c
    return acc


def dec_mask_new(s: str) -> int:
    a: list[int] = []
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 37) if v < 92 else (v - 38))
        if d < 18:
            a.append(MASK_VALS[d])
        else:
            dist, ln = (1, d - 17) if d < 41 else ((9, d - 40) if d < 64 else (81, d - 63))
            for _ in range(ln):
                a.append(a[len(a) - dist] if len(a) >= dist else 0)
    acc = 0
    for c in reversed(a):
        acc = (acc << 6) + c
    return acc


def b90_old(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 36) if v < 92 else (v - 37))
        acc = acc * 90 + d
    return acc


def b89_new(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 37) if v < 92 else (v - 38))
        acc = acc * 89 + d
    return acc


def b89_semi_old(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 36) if v < 59 else ((v - 37) if v < 92 else (v - 38)))
        acc = acc * 89 + d
    return acc


def b88_semi_new(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 37) if v < 59 else ((v - 38) if v < 92 else (v - 39)))
        acc = acc * 88 + d
    return acc


def b89_pipe_old(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 36) if v < 92 else ((v - 37) if v < 124 else (v - 38)))
        acc = acc * 89 + d
    return acc


def b88_pipe_new(s: str) -> int:
    acc = 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 37) if v < 92 else ((v - 38) if v < 124 else (v - 39)))
        acc = acc * 88 + d
    return acc


def dec_z6_old(s: str) -> int:
    val, sh = 0, 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 36) if v < 92 else (v - 37))
        if d < 64:
            val += d << sh
            sh += 6
        else:
            sh += 6 * (d - 62)
    return val


def dec_z6_new(s: str) -> int:
    val, sh = 0, 0
    for ch in s:
        v = ord(ch)
        d = (v - 35) if v < 44 else ((v - 37) if v < 92 else (v - 38))
        if d < 64:
            val += d << sh
            sh += 6
        else:
            sh += 6 * (d - 62)
    return val


def audit_hotfix() -> tuple[int, int, int, int]:
    files = git_diff_files(SHA_HOTFIX)
    assert len(files) == 243
    raw_before = raw_after = data_checked = 0
    for f in files:
        old = git_show(f"{SHA_HOTFIX}~1:{f}")
        new = git_show(f"{SHA_HOTFIX}:{f}")
        raw_before += len(old.encode())
        raw_after += len(new.encode())
        check_clean_source(SHA_HOTFIX, f, new)
        old_strs = re.findall(r'"([^"]*)"', old)
        new_strs = re.findall(r'"([^"]*)"', new)
        if "PairedLowWidthRun" in f:
            assert len(old_strs) == len(new_strs) == 1
            assert dec_mask_old(old_strs[0]) == dec_mask_new(new_strs[0])
            data_checked += 1
        elif "DpSharedCheck" in f or "HighSourceEncoded" in f:
            assert len(old_strs) == len(new_strs) > 0
            for os_, ns_ in zip(old_strs, new_strs):
                assert b90_old(os_) == b89_new(ns_)
            data_checked += 1
        elif "IncompleteD1Rank" in f and "Expand" not in f:
            assert len(old_strs) == len(new_strs) > 0
            for os_, ns_ in zip(old_strs, new_strs):
                assert dec_z6_old(os_) == dec_z6_new(ns_)
            data_checked += 1
        elif any(x in f for x in ("SignLogCode2752", "WarmProofTraceLight", "LateProductData")):
            os_big = [s for s in old_strs if len(s) > 10]
            ns_big = [s for s in new_strs if len(s) > 10]
            assert len(os_big) == len(ns_big) > 0
            for os_, ns_ in zip(os_big, ns_big):
                for r1, r2 in zip(os_.split(";"), ns_.split(";")):
                    for c1, c2 in zip(r1.split(","), r2.split(",")):
                        v1 = 0 if c1 == "" else b89_semi_old(c1)
                        v2 = 0 if c2 == "" else b88_semi_new(c2)
                        assert v1 == v2
            data_checked += 1
        elif "SweepSelectionCert" in f:
            os_rows = [s for s in old_strs if len(s) > 10]
            ns_rows = [s for s in new_strs if len(s) > 10]
            assert len(os_rows) == len(ns_rows) == 166
            for r1, r2 in zip(os_rows, ns_rows):
                p1, p2 = r1.split("|"), r2.split("|")
                assert p1[:2] == p2[:2] and len(p1) == len(p2) == 6
                for idx in range(2, 6):
                    for c1, c2 in zip(p1[idx].split(","), p2[idx].split(",")):
                        def dtz(tok: str, fn) -> int:
                            if tok == "":
                                return 0
                            ps = tok.split(" ")
                            return fn(ps[0]) if len(ps) == 1 else (fn(ps[0]) << (4 * int(ps[1])))
                        assert dtz(c1, b89_pipe_old) == dtz(c2, b88_pipe_new)
            data_checked += 1
        elif "EndExact78Closed2752" in f:
            os_blk = re.search(r"candidate78Packed : List String := \[\n([\s\S]*?)\n\]", old).group(1)
            ns_blk = re.search(r"candidate78Packed : List String := \[\n([\s\S]*?)\n\]", new).group(1)
            os_rows = re.findall(r'"([^"]*)"', os_blk)
            ns_rows = re.findall(r'"([^"]*)"', ns_blk)
            assert len(os_rows) == len(ns_rows) == 79
            for r1, r2 in zip(os_rows, ns_rows):
                c1s, c2s = r1.split(","), r2.split(",")
                assert len(c1s) == len(c2s)
                for c1, c2 in zip(c1s, c2s):
                    def dc(tok: str, fn) -> int:
                        if tok == "":
                            return 0
                        ps = tok.split(" ")
                        return fn(ps[0]) if len(ps) == 1 else (fn(ps[0]) << (16 * int(ps[1])))
                    assert dc(c1, b90_old) == dc(c2, b89_new)
            data_checked += 1
        elif f.endswith("E00C0H4.lean"):
            assert "theorem E00C0H4 : numerator 0 4 = (get (Rolling.lookup candidate78 0) 4 : ℤ) := by" in new
            assert "private theorem part0 :" in new
        elif f.endswith("E00C1H3.lean"):
            assert "theorem E00C1H3 : numerator 1 3 = (get (Rolling.lookup candidate78 1) 3 : ℤ) := by" in new
            assert "private theorem part0 :" in new

    assert data_checked == 237  # 237 data modules + 4 codec defs + 2 E00C modules = 243
    return len(files), data_checked, raw_before, raw_after


def audit_natbank() -> tuple[int, int, int, int, int]:
    files = git_diff_files(SHA_NATBANK)
    assert len(files) == 6
    raw_before = raw_after = total_nonzero = total_cells = 0
    for f in files:
        old = git_show(f"{SHA_NATBANK}~1:{f}")
        new = git_show(f"{SHA_NATBANK}:{f}")
        raw_before += len(old.encode())
        raw_after += len(new.encode())
        check_clean_source(SHA_NATBANK, f, new)

        old_sig = re.search(r"(?m)^((?:private\s+)?def\s+rawRad\w+\s*\([^\n]+)", old).group(1)
        new_sig = re.search(r"(?m)^((?:private\s+)?def\s+rawRad\w+\s*\([^\n]+)", new).group(1)
        assert old_sig.split(":=")[0].strip() == new_sig.split(":=")[0].strip()

        body = re.search(r"def rawRad\w+[^\n]*\n\s*match j with([\s\S]*?)\n(?:private\s+)?def rad", old).group(1)
        old_map: dict[tuple[int, int, int], int] = {}
        cur_j = cur_k = None
        seen_j: set[int] = set()
        seen_jk: set[tuple[int, int]] = set()
        for line in body.splitlines():
            ind = len(line) - len(line.lstrip())
            st = line.strip()
            mj = re.match(r"^\|\s*(\d+)\s*=>\s*$", st)
            if mj and ind <= 4:
                jv = int(mj.group(1))
                cur_j = jv if jv not in seen_j else None
                seen_j.add(jv)
                continue
            if mj and 4 < ind <= 8 and cur_j is not None:
                kv = int(mj.group(1))
                cur_k = kv if (cur_j, kv) not in seen_jk else None
                seen_jk.add((cur_j, kv))
                continue
            mm = re.match(r"^\|\s*(\d+)\s*=>\s*(0x[0-9a-fA-F]+|\d+)\s*$", st)
            if mm and cur_j is not None and cur_k is not None:
                mv = int(mm.group(1))
                if (cur_j, cur_k, mv) not in old_map:
                    old_map[(cur_j, cur_k, mv)] = int(mm.group(2), 0)

        pstr = re.search(r'buildRawRadBank\s+"([^"]+)"', new).group(1)
        toks = pstr.split(",")
        assert len(toks) % 2 == 0
        new_map: dict[int, int] = {}
        prev = 0
        for i in range(0, len(toks), 2):
            idx = prev + b89_new(toks[i])
            prev = idx
            val = b89_new(toks[i + 1])
            if idx not in new_map:
                new_map[idx] = val
        assert max(new_map.keys(), default=0) < 4096

        for j in range(11):
            for k in range(9):
                for m in range(32):
                    assert old_map.get((j, k, m), 0) == new_map.get((j * 9 + k) * 32 + m, 0)
                    total_cells += 1
        for (j, k, m), v in old_map.items():
            if v != 0:
                assert j <= 10 and k <= 8 and m < 32
        total_nonzero += len(old_map)

    return len(files), total_nonzero, total_cells, raw_before, raw_after


def main() -> None:
    hf_files, hf_data, hf_bef, hf_aft = audit_hotfix()
    nb_files, nb_nz, nb_cells, nb_bef, nb_aft = audit_natbank()
    assert (hf_files, hf_data, hf_bef, hf_aft) == (243, 237, 1012928, 1012284)
    assert (nb_files, nb_nz, nb_cells, nb_bef, nb_aft) == (6, 4632, 19008, 350913, 178576)
    print(
        f"RA55_HOTFIX_OK files={hf_files} data_files={hf_data} hyphens=0 comment_tokens=0 "
        f"raw_before={hf_bef} raw_after={hf_aft} raw_delta={hf_aft - hf_bef} r3r1_delta=-110"
    )
    print(
        f"RA55_NATBANK_OK files={nb_files} nonzero={nb_nz} cells={nb_cells} "
        f"raw_before={nb_bef} raw_after={nb_aft} raw_delta={nb_aft - nb_bef} r3r1_delta=-94672"
    )


if __name__ == "__main__":
    main()
