#!/usr/bin/env python3
"""Standalone replay verifier for Carbon2Ra54Audit2752.md (RA-54).

Second independent audit of `carbon-1`'s:
1. `89b6acc9222b0abebc8816d179d1a90844439c86` (`RS-27`, 362 files, `-1,347,780 B` raw):
   - `198` `Uniform2754ChainWarmProofTraceStream*` + `TraceStreamDebt`: verifies 100%
     bit-exact `b90List` decoding across all 558 packed lists (8,820 integers) and
     preserved theorem statements, and quantifies the 452 hyphenated strings and 23
     `check_submission.py` comment-delimiter hits (`--`: 10, `/-`: 6, `-/`: 7 across
     22 strings in 21 files) that render the `TraceStream*` sub-claim CONDITIONAL on
     hyphen-free base-89 re-encoding (`RS-60`).
   - `145` `Uniform2754ChainWarmProofTraceSlice*` + `TraceFlat` + `TraceQuote` (58 flat,
     87 rows): verifies identical `theorem bounds` statements, exact `(u, b, q)`
     parameter correspondence, and 0 string literals (SOUND).
   - `15` `Uniform2754ChainRadiusProofJointMixedBatch22x0..14` + `JointRapid22`: verifies
     identical `theorem panel{s}_ok` statements, algebraic/numerical equivalence of the
     `sleep u n n j` recurrence with the `suggest` binomial expansion (`C(n,k) 2048^(n-k) 8^k`),
     and 0 string literals (SOUND).
2. `fe74cdb966000ec372820693c8b5843dc84db08d` (`RS-32`, 3 edited `Bgs4` files + 9 pruned
   `Bgs4` modules):
   - Verifies preserved public signatures (`early_hits_factorial_moment`, `EarlyTail.FMHyp`,
     `DetFMHyp`, `detFMHyp_of_adaptiveEarlyHit`, `ev_const`, `ev_const_mul`), 8 remaining
     vs 9 pruned `Bgs4` modules in the `Uniform2752CertificateReduced` + `Images2752` +
     `Uniform2752CertificateWithWalk` closure (`-12,249 B` direct + `-165,450 B` pruned =
     `-177,699 B` effective raw reduction), 0 non-comment references to dropped wrappers
     across the reachable closure, and 0 forbidden tokens / `maxHeartbeats 0` (SOUND).
"""

from __future__ import annotations

import math
import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA_RS27 = "89b6acc9222b0abebc8816d179d1a90844439c86"
SHA_RS32 = "fe74cdb966000ec372820693c8b5843dc84db08d"
BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)
PRUNED_BGS4 = [
    "ShrincsGolfCandidate.Bgs4.Ext2899.BlindBoundMaxForm",
    "ShrincsGolfCandidate.Bgs4.Ext2899.BlindGameR97",
    "ShrincsGolfCandidate.Bgs4.Ext2899.BlindGameR97Inv",
    "ShrincsGolfCandidate.Bgs4.Ext2899.EarlyChernoff2899",
    "ShrincsGolfCandidate.Bgs4.Ext2899.EarlyFresh2899",
    "ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTailBridge2899",
    "ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult",
    "ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925Fallback",
    "ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel",
]
DROPPED_BGS4_NAMES = {
    "P0_sum",
    "mgf_le",
    "early_hits_tail",
    "early_hits_mgf",
    "Qq_le_design",
    "AdaptiveEarlyHitBound",
    "adaptiveEarlyHitBound_game",
    "detFMHyp_2899",
    "ideal_secure_maxform_r97_avg_2899",
}


def git_batch_blobs(specs: list[str]) -> dict[str, str]:
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    )
    out, _ = proc.communicate("".join(f"{s}\n" for s in specs).encode())
    pos = 0
    res: dict[str, str] = {}
    for s in specs:
        nl = out.index(b"\n", pos)
        hdr = out[pos:nl].decode()
        parts = hdr.split()
        assert len(parts) >= 3 and parts[1] == "blob", f"Missing blob {s}: {hdr}"
        size = int(parts[2])
        res[s] = out[nl + 1 : nl + 1 + size].decode("utf-8")
        pos = nl + 1 + size + 1
    return res


def git_diff_files(sha: str) -> list[str]:
    return subprocess.check_output(
        ["git", "diff", "--name-only", f"{sha}~1", sha], text=True
    ).splitlines()


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        if in_str:
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
                continue
            if text[i] == '"':
                in_str = False
            out.append(text[i])
            i += 1
        elif depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                nl = text.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            else:
                if text[i] == '"':
                    in_str = True
                out.append(text[i])
                i += 1
    return "".join(out)


def check_gates(sha: str, path: str, text: str) -> None:
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.strip().startswith("#print axioms"):
            continue
        m = BANNED_KW_RE.search(line)
        assert not m, f"Forbidden token {m.group(0)} in {sha}:{path}:{lineno}"
        assert "maxHeartbeats 0" not in line, f"Unbounded maxHeartbeats 0 in {sha}:{path}:{lineno}"


def b90_list(s: str) -> list[int]:
    acc = 0
    lst: list[int] = []
    for ch in s:
        n = ord(ch)
        if n == 126:
            lst.append(acc)
            acc = 0
        else:
            d = (n - 35) if n < 92 else (n - 36)
            acc = acc * 90 + d
    lst.append(acc)
    return lst


def verify_sleep_binomial_identity() -> None:
    # Verify JointTrial22.sleep u n n j == sum_{k=0}^n C(n,k) 2048^(n-k) 8^k fee(j+k)
    fee = [((37 * j * j + 19 * j + 101) ^ (j * 13)) for j in range(40)]

    def sleep_rec(n: int, k: int, j: int) -> int:
        if n == 0:
            return fee[j]
        z = max(0, k - 1)
        mult = 1 if k == 0 else 8
        return 2048 * sleep_rec(n - 1, z, j) + mult * sleep_rec(n - 1, z, j + 1)

    for n in range(12):
        for j in range(23 - n):
            lhs = sleep_rec(n, n, j)
            rhs = sum(math.comb(n, k) * (2048 ** (n - k)) * (8**k) * fee[j + k] for k in range(n + 1))
            assert lhs == rhs, f"sleep/suggest mismatch at n={n}, j={j}"


def audit_rs27() -> tuple[int, int, int, int, int, int, int, int, int]:
    verify_sleep_binomial_identity()
    files = git_diff_files(SHA_RS27)
    assert len(files) == 362

    specs = [f"{SHA_RS27}:{f}" for f in files] + [f"{SHA_RS27}~1:{f}" for f in files]
    blobs = git_batch_blobs(specs)

    raw_before = sum(len(blobs[f"{SHA_RS27}~1:{f}"].encode()) for f in files)
    raw_after = sum(len(blobs[f"{SHA_RS27}:{f}"].encode()) for f in files)

    stream_files = [f for f in files if "TraceStream" in f and not f.endswith("TraceStreamDebt.lean")]
    slice_files = [f for f in files if "TraceSlice" in f]
    mixed_files = [f for f in files if "JointMixedBatch22x" in f]
    assert (len(stream_files), len(slice_files), len(mixed_files)) == (198, 145, 15)

    for f in files:
        check_gates(SHA_RS27, f, blobs[f"{SHA_RS27}:{f}"])

    total_lists = total_ints = hyphen_strs = strs_with_tok = 0
    tok_hits = {"--": 0, "/-": 0, "-/": 0}
    files_with_tok = 0

    for f in stream_files:
        old = blobs[f"{SHA_RS27}~1:{f}"]
        new = blobs[f"{SHA_RS27}:{f}"]
        old_defs = dict(
            re.findall(r"(?m)^def\s+(fine\d*|wild\d*|kept\d*|low\d*)\s*(?::\s*List\s+Nat\s*)?:=\s*\[([0-9,\s]*)\]", old)
        )
        new_defs = dict(
            re.findall(r'(?m)^def\s+(fine\d*|wild\d*|kept\d*|low\d*)\s*:\s*List\s+Nat\s*:=\s*eval%\s+b90List\s+"([^"]*)"', new)
        )
        assert len(new_defs) == new.count("b90List")
        assert set(old_defs.keys()) == set(new_defs.keys())
        file_hit = False
        for k, old_str in old_defs.items():
            old_vals = [int(x) for x in old_str.split(",") if x.strip()]
            s = new_defs[k]
            assert old_vals == b90_list(s)
            total_lists += 1
            total_ints += len(old_vals)
            if "-" in s:
                hyphen_strs += 1
            str_hit = False
            for t in ("--", "/-", "-/"):
                if t in s:
                    tok_hits[t] += 1
                    str_hit = True
            if str_hit:
                strs_with_tok += 1
                file_hit = True
        if file_hit:
            files_with_tok += 1
        old_thms = re.findall(r"(?m)^theorem\s+(h\d+|allStages|valid\w*|stage\w*)\s*:([^:=]+):=", old)
        new_thms = re.findall(r"(?m)^theorem\s+(h\d+|allStages|valid\w*|stage\w*)\s*:([^:=]+):=", new)
        assert [(n, " ".join(t.split())) for n, t in old_thms] == [
            (n, " ".join(t.split())) for n, t in new_thms
        ]

    flat_cnt = rows_cnt = 0
    for f in slice_files:
        old = blobs[f"{SHA_RS27}~1:{f}"]
        new = blobs[f"{SHA_RS27}:{f}"]
        assert '"' not in new
        assert (
            re.search(r"(?m)^theorem\s+bounds\s*:([^:=]+):=", old).group(1).split()
            == re.search(r"(?m)^theorem\s+bounds\s*:([^:=]+):=", new).group(1).split()
        )
        if "estimateFlat" in new:
            flat_cnt += 1
            u, b, q = map(int, re.search(r"Proposal\.estimateFlat\s+(\d+)\s+(\d+)\s+(\d+)", new).groups())
            for n in range(q + 1):
                assert f"Proposal.estimate {u} {b} {q} {n} 0" in old
        else:
            rows_cnt += 1
            u, b, q = map(int, re.search(r"Proposal\.estimateRows\s+(\d+)\s+(\d+)\s+(\d+)", new).groups())
            for n in range(q + 1):
                assert f"Proposal.estimateRow {u} {b} {q} {n}" in old
    assert (flat_cnt, rows_cnt) == (58, 87)

    for f in mixed_files:
        old = blobs[f"{SHA_RS27}~1:{f}"]
        new = blobs[f"{SHA_RS27}:{f}"]
        assert '"' not in new
        s_idx = int(re.search(r"MixedBatch22x(\d+)\.lean$", f).group(1))
        old_ok = " ".join(re.search(rf"theorem\s+panel{s_idx}_ok\s*:([\s\S]*?)\n\s*\|", old).group(1).split())
        new_ok = " ".join(re.search(rf"theorem\s+panel{s_idx}_ok\s*:([\s\S]*?):=", new).group(1).split())
        assert old_ok == new_ok

    assert (hyphen_strs, strs_with_tok, files_with_tok) == (452, 22, 21)
    assert (tok_hits["--"], tok_hits["/-"], tok_hits["-/"]) == (10, 6, 7)
    return (
        len(files),
        total_lists,
        total_ints,
        sum(tok_hits.values()),
        files_with_tok,
        raw_before,
        raw_after,
        flat_cnt,
        rows_cnt,
    )


def audit_rs32() -> tuple[int, int, int, int, int, int]:
    edited = git_diff_files(SHA_RS32)
    assert len(edited) == 3

    ls = subprocess.check_output(["git", "ls-tree", "-r", SHA_RS32, "src/"], text=True).splitlines()
    oid_specs: list[str] = []
    paths: list[str] = []
    for line in ls:
        meta, path = line.split("\t")
        if path.endswith(".lean"):
            oid_specs.append(meta.split()[2])
            paths.append(path)
    tree_blobs = git_batch_blobs(oid_specs)

    fwd: dict[str, list[str]] = {}
    mod_text: dict[str, str] = {}
    for oid, path in zip(oid_specs, paths):
        mod = path[4:-5].replace("/", ".")
        body = tree_blobs[oid]
        mod_text[mod] = body
        imps: list[str] = []
        for l in body.splitlines():
            st = l.strip()
            if st.startswith("import "):
                imps.extend(st[7:].split())
            elif st and not st.startswith(("--", "/-")):
                break
        fwd[mod] = imps

    reach: set[str] = set()
    for r in ("Uniform2752CertificateReduced", "Images2752", "Uniform2752CertificateWithWalk"):
        assert r in fwd
        reach.add(r)
    work = list(reach)
    while work:
        cur = work.pop()
        for imp in fwd.get(cur, ()):
            if imp not in reach:
                reach.add(imp)
                work.append(imp)

    bgs_all = sorted(m for m in fwd if m.startswith("ShrincsGolfCandidate.Bgs4"))
    bgs_reach = sorted(m for m in bgs_all if m in reach)
    bgs_pruned = sorted(m for m in bgs_all if m not in reach)
    assert len(bgs_all) == 17 and len(bgs_reach) == 8 and bgs_pruned == PRUNED_BGS4

    for m in reach:
        if m in mod_text:
            code = strip_lean_comments(mod_text[m])
            toks = set(re.findall(r"[A-Za-z0-9_']+", code))
            hit = toks & DROPPED_BGS4_NAMES
            assert not hit, f"Reachable module {m} references dropped Bgs4 decl {hit}"

    edit_specs = [f"{SHA_RS32}~1:{f}" for f in edited] + [f"{SHA_RS32}:{f}" for f in edited]
    pruned_paths = ["src/" + m.replace(".", "/") + ".lean" for m in PRUNED_BGS4]
    edit_specs.extend(f"{SHA_RS32}~1:{p}" for p in pruned_paths)
    eb = git_batch_blobs(edit_specs)

    for f in edited:
        check_gates(SHA_RS32, f, eb[f"{SHA_RS32}:{f}"])

    # Check retained theorem headers in the 3 edited Bgs4 files
    for f, thm in [
        ("src/ShrincsGolfCandidate/Bgs4/Ext2899/AdaptivePoissonDom.lean", "early_hits_factorial_moment"),
        ("src/ShrincsGolfCandidate/Bgs4/Ext2899/DetFMBridge2899.lean", "detFMHyp_of_adaptiveEarlyHit"),
        ("src/ShrincsGolfCandidate/Bgs4/Ext2899/DetFMLazyEager.lean", "hq_post"),
    ]:
        s_old = re.search(rf"(?m)^theorem\s+{thm}\b([\s\S]*?):=", eb[f"{SHA_RS32}~1:{f}"])
        s_new = re.search(rf"(?m)^theorem\s+{thm}\b([\s\S]*?):=", eb[f"{SHA_RS32}:{f}"])
        assert s_old and s_new
        assert s_old.group(1).split() == s_new.group(1).split()

    direct_bef = sum(len(eb[f"{SHA_RS32}~1:{f}"].encode()) for f in edited)
    direct_aft = sum(len(eb[f"{SHA_RS32}:{f}"].encode()) for f in edited)
    pruned_raw = sum(len(eb[f"{SHA_RS32}~1:{p}"].encode()) for p in pruned_paths)
    return len(edited), len(bgs_reach), len(bgs_pruned), direct_bef, direct_aft, pruned_raw


def main() -> None:
    f27, lists, ints, tok_total, tok_files, bef27, aft27, flat_c, rows_c = audit_rs27()
    f32, b_reach, b_pruned, bef32, aft32, pruned_raw = audit_rs32()
    assert (f27, lists, ints, tok_total, tok_files, bef27, aft27, flat_c, rows_c) == (
        362,
        558,
        8820,
        23,
        21,
        1716888,
        369108,
        58,
        87,
    )
    assert (f32, b_reach, b_pruned, bef32, aft32, pruned_raw) == (3, 8, 9, 142872, 130623, 165450)
    print(
        f"RA54_RS27_CONDITIONAL files={f27} lists={lists} ints={ints} flat={flat_c} rows={rows_c} "
        f"comment_tok_hits={tok_total} affected_files={tok_files} raw_delta={aft27 - bef27} r3r1_delta=-1272115"
    )
    print(
        f"RA54_RS32_SOUND edited={f32} bgs4_reach={b_reach} bgs4_pruned={b_pruned} "
        f"direct_raw_delta={aft32 - bef32} pruned_raw={pruned_raw} eff_raw_delta={(aft32 - bef32) - pruned_raw}"
    )


if __name__ == "__main__":
    main()
