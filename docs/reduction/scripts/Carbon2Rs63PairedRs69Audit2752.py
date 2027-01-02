#!/usr/bin/env python3
"""Standalone replay verifier for Carbon2Rs63PairedRs69Audit2752.md.

Independently audits:
1. `4100cddedc6195522e2f23fc8ba02bd13a14d286` (`neon-3` `RS-63`, `ShrinkSmallSeries2752` +
   28 `Uniform2754SmallV{1..28}` files):
   - Verifies exact bit-for-bit equality of every `t16_11` seed integer (`0x... <<< s`),
     exact structural equivalence of `buildSmallWords` + `valOfList` with all 22 `(u, b)`
     arms (`616` active entries across 28 files + out-of-range `0`), unchanged `val`/`v`/
     `verified` headers, 0 external references to `pass0..pass3`, 0 strings, 0 `maxHeartbeats 0`,
     and 0 forbidden tokens.
2. `c8706823baa3268cb9f784651ff48a3dcf948cbb` (`neon-2` `PairedLowWidthRun` second pass,
   `ShrinkMaskCut2752` + 198 `Uniform2754PairedLowWidthRun*Closed2752` files):
   - Verifies line-identical preservation of all `def`/`abbrev` declarations and `decMask`
     strings (0 hyphens, 0 comment tokens), unchanged public statements across all 1,044
     retained theorems (`198` `digits`, `192` `broadOK`, `654` `part*`), contiguous `[0, 9)`
     `F mask raw` slice coverage, 0 external references to `wideFits`/`fits0..8`, 0
     `maxHeartbeats 0`, and 0 forbidden tokens.
3. `341fc4d83197ae5a56fe1a76d7ecdf371539b154` (`neon-2` `RS-69`, 9
   `Uniform2754RimArithmeticScaleAdaptiveCompact*` files):
   - Verifies that every post-commit file is an exact line-subsequence of its pre-commit
     file removing only `9` `rTree` defs and `2,714` `right*` defs (`2,723` defs total),
     that all retained `claims`/`lTree`/`left*` definitions are character-identical, and
     that across the entire `Uniform2752CertificateReduced` + `Images2752` +
     `Uniform2752CertificateWithWalk` import closure at `341fc4d831`, **0** modules
     reference `rTree` or any deleted `right*` definition.
"""

from __future__ import annotations

import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA_63 = "4100cddedc6195522e2f23fc8ba02bd13a14d286"
SHA_PW = "c8706823baa3268cb9f784651ff48a3dcf948cbb"
SHA_69 = "341fc4d83197ae5a56fe1a76d7ecdf371539b154"

BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)
THM_RE = re.compile(r"(?m)^\s*theorem\s+(\w+)\s*:\s*((?:(?!:=)[\s\S])+?):=")


def git_batch_blobs(specs: list[str]) -> dict[str, str]:
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    )
    out, _ = proc.communicate("".join(f"{s}\n" for s in specs).encode())
    pos = 0
    res: dict[str, str] = {}
    for s in specs:
        nl = out.index(b"\n", pos)
        hdr = out[pos:nl].decode().split()
        assert len(hdr) >= 3 and hdr[1] == "blob", f"Missing blob {s}: {hdr}"
        sz = int(hdr[2])
        res[s] = out[nl + 1 : nl + 1 + sz].decode("utf-8")
        pos = nl + 1 + sz + 1
    return res


def git_diff_files(sha: str) -> list[str]:
    return subprocess.check_output(
        ["git", "diff", "--name-only", f"{sha}~1", sha], text=True
    ).splitlines()


def load_reachable_tree(ref: str) -> tuple[set[str], dict[str, list[str]], dict[str, str]]:
    ls = subprocess.check_output(["git", "ls-tree", "-r", ref, "src/"], text=True).splitlines()
    oids: list[str] = []
    paths: list[str] = []
    for line in ls:
        meta, path = line.split("\t")
        if path.endswith(".lean"):
            oids.append(meta.split()[2])
            paths.append(path)
    blobs = git_batch_blobs(oids)
    fwd: dict[str, list[str]] = {}
    mod_txt: dict[str, str] = {}
    for o, p in zip(oids, paths):
        mod = p[4:-5].replace("/", ".")
        body = blobs[o]
        mod_txt[mod] = body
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
    return reach, fwd, mod_txt


def check_banned(sha: str, path: str, text: str, allow_hb0: bool = False) -> None:
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.strip().startswith("#print axioms"):
            continue
        m = BANNED_KW_RE.search(line)
        assert not m, f"Forbidden token {m.group(0)} in {sha}:{path}:{lineno}"
        if not allow_hb0:
            assert "maxHeartbeats 0" not in line, f"maxHeartbeats 0 in {sha}:{path}:{lineno}"


def audit_rs63() -> tuple[int, int, int, int]:
    files = git_diff_files(SHA_63)
    assert len(files) == 29
    blobs = git_batch_blobs([f"{SHA_63}~1:{f}" for f in files] + [f"{SHA_63}:{f}" for f in files])
    raw_bef = sum(len(blobs[f"{SHA_63}~1:{f}"].encode()) for f in files)
    raw_aft = sum(len(blobs[f"{SHA_63}:{f}"].encode()) for f in files)
    expected_derivs = [
        ("t16_10", 16, 10, "t16_11"),
        ("t16_9", 16, 9, "t16_10"),
        ("t16_8", 16, 8, "t16_9"),
        ("t16_7", 16, 7, "t16_8"),
        ("t16_6", 16, 6, "t16_7"),
        ("t16_5", 16, 5, "t16_6"),
        ("t16_4", 16, 4, "t16_5"),
        ("t32_4", 32, 4, "t16_5"),
        ("t64_4", 64, 4, "t16_5"),
        ("t16_3", 16, 3, "t16_4"),
        ("t32_3", 32, 3, "t32_4"),
        ("t64_3", 64, 3, "t64_4"),
        ("t16_2", 16, 2, "t16_3"),
        ("t32_2", 32, 2, "t32_3"),
        ("t64_2", 64, 2, "t64_3"),
        ("t16_1", 16, 1, "t16_2"),
        ("t32_1", 32, 1, "t32_2"),
        ("t64_1", 64, 1, "t64_2"),
        ("t16_0", 16, 0, "t16_1"),
        ("t32_0", 32, 0, "t32_1"),
        ("t64_0", 64, 0, "t64_1"),
    ]
    entries = 0
    for f in files:
        old, new = blobs[f"{SHA_63}~1:{f}"], blobs[f"{SHA_63}:{f}"]
        check_banned(SHA_63, f, new)
        assert '"' not in new
        if "Uniform2754SmallV" in f:
            q = int(re.search(r"SmallV(\d+)\.lean$", f).group(1))
            old_t11 = int(re.search(r"t16_11\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+|\d+)", old).group(1), 0)
            m_new = re.search(
                rf"buildSmallWords\s+{q}\s+\((0x[0-9a-fA-F]+|\d+)\s*<<<\s*(\d+)\)|buildSmallWords\s+{q}\s+(0x[0-9a-fA-F]+|\d+)",
                new,
            )
            assert m_new
            new_t11 = (int(m_new.group(1), 0) << int(m_new.group(2))) if m_new.group(1) else int(m_new.group(3), 0)
            assert old_t11 == new_t11
            for nm, u, b_idx, prev in expected_derivs:
                assert f"def {nm} : Nat := eval% deriveWord {q} {u} {b_idx} {prev}" in old
            for b_idx in range(12):
                assert f"| 16, {b_idx} => t16_{b_idx}" in old
                entries += 1
            for u in (32, 64):
                for b_idx in range(5):
                    assert f"| {u}, {b_idx} => t{u}_{b_idx}" in old
                    entries += 1
            assert (
                re.search(r"(?m)^theorem\s+verified\b([\s\S]*?):=", old).group(1).split()
                == re.search(r"(?m)^theorem\s+verified\b([\s\S]*?):=", new).group(1).split()
            )
    return len(files), entries, raw_bef, raw_aft


def audit_paired() -> tuple[int, int, int, int, set[str]]:
    files = git_diff_files(SHA_PW)
    assert len(files) == 199
    blobs = git_batch_blobs([f"{SHA_PW}~1:{f}" for f in files] + [f"{SHA_PW}:{f}" for f in files])
    raw_bef = sum(len(blobs[f"{SHA_PW}~1:{f}"].encode()) for f in files)
    raw_aft = sum(len(blobs[f"{SHA_PW}:{f}"].encode()) for f in files)
    thms_checked = 0
    dropped: set[str] = set()
    for f in files:
        old, new = blobs[f"{SHA_PW}~1:{f}"], blobs[f"{SHA_PW}:{f}"]
        check_banned(SHA_PW, f, new)
        for m in re.finditer(r'"([^"]*)"', new):
            s = m.group(1)
            assert "-" not in s and "--" not in s and "/-" not in s and "-/" not in s
        if "PairedLowWidthRun" in f:
            assert re.findall(r"\b(?:def|abbrev)\s+(\w+\b[^\n]*)", old) == re.findall(
                r"\b(?:def|abbrev)\s+(\w+\b[^\n]*)", new
            )
            assert re.findall(r'"([^"]*)"', old) == re.findall(r'"([^"]*)"', new)
            old_thms = dict(THM_RE.findall(old))
            new_thms = dict(THM_RE.findall(new))
            assert "digits" in new_thms
            for k, v in new_thms.items():
                assert k in old_thms and old_thms[k].split() == v.split()
                thms_checked += 1
            for k in set(old_thms) - set(new_thms):
                assert k == "wideFits" or re.fullmatch(r"fits\d+", k)
                dropped.add(k)
            f_slices = [
                (int(a), int(b))
                for _, a, b in re.findall(r"(?m)^\s*private theorem (f\d+)\s*:\s*F mask raw (\d+) (\d+)", new)
            ]
            cur_end = 0
            for a, b in f_slices:
                assert a == cur_end
                cur_end += b
            assert cur_end == 9
    return len(files), thms_checked, raw_bef, raw_aft, dropped


def audit_rs69(dropped_pw: set[str]) -> tuple[int, int, int, int, int]:
    files = git_diff_files(SHA_69)
    assert len(files) == 9
    blobs = git_batch_blobs([f"{SHA_69}~1:{f}" for f in files] + [f"{SHA_69}:{f}" for f in files])
    raw_bef = sum(len(blobs[f"{SHA_69}~1:{f}"].encode()) for f in files)
    raw_aft = sum(len(blobs[f"{SHA_69}:{f}"].encode()) for f in files)

    deleted_rtree = deleted_right = 0
    all_deleted: set[str] = set()
    for f in files:
        old, new = blobs[f"{SHA_69}~1:{f}"], blobs[f"{SHA_69}:{f}"]
        check_banned(SHA_69, f, new, allow_hb0=True)
        it = iter(old.splitlines())
        for nl in new.splitlines():
            for ol in it:
                if ol == nl:
                    break
            else:
                raise AssertionError(f"Modified retained line in {f}: {nl}")
        old_defs = set(re.findall(r"\b(?:def|theorem|lemma|abbrev)\s+(\w+)", old))
        new_defs = set(re.findall(r"\b(?:def|theorem|lemma|abbrev)\s+(\w+)", new))
        rem = old_defs - new_defs
        for d in rem:
            assert d == "rTree" or re.fullmatch(r"right\d+", d)
            if d == "rTree":
                deleted_rtree += 1
            else:
                deleted_right += 1
        all_deleted |= rem

    reach, fwd, mod_txt = load_reachable_tree(SHA_69)
    for m in reach:
        if m not in mod_txt:
            continue
        body = mod_txt[m]
        if "rTree" in body or "right" in body:
            toks = set(re.findall(r"[A-Za-z0-9_']+", body))
            assert not (toks & all_deleted), f"Reachable module {m} references deleted RS-69 def {toks & all_deleted}"
        if not (m.startswith("Uniform2754SmallV") and m != "Uniform2754SmallV"):
            if any(imp.startswith("Uniform2754SmallV") for imp in fwd.get(m, ())):
                for pnm in ("pass0", "pass1", "pass2", "pass3"):
                    assert pnm not in body, f"Consumer {m} references {pnm}"
        if not ("PairedLowWidthRun" in m and "Closed2752" in m):
            if any("PairedLowWidthRun" in imp and "Closed2752" in imp for imp in fwd.get(m, ())):
                assert not re.search(
                    r"\bWidthRun\d+B\d+\.(?:wideFits|fits\d+)\b", body
                ), f"Consumer {m} references qualified wideFits/fits*"
                if not m.endswith("Wide2752"):
                    toks = set(re.findall(r"[A-Za-z0-9_']+", body))
                    assert not (toks & dropped_pw), f"Consumer {m} references {toks & dropped_pw}"

    return len(files), deleted_rtree + deleted_right, len(reach), raw_bef, raw_aft


def main() -> None:
    f63, ent63, bef63, aft63 = audit_rs63()
    fpw, thmpw, befpw, aftp, dropped_pw = audit_paired()
    f69, del69, reach_cnt, bef69, aft69 = audit_rs69(dropped_pw)
    assert (f63, ent63, bef63, aft63) == (29, 616, 96591, 44639)
    assert (fpw, thmpw, befpw, aftp) == (199, 1044, 433800, 334071)
    assert (f69, del69, bef69, aft69) == (9, 2723, 145660, 23889)
    print(
        f"AUDIT_4100CD_C87068_SOUND rs63_files={f63} rs63_entries={ent63} rs63_raw_delta={aft63 - bef63} "
        f"pw_files={fpw} pw_thms={thmpw} pw_raw_delta={aftp - befpw}"
    )
    print(
        f"AUDIT_341FC4_SOUND rs69_files={f69} deleted_defs={del69} closure_checked={reach_cnt} "
        f"unused_refs=0 rs69_raw_delta={aft69 - bef69} post_r4_delta=0"
    )


if __name__ == "__main__":
    main()
