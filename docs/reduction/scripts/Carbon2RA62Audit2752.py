#!/usr/bin/env python3
"""
Reproducible audit script for RA-62:
  - c1142d121e658ed3e7f51ff394b3245403f2ee84 (70 ShrinkTrimB*Slice2752 files)
  - c8706823baa3268cb9f784651ff48a3dcf948cbb (ShrinkMaskCut2752 + 198 PairedLowWidthRun*Closed2752 files)
  - c817754c64f3e0603e728a82fabc42e5ff241ce4 (RS-68: Alias29CachedDefs + 41 Alias29CachedCheck00..40 files)
  - c26fdd40e9722e647e89b288562d571ed2a2e2d5 (RS-62: InteriorPairFastEval2752 + 25 InteriorPairAll75_q4..28 files)
"""
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "generators"))
import Base85PackR3
import MinSyntaxR1

COMMITS = {
    "c1142d121e": "c1142d121e658ed3e7f51ff394b3245403f2ee84",
    "c8706823ba": "c8706823baa3268cb9f784651ff48a3dcf948cbb",
    "c817754c64": "c817754c64f3e0603e728a82fabc42e5ff241ce4",
    "c26fdd40e9": "c26fdd40e9722e647e89b288562d571ed2a2e2d5",
}
FORBID_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|bv_decide|implemented_by|macro|syntax|elab)\b"
)
STR_RE = re.compile(r'"([^"\\]|\\.)*"')
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.M)


def git(*args: str, text: bool = True):
    return subprocess.check_output(["git", "-C", str(REPO), *args], text=text)


def changed_files(sha: str) -> tuple[str, list[str]]:
    parent = git("rev-parse", f"{sha}^").strip()
    files = git("diff-tree", "--no-commit-id", "--name-only", "-r", sha).splitlines()
    return parent, sorted(files)


def blob_str(rev: str, path: str) -> str:
    return git("show", f"{rev}:{path}")


def r1_body_len(raw_bytes: bytes, mod_name: str) -> int:
    text = raw_bytes.decode("utf-8")
    if (
        mod_name not in ("Uniform2752CertificateReduced", "Base85Codec2752")
        and not mod_name.startswith("ShrincsGolf.")
    ):
        text = Base85PackR3.pack_hex_literals(text)[0]
    minified = MinSyntaxR1.minify_source(text, {}, tighten_delims=True)
    lines = [ln for ln in minified.splitlines(keepends=True) if not ln.startswith("import ")]
    return len("".join(lines).encode("utf-8"))


def load_tree_sources(tree_ref: str):
    ls = git("ls-tree", "-r", tree_ref, "src")
    mod_to_sha = {}
    for line in ls.splitlines():
        parts = line.split("\t")
        if len(parts) != 2 or not parts[1].endswith(".lean"):
            continue
        mod = parts[1][len("src/") : -len(".lean")].replace("/", ".")
        mod_to_sha[mod] = parts[0].split()[2]

    unique_shas = list(dict.fromkeys(mod_to_sha.values()))
    proc = subprocess.Popen(
        ["git", "-C", str(REPO), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    out, _ = proc.communicate(("\n".join(unique_shas) + "\n").encode())
    sha_to_bytes = {}
    pos = 0
    n = len(out)
    while pos < n:
        nl = out.index(b"\n", pos)
        sha, _, size_s = out[pos:nl].decode().split()
        size = int(size_s)
        sha_to_bytes[sha] = out[nl + 1 : nl + 1 + size]
        pos = nl + 1 + size + 1

    raw_imports = {}
    for mod, sha in mod_to_sha.items():
        head = sha_to_bytes[sha][:16384].decode("utf-8", errors="replace")
        raw_imports[mod] = IMPORT_RE.findall(head)
    return mod_to_sha, sha_to_bytes, raw_imports


def scan_cleanliness(sha: str, files: list[str]) -> None:
    for f in files:
        if not f.endswith(".lean"):
            continue
        assert not f.startswith("src/ShrincsGolf"), f
        txt = blob_str(sha, f)
        for sm in STR_RE.finditer(txt):
            lit = sm.group(0)
            assert "--" not in lit and "/-" not in lit and "-/" not in lit, (f, lit[:60])
        no_str = STR_RE.sub('""', txt)
        no_com = re.sub(r"/\-.*?\-/", " ", no_str, flags=re.S)
        no_com = re.sub(r"--[^\n]*", " ", no_com)
        m = FORBID_RE.search(no_com)
        assert not m, (f, m.group(0))
        for line in no_com.splitlines():
            ls = line.strip()
            if ls.startswith(("theorem ", "private theorem ", "protected theorem ")):
                assert ":" in ls.split(":=", 1)[0], (f, ls[:80])


def measure_bytes(parent: str, sha: str, files: list[str]) -> tuple[int, int]:
    old_raw = new_raw = old_r1 = new_r1 = 0
    for f in files:
        if not f.endswith(".lean"):
            continue
        mod = f[len("src/") : -len(".lean")].replace("/", ".")
        ob = git("show", f"{parent}:{f}", text=False)
        nb = git("show", f"{sha}:{f}", text=False)
        old_raw += len(ob)
        new_raw += len(nb)
        old_r1 += r1_body_len(ob, mod)
        new_r1 += r1_body_len(nb, mod)
    return new_raw - old_raw, new_r1 - old_r1


def audit_1() -> str:
    sha = COMMITS["c1142d121e"]
    parent, files = changed_files(sha)
    assert len(files) == 70
    scan_cleanliness(sha, files)
    raw_delta, r1_delta = measure_bytes(parent, sha, files)

    chunk_re = re.compile(
        r"^theorem (r(\d+)h(\d+)) : Direct\.cells (\S+) (.+?) (\d+) \[([0-9, ]+)\] = true := by\s+decide \+kernel$",
        re.M,
    )
    row_re = re.compile(
        r"^theorem (r(\d+)) : Direct\.row (\S+) (.+?) (\d+) (\d+) = true :=\s*(.+)$",
        re.M,
    )
    c_re = re.compile(
        r"^private abbrev C \(r : Nat\) \(hs : List Nat\) := Direct\.cells (\S+) (.+?) r hs = true$",
        re.M,
    )

    def parse_ak(expr: str):
        expr = expr.strip()
        while expr.startswith("(") and expr.endswith(")"):
            depth = 0
            ok = True
            for idx, ch in enumerate(expr):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx + 1 < len(expr):
                        ok = False
                        break
            if ok and depth == 0:
                expr = expr[1:-1].strip()
            else:
                break
        if expr == "rfl":
            return []
        mk = re.fullmatch(r"K\s+(\d+)\s+\[([0-9,\s]+)\]\s+\(by decide \+kernel\)", expr)
        if mk:
            return [(int(mk.group(1)), [int(x.strip()) for x in mk.group(2).split(",")])]
        assert expr.startswith("A "), expr[:80]
        rest = expr[2:].strip()
        depth = 0
        split_idx = None
        for idx, ch in enumerate(rest):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    split_idx = idx + 1
                    break
        assert split_idx is not None
        return parse_ak(rest[:split_idx]) + parse_ak(rest[split_idx:].strip())

    total_rows = 0
    total_chunks = 0
    deleted = {}
    for f in files:
        mod = f[4:-5]
        otxt = blob_str(parent, f)
        ntxt = blob_str(sha, f)
        ochunks = chunk_re.findall(otxt)
        assert not chunk_re.findall(ntxt)
        total_chunks += len(ochunks)
        deleted[mod] = {c[0] for c in ochunks}
        cm = c_re.findall(ntxt)
        assert len(cm) == 1
        c_ans, c_cap = cm[0]
        old_map = {
            cname: (int(rs), [int(x.strip()) for x in ls.split(",")])
            for cname, rs, _, ans, cap, r2s, ls in ochunks
            if rs == r2s and ans == c_ans and cap == c_cap
        }
        assert len(old_map) == len(ochunks)
        orows = row_re.findall(otxt)
        nrows = row_re.findall(ntxt)
        assert len(orows) == len(nrows) > 0
        for o, n in zip(orows, nrows):
            assert o[:6] == n[:6] and n[2] == c_ans and n[3] == c_cap
            r_i, len_i = int(n[1]), int(n[5])
            leaves = parse_ak(n[6])
            flat = [x for lr, ll in leaves for x in ll if lr == r_i]
            assert flat == list(range(len_i))
            old_refs = re.findall(r"\br\d+h\d+\b", o[6])
            if len_i == 0:
                assert o[6].strip() == "rfl" and n[6].strip() == "rfl" and not old_refs
            else:
                assert [old_map[rn] for rn in old_refs] == leaves
            total_rows += 1

    m_tree, b_tree, imp_tree = load_tree_sources(sha)
    dangling = 0
    tmods = set(deleted)
    for m, imps in imp_tree.items():
        hits = [i for i in imps if i in tmods]
        if hits:
            txt = b_tree[m_tree[m]].decode("utf-8", errors="replace")
            for hi in hits:
                for dn in deleted[hi]:
                    if re.search(rf"\b{re.escape(dn)}\b", txt):
                        dangling += 1
    assert dangling == 0
    return (
        f"c1142d121e SOUND files={len(files)} rows={total_rows} "
        f"deleted_chunks={total_chunks} dangling_refs={dangling} "
        f"raw_delta={raw_delta} r1_delta={r1_delta}"
    )


def audit_2() -> str:
    sha = COMMITS["c8706823ba"]
    parent, files = changed_files(sha)
    assert len(files) == 199 and "src/ShrinkMaskCut2752.lean" in files
    scan_cleanliness(sha, files)
    raw_delta, r1_delta = measure_bytes(parent, sha, files)
    client_files = [f for f in files if f != "src/ShrinkMaskCut2752.lean"]

    def parse_m(expr: str, f_slices: dict[str, tuple[int, int]]) -> tuple[int, int]:
        expr = expr.strip()
        while expr.startswith("(") and expr.endswith(")"):
            depth = 0
            ok = True
            for idx, ch in enumerate(expr):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx + 1 < len(expr):
                        ok = False
                        break
            if ok and depth == 0:
                expr = expr[1:-1].strip()
            else:
                break
        if expr in f_slices:
            return f_slices[expr]
        assert expr.startswith("M "), expr
        rest = expr[2:].strip()
        if rest.startswith("("):
            depth = 0
            split_idx = None
            for idx, ch in enumerate(rest):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        split_idx = idx + 1
                        break
            left, right = rest[:split_idx], rest[split_idx:].strip()
        else:
            left, right = rest.split(None, 1)
        lo1, a = parse_m(left, f_slices)
        lo2, b = parse_m(right, f_slices)
        assert lo1 + a == lo2
        return (lo1, a + b)

    total_parts = 0
    deleted = {}
    ns_by_mod = {}
    for f in client_files:
        mod = f[4:-5]
        otxt = blob_str(parent, f)
        ntxt = blob_str(sha, f)
        ns_m = re.findall(r"^namespace\s+(\S+)$", ntxt, re.M)
        assert len(ns_m) == 1
        ns_by_mod[mod] = ns_m[0]

        has_defs = any(ln.strip().startswith("def mask ") for ln in otxt.splitlines())
        if has_defs:
            for dname in ("def mask ", "def offers ", "def enormous ", "def result "):
                ol = [ln for ln in otxt.splitlines() if ln.strip().startswith(dname)]
                nl = [ln for ln in ntxt.splitlines() if ln.strip().startswith(dname)]
                assert ol == nl and len(ol) == 1
            assert re.findall(r"^theorem broadOK : (.+?) :=", otxt, re.M) == re.findall(
                r"^theorem broadOK : (.+?) :=", ntxt, re.M
            )

        ofits = re.findall(
            r"^theorem (fits(\d+)) : MaskColumns\.fitsSlice mask raw (\d+) (\d+) = true :=\s*(.+)$",
            otxt,
            re.M,
        )
        nfits = re.findall(
            r"^private theorem (f(\d+)) : F mask raw (\d+) (\d+) :=\s*(.+)$", ntxt, re.M
        )
        assert [(x[1], x[2], x[3], x[4].strip()) for x in ofits] == [
            (x[1], x[2], x[3], x[4].strip()) for x in nfits
        ] and len(nfits) >= 1
        f_slices = {}
        for fname, _, lo_s, n_s, _ in nfits:
            lo_i, n_i = int(lo_s), int(n_s)
            assert lo_i + n_i <= 9
            f_slices[fname] = (lo_i, n_i)

        oparts = re.findall(r"^theorem (part\d+) : (test raw offers \d+ \d+ = true) :=", otxt, re.M)
        nparts = re.findall(
            r"^theorem (part\d+) : (test raw offers \d+ \d+ = true) := P (f\d+)$", ntxt, re.M
        )
        assert oparts == [(x[0], x[1]) for x in nparts] and len(nparts) == len(nfits)
        total_parts += len(nparts)

        ndig_m = re.findall(
            r"^theorem digits : coherentCheck offers = true :=\s*MaskColumns\.coherent_of_all \((.+)\)$",
            ntxt,
            re.M,
        )
        if ndig_m:
            assert parse_m(ndig_m[0], f_slices) == (0, 9)
        else:
            odig_blk = otxt[otxt.index("theorem digits : coherentCheck offers = true :=") :]
            ndig_blk = ntxt[ntxt.index("theorem digits : coherentCheck offers = true :=") :]
            assert ndig_blk == re.sub(r"\bfits(\d+)\b", r"f\1", odig_blk)
        deleted[mod] = ({"wideFits"} if has_defs else set()) | {x[0] for x in ofits}

    m_tree, b_tree, imp_tree = load_tree_sources(sha)
    dangling = 0
    tmods = set(deleted)
    for m, imps in imp_tree.items():
        if m in tmods:
            continue
        hits = [i for i in imps if i in tmods]
        if hits:
            txt = b_tree[m_tree[m]].decode("utf-8", errors="replace")
            for hi in hits:
                full_ns = ns_by_mod[hi]
                short_ns = full_ns.rsplit(".", 1)[-1]
                same_or_open = (f"namespace {full_ns}" in txt) or bool(
                    re.search(rf"\bopen\b[^\n]*\b{re.escape(short_ns)}\b", txt)
                )
                for dn in deleted[hi]:
                    if re.search(rf"\b{re.escape(short_ns)}\.{re.escape(dn)}\b", txt):
                        dangling += 1
                    elif same_or_open and re.search(rf"\b{re.escape(dn)}\b", txt):
                        if not re.search(
                            rf"^\s*(?:private\s+)?theorem\s+{re.escape(dn)}\b", txt, re.M
                        ):
                            dangling += 1
    assert dangling == 0
    return (
        f"c8706823ba SOUND files={len(files)} parts={total_parts} "
        f"dangling_refs={dangling} raw_delta={raw_delta} r1_delta={r1_delta}"
    )


def audit_3() -> str:
    sha = COMMITS["c817754c64"]
    parent, files = changed_files(sha)
    assert len(files) == 42 and "src/Alias29CachedDefs.lean" in files
    scan_cleanliness(sha, files)
    raw_delta, r1_delta = measure_bytes(parent, sha, files)
    client_files = [f for f in files if f != "src/Alias29CachedDefs.lean"]
    counts = defaultdict(int)
    for f in client_files:
        otxt = blob_str(parent, f)
        ntxt = blob_str(sha, f)
        oq = re.findall(
            r"^private theorem (q\w+) : (tab\d+)((?:\.(?:left|right))+)\.validB = true := by decide \+kernel$",
            otxt,
            re.M,
        )
        assert len(oq) in (4, 8, 16)
        tname = oq[0][1]
        assert all(x[1] == tname for x in oq)
        depth = {4: 2, 8: 3, 16: 4}[len(oq)]
        expected_paths = [
            "".join(".left" if b == "0" else ".right" for b in format(i, f"0{depth}b"))
            for i in range(len(oq))
        ]
        assert [x[2] for x in oq] == expected_paths
        helper = {4: "valid_of_quad", 8: "valid_of_8", 16: "valid_of_16"}[len(oq)]
        expected_rhs = f"Cache.{helper}" + " (by decide +kernel)" * len(oq)
        m_new = re.findall(rf"^theorem {tname}ok : {tname}\.valid :=\s*(.+)$", ntxt, re.M)
        assert len(m_new) == 1 and m_new[0].strip() == expected_rhs
        counts[len(oq)] += 1
    return (
        f"c817754c64 SOUND files={len(files)} quad={counts[4]} hex={counts[16]} "
        f"raw_delta={raw_delta} r1_delta={r1_delta}"
    )


def audit_4() -> str:
    sha = COMMITS["c26fdd40e9"]
    parent, files = changed_files(sha)
    assert len(files) == 26 and "src/Uniform2752InteriorPairFastEval2752.lean" in files
    scan_cleanliness(sha, files)
    raw_delta, r1_delta = measure_bytes(parent, sha, files)
    client_files = [f for f in files if f != "src/Uniform2752InteriorPairFastEval2752.lean"]

    fast_txt = blob_str(sha, "src/Uniform2752InteriorPairFastEval2752.lean")
    assert "theorem pairBound_of_cached (k : Fin 3) (q : ℕ) (a b : ℕ)" in fast_txt

    pairs = 0
    deleted = {}
    for f in client_files:
        mod = f[4:-5]
        q = int(re.fullmatch(r"Uniform2752InteriorPairAll75_q(\d+)", mod).group(1))
        otxt = blob_str(parent, f)
        ntxt = blob_str(sha, f)
        for k in (0, 1, 2):
            oc = re.findall(
                rf"private theorem pair_cached_{k}_{q} :\s*(0x[0-9a-f]+) \* pairYList \(fastJointKernelCached sieveQ_{q} coverQ_{q}\) {k} {q} ≤\s*cs75 {k} {q} \* \((0x[0-9a-f]+) \*",
                otxt,
            )
            op = re.findall(
                rf"theorem pair_{k}_{q} :\s*(W {k} {q} \* \(\(pairY \(Dated\.kernel \(supplyOf jointLedgers\)\) {k} {q} : ℚ\) /\s*\(\(16 \* 2 \^ \({k} : Fin 3\)\.val : ℚ\) \^ {q} \* 2 \^ 200\)\) ≤ \(cs75 {k} {q} : ℚ\)) :=\s*pairBound_of_nat {k} {q}\s*(0x[0-9a-f]+)\s*(0x[0-9a-f]+)\s*\(by decide\) weight_{k}_{q} pair_nat_{k}_{q}",
                otxt,
            )
            np = re.findall(
                rf"theorem pair_{k}_{q} :\s*(W {k} {q} \* \(\(pairY \(Dated\.kernel \(supplyOf jointLedgers\)\) {k} {q} : ℚ\) /\s*\(\(16 \* 2 \^ \({k} : Fin 3\)\.val : ℚ\) \^ {q} \* 2 \^ 200\)\) ≤ \(cs75 {k} {q} : ℚ\)) :=\s*pairBound_of_cached {k} {q} (0x[0-9a-f]+) (0x[0-9a-f]+) sieveQ_{q} coverQ_{q} rfl rfl \(by decide\) weight_{k}_{q} \(by decide \+kernel\)",
                ntxt,
            )
            assert len(oc) == len(op) == len(np) == 1
            assert oc[0] == (op[0][1], op[0][2]) == (np[0][1], np[0][2])
            assert op[0][0] == np[0][0]
            pairs += 1
        deleted[mod] = {f"pair_cached_{k}_{q}" for k in (0, 1, 2)} | {
            f"pair_nat_{k}_{q}" for k in (0, 1, 2)
        }

    m_tree, b_tree, imp_tree = load_tree_sources(sha)
    dangling = 0
    tmods = set(deleted)
    for m, imps in imp_tree.items():
        if m in tmods:
            continue
        hits = [i for i in imps if i in tmods]
        if hits:
            txt = b_tree[m_tree[m]].decode("utf-8", errors="replace")
            for hi in hits:
                for dn in deleted[hi]:
                    if re.search(rf"\b{re.escape(dn)}\b", txt):
                        dangling += 1
    assert dangling == 0
    return (
        f"c26fdd40e9 SOUND files={len(files)} pairs={pairs} "
        f"dangling_refs={dangling} raw_delta={raw_delta} r1_delta={r1_delta}"
    )


def main() -> None:
    s1 = audit_1()
    s2 = audit_2()
    s3 = audit_3()
    s4 = audit_4()
    print(f"{s1} ; {s2}")
    print(f"{s3} ; {s4}")


if __name__ == "__main__":
    main()
