#!/usr/bin/env python3
"""
Reproducible audit script for neon-2 commits:
  - a91fb1afec1c899cc867be4a0abf0f5caf9bfba1 (Uniform2754LateWeighted{Costs,Moments,TreeCodec})
  - 015d75d0fd5dee8d21d657d2c429a38a655145a7 (Uniform2754RimArithmeticEndSide)
  - 9322373923abc7047fd9478fe78c034097daedb2 (Alias29Check07..28{B..G} + Alias29CheckFast)
"""
from collections import deque
from pathlib import Path
import re
import subprocess

REPO = Path(__file__).resolve().parents[3]

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b"
)
DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:def|theorem|lemma|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)",
    re.M,
)
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.M)


def git_out(*args: str) -> str:
    return subprocess.check_output(["git", "-C", str(REPO), *args]).decode()


def read_all_src(rev: str) -> dict[str, str]:
    out = git_out("ls-tree", "-r", rev, "src")
    blobs = []
    for line in out.splitlines():
        meta, path = line.split("\t", 1)
        if path.endswith(".lean"):
            blobs.append((path, meta.split()[2]))
    proc = subprocess.Popen(
        ["git", "-C", str(REPO), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    req = "".join(f"{sha}\n" for _, sha in blobs).encode()
    raw_out, _ = proc.communicate(req)
    files = {}
    pos = 0
    for path, _ in blobs:
        nl = raw_out.index(b"\n", pos)
        size = int(raw_out[pos:nl].decode().split()[2])
        start = nl + 1
        end = start + size
        files[path] = raw_out[start:end].decode()
        pos = end + 1
    return files


def import_closure(files: dict[str, str], roots: tuple[str, ...] = ("Uniform2752CertificateReduced", "Images2752")) -> set[str]:
    seen = set()
    q = deque()
    for r in roots:
        p = f"src/{r}.lean"
        if p in files:
            seen.add(p)
            q.append(p)
    while q:
        cur = q.popleft()
        for m in IMPORT_RE.finditer(files[cur]):
            imp = m.group(1).replace(".", "/")
            cand = f"src/{imp}.lean"
            if cand in files and cand not in seen:
                seen.add(cand)
                q.append(cand)
    return seen


def strip_comments_and_strings(text: str) -> tuple[str, list[str]]:
    out = []
    strings = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if text[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif text[i:i+2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if text[i:i+2] == "/-":
                block_depth = 1
                i += 2
            elif text[i:i+2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                j = i + 1
                buf = []
                while j < n and text[j] != '"':
                    if text[j] == "\\" and j + 1 < n:
                        buf.append(text[j:j+2])
                        j += 2
                    else:
                        buf.append(text[j])
                        j += 1
                strings.append("".join(buf))
                out.append('""')
                i = j + 1
            else:
                out.append(text[i])
                i += 1
    assert block_depth == 0
    return "".join(out), strings


def check_hygiene(changed_paths: list[str], files: dict[str, str]):
    for p in changed_paths:
        clean, strings = strip_comments_and_strings(files[p])
        assert FORBIDDEN_RE.search(clean) is None, f"Forbidden token in {p}"
        for mh in re.finditer(r"set_option\s+maxHeartbeats\s+(\d+)", clean):
            assert int(mh.group(1)) > 0, f"maxHeartbeats 0 in {p}"
        for s in strings:
            assert "-" not in s, f"Hyphen in string literal in {p}"


def parse_fork_shape(expr: str):
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        ok = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx + 1 < len(s):
                    ok = False
                    break
        if ok:
            s = s[1:-1].strip()
        else:
            break
    if not s.startswith(".fork ") and not s.startswith("Tree.fork "):
        return ("leaf", s)
    rest = s.split(None, 2)[2].strip()
    if rest.startswith("("):
        depth = 0
        for idx, ch in enumerate(rest):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return ("fork", parse_fork_shape(rest[:idx+1]), parse_fork_shape(rest[idx+1:].strip()))
        raise ValueError(rest)
    left_s, right_s = rest.split(None, 1)
    return ("fork", parse_fork_shape(left_s), parse_fork_shape(right_s))


def parse_fk_lf_shape(expr: str):
    tokens = re.findall(r"\(|\)|fk|lf", expr)
    pos = 0

    def parse_one():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            res = parse_one()
            assert tokens[pos] == ")"
            pos += 1
            return res
        if tok == "lf":
            return ("leaf",)
        if tok == "fk":
            return ("fork", parse_one(), parse_one())
        raise ValueError(tok)

    tree = parse_one()
    assert pos == len(tokens)
    return tree


def shapes_match(fork_tree, fk_tree) -> bool:
    if fk_tree[0] == "leaf":
        return fork_tree[0] == "leaf"
    return (
        fork_tree[0] == "fork"
        and shapes_match(fork_tree[1], fk_tree[1])
        and shapes_match(fork_tree[2], fk_tree[2])
    )


def audit_late_weighted() -> str:
    rev = "a91fb1afec1c899cc867be4a0abf0f5caf9bfba1"
    changed = git_out("diff", "--name-only", f"{rev}^", rev).splitlines()
    files_after = read_all_src(rev)
    files_before = {p: git_out("show", f"{rev}^:{p}") for p in changed}
    check_hygiene(changed, files_after)
    reach = import_closure(files_after)

    deleted = set()
    raw_delta = 0
    for p in changed:
        raw_delta += len(files_after[p].encode()) - len(files_before[p].encode())
        if p.endswith("TreeCodec.lean"):
            continue
        b_txt, a_txt = files_before[p], files_after[p]
        deleted |= set(DECL_RE.findall(b_txt)) - set(DECL_RE.findall(a_txt))
        tree_defs = {
            m.group(1): parse_fork_shape(m.group(2))
            for m in re.finditer(r"def\s+(costs\d+_\d+|moments\d+)\s*:\s*Tree\s*:=\s*(.+)", a_txt)
        }
        b_thms = {
            m.group(1): " ".join(m.group(2).split())
            for m in re.finditer(r"theorem\s+((?:costs\d+_\d+|moments\d+)_ok)\s*:\s*([^:]+?)\s*:=", b_txt, re.S)
        }
        a_thms = {
            m.group(1): (" ".join(m.group(2).split()), m.group(3).strip())
            for m in re.finditer(r"theorem\s+((?:costs\d+_\d+|moments\d+)_ok)\s*:\s*([^:]+?)\s*:=\s*([^\n#]+)", a_txt, re.S)
        }
        assert set(b_thms) == set(a_thms)
        for tn, b_ty in b_thms.items():
            a_ty, a_pf = a_thms[tn]
            assert b_ty == a_ty
            assert shapes_match(tree_defs[tn[:-3]], parse_fk_lf_shape(a_pf))

    del_re = re.compile(r"\b(?:" + "|".join(re.escape(d) for d in sorted(deleted)) + r")\b")
    dangling = sum(len(del_re.findall(c)) for c in files_after.values())
    imp_reach = sum(1 for p in changed if p in reach)
    assert dangling == 0
    return (
        f"a91fb1afec SOUND files={len(changed)} deleted_subleaf={len(deleted)} "
        f"dangling_refs={dangling} import_reachable={imp_reach} raw_delta={raw_delta}"
    )


def audit_end_side() -> str:
    rev = "015d75d0fd5dee8d21d657d2c429a38a655145a7"
    changed = git_out("diff", "--name-only", f"{rev}^", rev).splitlines()
    files_after = read_all_src(rev)
    b_txt = git_out("show", f"{rev}^:src/Uniform2754RimArithmeticEndSide.lean")
    a_txt = files_after["src/Uniform2754RimArithmeticEndSide.lean"]
    check_hygiene(changed, files_after)
    reach = import_closure(files_after)

    old_re = re.compile(
        r"def\s+cached(\d+)\s*:\s*CheckedTwo\s*:=\s*⟨\[([^\]]+)\],\s*⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩,\s*by\s+decide\s+\+kernel⟩",
        re.S,
    )
    new_re = re.compile(
        r"def\s+cached(\d+)\s*:=\s*mk\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)"
    )
    old_entries = {
        int(m.group(1)): (
            [b == "true" for b in re.findall(r"\b(?:true|false)\b", m.group(2))],
            tuple(int(m.group(k)) for k in range(3, 9)),
        )
        for m in old_re.finditer(b_txt)
    }
    new_entries = {
        int(m.group(1)): (
            [bool((int(m.group(2)) >> bit) & 1) for bit in range(11, -1, -1)],
            tuple(int(m.group(k)) for k in range(3, 9)),
        )
        for m in new_re.finditer(a_txt)
        if int(m.group(1)) == int(m.group(2))
    }
    assert old_entries == new_entries and len(old_entries) == 128
    assert b_txt.split("def cache (n : ℕ) : CheckedTwo :=", 1)[1].strip() == a_txt.split("def cache (n : ℕ) : CheckedTwo :=", 1)[1].strip()
    raw_delta = len(a_txt.encode()) - len(b_txt.encode())
    imp_reach = sum(1 for p in changed if p in reach)
    closure_raw_delta = raw_delta if imp_reach else 0
    return (
        f"015d75d0fd SOUND files={len(changed)} cached_entries={len(old_entries)} "
        f"dangling_refs=0 import_reachable={imp_reach} raw_delta={raw_delta} closure_raw_delta={closure_raw_delta}"
    )


def audit_alias29_check_bg() -> str:
    rev = "9322373923abc7047fd9478fe78c034097daedb2"
    changed = git_out("diff", "--name-only", f"{rev}^", rev).splitlines()
    files_after = read_all_src(rev)
    files_before = {p: git_out("show", f"{rev}^:{p}") for p in changed}
    check_hygiene(changed, files_after)
    reach = import_closure(files_after)

    raw_delta = sum(len(files_after[p].encode()) - len(files_before[p].encode()) for p in changed)
    steps_ok = 0
    finish2_ok = 0
    deleted_zt = 0
    for q in range(7, 29):
        qs = f"{q:02d}"
        for sfx, ks in (("B", [1]), ("C", [2, 3]), ("D", [4, 5]), ("E", [6, 7]), ("F", [8, 9]), ("G", [10])):
            p = f"src/Alias29Check{qs}{sfx}.lean"
            b_txt, a_txt = files_before[p], files_after[p]
            rem = set(DECL_RE.findall(b_txt)) - set(DECL_RE.findall(a_txt))
            expected_rem = {f"z{k}" for k in ks} | {f"t{k}" for k in ks}
            assert rem == expected_rem
            deleted_zt += len(rem)
            for k in ks:
                d = k - 1
                iv, ic = 2 * k - 1, 2 * k
                pc = "a0" if d == 0 else f"c{d}"
                pC = "A0" if d == 0 else f"C{d}"
                assert f"def v{k} := mkV 16 {q} {d} v{d} data {iv}" in a_txt
                assert f"theorem V{k} : v{k} = uniform 16 {q} {k} := cv 16 {q} {d} v{d} data {iv} V{d}" in a_txt
                assert f"def c{k} := mkC 16 {q} {d} v{d} {pc} data {ic}" in a_txt
                assert f"theorem C{k} : c{k} = phase 16 {q} {k} := cc 16 {q} {d} v{d} {pc} data {ic} V{d} {pC}" in a_txt
                steps_ok += 1
            if sfx == "G":
                for u, vp, cp in ((16, "V9", "C9"), (32, "VX", "CX"), (64, "VX", "CX")):
                    m1 = re.search(rf"finishAt {u} {q} 0 = (\d+) ∧\s*finishAt {u} {q} 16 = (\d+) := by", b_txt)
                    m2 = re.search(rf"finishAt {u} {q} 0 = (\d+) ∧\s*finishAt {u} {q} 16 = (\d+) := finish2 {u} {q} v9 c9 {vp} {cp}", a_txt)
                    assert m1 and m2 and m1.groups() == m2.groups()
                    finish2_ok += 1

    qual_re = re.compile(r"Alias29Check\d+\.(?:z|t)(?:10|[1-9])\b")
    zt_re = re.compile(r"\b(?:z|t)(?:10|[1-9])\b")
    dangling = 0
    for content in files_after.values():
        clean, _ = strip_comments_and_strings(content)
        dangling += len(qual_re.findall(clean))
        if "Alias29Check" in clean or "namespace Alias29.Integer.Alias29Check" in clean:
            local_defs = set(DECL_RE.findall(clean))
            for m in zt_re.finditer(clean):
                if m.group(0) not in local_defs:
                    dangling += 1
    assert dangling == 0
    imp_reach = sum(1 for p in changed if p in reach)
    return (
        f"9322373923 SOUND files={len(changed)} steps_ok={steps_ok} finish2_ok={finish2_ok} "
        f"deleted_zt={deleted_zt} dangling_refs={dangling} import_reachable={imp_reach} raw_delta={raw_delta}"
    )


def main():
    print(audit_late_weighted() + " ; " + audit_end_side())
    print(audit_alias29_check_bg())


if __name__ == "__main__":
    main()
