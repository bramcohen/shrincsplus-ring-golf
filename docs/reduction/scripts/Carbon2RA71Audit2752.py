#!/usr/bin/env python3
"""
Reproducible independent audit script for RA-71:
  - dd59349ef4b655f73d1dc12736acd291f0cee5bd (Uniform2754LateProductBanks dedup)
  - 7ef50ea66b5ac3973b73333dbfe71e46e1a0d645 (RS-77 v2: PairedLowProfile B7->B9 payload sharing)
"""
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "generators"))
import Base85PackR3
import MinSyntaxR1

BASE = "1aac672a7dab871296b68ac87e17e75f8b93ef83"
SHA_BANKS = "dd59349ef4b655f73d1dc12736acd291f0cee5bd"
SHA_PROF = "7ef50ea66b5ac3973b73333dbfe71e46e1a0d645"

FORBID_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|bv_decide|implemented_by|macro|syntax|elab)\b"
)
STR_RE = re.compile(r'"([^"\\]|\\.)*"')
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.M)


def git(*args: str, text: bool = True):
    return subprocess.check_output(["git", "-C", str(REPO), *args], text=text)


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


def strip_comments(text: str) -> str:
    s = STR_RE.sub('""', text)
    prev = None
    while prev != s and "/-" in s:
        prev = s
        s = re.sub(r"/\-(?:(?!/\-|\-/).)*?\-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def scan_cleanliness(sha: str, files: list[str]) -> None:
    for f in files:
        assert not f.startswith("src/ShrincsGolf")
        txt = git("show", f"{sha}:{f}")
        for sm in STR_RE.finditer(txt):
            lit = sm.group(0)
            assert "--" not in lit and "/-" not in lit and "-/" not in lit
        clean = strip_comments(txt)
        assert not FORBID_RE.search(clean)
        for tm in re.finditer(
            r"^[ \t]*(?:private\s+|protected\s+)?theorem\s+[A-Za-z0-9_'.«»]+([\s\S]*?)(?::=|\n[ \t]*\|)",
            clean,
            re.M,
        ):
            assert ":" in tm.group(1)


def dec_b89(s: str) -> int:
    acc = 0
    for ch in s:
        n = ord(ch)
        d = (n - 35) if n < 44 else ((n - 37) if n < 92 else (n - 38))
        assert 0 <= d < 89
        acc = acc * 89 + d
    return acc


def dec_p(s: str) -> list[tuple[int, ...]]:
    if s == "":
        return []
    parts = s.split(",")
    assert len(parts) % 6 == 0
    return [tuple(dec_b89(x) for x in parts[i : i + 6]) for i in range(0, len(parts), 6)]


def b91_nat(s: str, tz: int) -> int:
    acc = 0
    for ch in s:
        n = ord(ch)
        d = (n - 37) if n > 92 else ((n - 36) if n > 45 else (n - 35))
        assert 0 <= d < 90
        acc = acc * 90 + d
    return acc << tz


def strip_outer_parens(expr: str) -> str:
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        in_str = False
        esc = False
        ok = True
        for idx, ch in enumerate(expr):
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx + 1 < len(expr):
                        ok = False
                        break
        if ok and depth == 0 and not in_str:
            expr = expr[1:-1].strip()
        else:
            break
    return expr


def parse_lean_str_expr(s_expr: str) -> str:
    s_expr = strip_outer_parens(s_expr)
    lits = re.findall(r'"((?:[^"\\]|\\.)*)"', s_expr)
    assert lits
    rem = re.sub(r'"(?:[^"\\]|\\.)*"', "", s_expr).strip()
    assert re.fullmatch(r"(?:\+\+\s*)*", rem)
    return "".join(lit.replace('\\"', '"').replace("\\\\", "\\") for lit in lits)


def split_top_args(s: str) -> list[str]:
    args = []
    cur = []
    depth = 0
    in_str = False
    esc = False
    for ch in s.strip():
        if in_str:
            cur.append(ch)
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
                cur.append(ch)
            elif ch == "(":
                depth += 1
                cur.append(ch)
            elif ch == ")":
                depth -= 1
                cur.append(ch)
            elif ch.isspace() and depth == 0:
                if cur:
                    args.append("".join(cur))
                    cur = []
            else:
                cur.append(ch)
    if cur:
        args.append("".join(cur))
    return args


def eval_arg(expr: str, g_env: dict[str, int], p_env: dict[str, int]) -> int:
    expr = strip_outer_parens(expr)
    if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", expr):
        return int(expr, 0)
    if expr in p_env:
        return p_env[expr]
    if expr in g_env:
        return g_env[expr]
    m_sh = re.fullmatch(r"(g\d+)\s*<<<\s*(\d+)", expr)
    if m_sh:
        return g_env[m_sh.group(1)] << int(m_sh.group(2))
    m_b91 = re.fullmatch(r"eval%\s+b91Nat\s+(.+)\s+(\d+)", expr)
    if m_b91:
        return b91_nat(parse_lean_str_expr(m_b91.group(1)), int(m_b91.group(2)))
    m_n0 = re.fullmatch(r"eval%\s+n0\s+(.+)", expr)
    if m_n0:
        return b91_nat(parse_lean_str_expr(m_n0.group(1)), 0)
    m_cat = re.fullmatch(r"catHex\s+(\d+)\s+(0x[0-9a-fA-F]+|\d+)\s+(0x[0-9a-fA-F]+|\d+)", expr)
    if m_cat:
        return (int(m_cat.group(2), 0) << int(m_cat.group(1))) + int(m_cat.group(3), 0)
    raise AssertionError(expr)


def parse_profile_arms(txt: str, ext_p_env: dict[str, int] | None):
    g_env = {
        k: b91_nat(parse_lean_str_expr(v), 0)
        for k, v in re.findall(r"^private def (g\d+)\s*:=\s*eval%\s*n0\s*(.+)$", txt, re.M)
    }
    local_p = {
        k: b91_nat(parse_lean_str_expr(v), 0)
        for k, v in re.findall(r"^(?:private\s+)?def (p\d+)\s*:=\s*eval%\s*n0\s*(.+)$", txt, re.M)
    }
    p_env = local_p if ext_p_env is None else ext_p_env
    arms = []
    for m in re.finditer(r"^\s*\|\s*(\d+),\s*(\d+),\s*(true|false)\s*=>\s*(.+)$", txt, re.M):
        k_i, d_i, b_s = int(m.group(1)), int(m.group(2)), (m.group(3) == "true")
        toks = split_top_args(m.group(4))
        if toks[0] == "restore":
            assert len(toks) == 7
            tup = (
                int(toks[1], 0),
                int(toks[2], 0),
                eval_arg(toks[3], g_env, p_env),
                int(toks[4], 0),
                int(toks[5], 0),
                eval_arg(toks[6], g_env, p_env),
            )
        else:
            assert toks[0] == "f" and len(toks) == 4
            n = k_i + d_i
            tup = (
                20 * n + 365,
                3 * n + 3,
                eval_arg(toks[1], g_env, p_env),
                int(toks[2], 0),
                (((1 << (3 * n)) - 1) // 7) * 4 if b_s else ((1 << (3 * n + 1)) - 1),
                eval_arg(toks[3], g_env, p_env),
            )
        arms.append(((k_i, d_i, b_s), tup))
    assert re.search(r"^\s*\|\s*_,_,\s*_\s*=>\s*\(0,\s*0\)\s*$", txt, re.M)
    return arms, local_p


def audit_banks() -> str:
    assert git("rev-parse", f"{SHA_BANKS}^").strip() == BASE
    files = git("diff-tree", "--no-commit-id", "--name-only", "-r", SHA_BANKS).splitlines()
    assert files == ["src/Uniform2754LateProductBanks.lean"]
    scan_cleanliness(SHA_BANKS, files)
    ob = git("show", f"{BASE}:{files[0]}", text=False)
    nb = git("show", f"{SHA_BANKS}:{files[0]}", text=False)
    raw_delta = len(nb) - len(ob)
    r1_delta = r1_body_len(nb, "Uniform2754LateProductBanks") - r1_body_len(
        ob, "Uniform2754LateProductBanks"
    )
    otxt, ntxt = ob.decode("utf-8"), nb.decode("utf-8")
    oarms = re.findall(
        r'^\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*eval%\s*decP\s*"([^"]*)"\s*$', otxt, re.M
    )
    bdefs = dict(
        re.findall(
            r'^private def (b\d+)\s*:\s*List Params\s*:=\s*eval%\s*decP\s*"([^"]*)"\s*$',
            ntxt,
            re.M,
        )
    )
    narms = re.findall(r"^\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*(b\d+)\s*$", ntxt, re.M)
    assert len(oarms) == len(narms) == 132 and len(bdefs) == 38
    assert [(a[0], a[1], a[2]) for a in oarms] == [(a[0], a[1], a[2]) for a in narms]
    bdec = {k: dec_p(v) for k, v in bdefs.items()}
    params = 0
    for (_, _, _, ostr), (_, _, _, bn) in zip(oarms, narms):
        assert dec_p(ostr) == bdec[bn]
        params += len(bdec[bn])
    return (
        f"dd59349ef4 SOUND files=1 arms=132 unique_banks=38 params={params} "
        f"raw_delta={raw_delta} r1_delta={r1_delta}"
    )


def audit_profiles() -> str:
    assert git("rev-parse", f"{SHA_PROF}^").strip() == BASE
    files = sorted(git("diff-tree", "--no-commit-id", "--name-only", "-r", SHA_PROF).splitlines())
    assert len(files) == 4
    scan_cleanliness(SHA_PROF, files)
    old_raw = new_raw = old_r1 = new_r1 = 0
    otxts, ntxts = {}, {}
    for f in files:
        mod = f[4:-5]
        ob = git("show", f"{BASE}:{f}", text=False)
        nb = git("show", f"{SHA_PROF}:{f}", text=False)
        old_raw += len(ob)
        new_raw += len(nb)
        old_r1 += r1_body_len(ob, mod)
        new_r1 += r1_body_len(nb, mod)
        otxts[mod], ntxts[mod] = ob.decode("utf-8"), nb.decode("utf-8")
        for prefix in ("def low : Table :=", "def wide : Table :="):
            assert [l.strip() for l in otxts[mod].splitlines() if l.strip().startswith(prefix)] == [
                l.strip() for l in ntxts[mod].splitlines() if l.strip().startswith(prefix)
            ]
        assert (
            otxts[mod][otxts[mod].index("def data : Data :=") :].strip()
            == ntxts[mod][ntxts[mod].index("def data : Data :=") :].strip()
        )

    o17_7, _ = parse_profile_arms(otxts["Uniform2754PairedLowProfile17B7"], None)
    n17_7, p17 = parse_profile_arms(ntxts["Uniform2754PairedLowProfile17B7"], None)
    o17_9, _ = parse_profile_arms(otxts["Uniform2754PairedLowProfile17B9"], None)
    n17_9, p17_9 = parse_profile_arms(ntxts["Uniform2754PairedLowProfile17B9"], p17)
    o28_7, _ = parse_profile_arms(otxts["Uniform2754PairedLowProfile28B7"], None)
    n28_7, p28 = parse_profile_arms(ntxts["Uniform2754PairedLowProfile28B7"], None)
    o28_9, _ = parse_profile_arms(otxts["Uniform2754PairedLowProfile28B9"], None)
    n28_9, p28_9 = parse_profile_arms(ntxts["Uniform2754PairedLowProfile28B9"], p28)
    assert not p17_9 and not p28_9
    assert o17_7 == n17_7 and o17_9 == n17_9 and o28_7 == n28_7 and o28_9 == n28_9
    total_arms = len(n17_7) + len(n17_9) + len(n28_7) + len(n28_9)
    shared_z = len(p17) + len(p28)
    assert total_arms == 444 and shared_z == 219
    return (
        f"7ef50ea66b SOUND files=4 arms={total_arms} shared_z={shared_z} "
        f"raw_delta={new_raw - old_raw} r1_delta={new_r1 - old_r1}"
    )


def main() -> None:
    print(audit_banks())
    print(audit_profiles())


if __name__ == "__main__":
    main()
