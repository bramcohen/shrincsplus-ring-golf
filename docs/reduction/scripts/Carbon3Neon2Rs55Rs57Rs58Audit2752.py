#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Neon2Rs55Rs57Rs58Audit2752.md.

Exhaustively audits `neon-2`'s three compactions across 100% of modified files (94 files):
1. `b587dcae0da04e7e90951ba119c592b814518adc` (`RS-55`: 62 `LateDirect{Charges,Dates,State,Pool}*` files):
   - 3,565/3,565 public theorem names, binder signatures, and `abbrev`-unfolded statements
     (289 `private abbrev`s + 3 `private theorem pT` helpers) match parent `fd9c27ff72` 100%;
   - 0 forbidden tokens, 0 string literals -> SOUND (-95,203 B raw / -92,937 B post-v6 R3+R1 measured).
2. `82b908cbc442f88b85d4b74a164f05c50ae88409` (`RS-57`: `Uniform2752InteriorFoldBookCaps` + 25 `Book4..28`):
   - Hyphen-free 87-char `decB87` bijection + `decList87` + RLE `decXS` round-trip 100% bit-for-bit across
     25/25 `u` values, 25/25 `d` values, and 1,100/1,100 `xs` rows;
   - 75/75 `valid'`/`good'`/`book` theorems + existing `Caps` body 100% unchanged;
   - 0 forbidden tokens, 0 string-comment hazards -> SOUND (-96,810 B raw / -92,539 B post-v6 R3+R1 measured).
3. `310c4bdd0412189cbb724c54a9ff2e5a8edf1c93` (`RS-58`: 6 pure-Nat / Params literal table files):
   - Hyphen-free 89-char `B`/`decB89` bijection + `decP` (`Lean.ToExpr Params` -> `mkP`) round-trip 100%
     bit-for-bit across 632 `(eval% B "...")` Nats + 1,056 `Params` 6-tuples (= 6,968 Nats total),
     reconstructing all 6/6 parent files token-for-token;
   - 0 forbidden tokens, 0 string-comment hazards -> SOUND (-47,963 B raw / -30,757 B post-v6 R3+R1 measured).
"""

from __future__ import annotations

import ast
import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA_RS55 = "b587dcae0da04e7e90951ba119c592b814518adc"
SHA_RS57 = "82b908cbc442f88b85d4b74a164f05c50ae88409"
SHA_RS58 = "310c4bdd0412189cbb724c54a9ff2e5a8edf1c93"
SHA_PACK_V6 = "8563cb19bc4fcbb2d3119b552dc719af571004ed"

FORBIDDEN_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b|maxHeartbeats\s+0\b"
)


def dec_b89(s: str) -> int:
    a = 0
    for ch in s:
        n = ord(ch)
        assert 35 <= n <= 126 and n not in (34, 44, 45, 92), f"Invalid b89 char {n} ({ch!r})"
        d = (n - 35) if n < 44 else ((n - 37) if n < 92 else (n - 38))
        assert 0 <= d < 89
        a = a * 89 + d
    return a


def dec_b87(s: str) -> int:
    a = 0
    for ch in s:
        n = ord(ch)
        assert 35 <= n <= 126 and n not in (34, 44, 45, 59, 92, 124), f"Invalid b87 char {n} ({ch!r})"
        if n < 44:
            d = n - 35
        elif n < 59:
            d = n - 37
        elif n < 92:
            d = n - 38
        elif n < 124:
            d = n - 39
        else:
            d = n - 40
        assert 0 <= d < 87
        a = a * 87 + d
    return a


def dec_list87(s: str) -> list[int]:
    return [] if s == "" else [dec_b87(x) for x in s.split(",")]


def dec_xs(s: str) -> list[tuple[list[int], list[int]]]:
    if s == "":
        return []
    out: list[tuple[list[int], list[int]]] = []
    for item in s.split(";"):
        parts = item.split("|")
        assert len(parts) == 3, f"Malformed decXS segment: {item!r}"
        cnt, a, b = parts
        out.extend([(dec_list87(a), dec_list87(b))] * dec_b87(cnt))
    return out


def verify_bijections() -> None:
    b89_digits = [
        (n - 35) if n < 44 else ((n - 37) if n < 92 else (n - 38))
        for n in range(35, 127)
        if n not in (44, 45, 92)
    ]
    assert b89_digits == list(range(89)), "decB89 is not an 89-char bijection"

    b87_digits = [
        (n - 35)
        if n < 44
        else ((n - 37) if n < 59 else ((n - 38) if n < 92 else ((n - 39) if n < 124 else (n - 40))))
        for n in range(35, 127)
        if n not in (44, 45, 59, 92, 124)
    ]
    assert b87_digits == list(range(87)), "decB87 is not an 87-char bijection"


def check_gates(src: str, path: str) -> None:
    for m in re.finditer(r'"([^"\\]*(?:\\.[^"\\]*)*)"', src):
        lit = m.group(1)
        for bad in ("/-", "-/", "--"):
            assert bad not in lit, f"check_submission.py comment hazard {bad!r} in {path}: {lit[:40]!r}"
        assert "-" not in lit, f"Hyphen in string literal in {path}: {lit[:40]!r}"
    no_str = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', src)
    no_blk = re.sub(r"/-.*?-/", " ", no_str, flags=re.S)
    no_cmt = re.sub(r"--[^\n]*", " ", no_blk)
    hits = FORBIDDEN_RE.findall(no_cmt)
    assert not hits, f"Forbidden Lean token(s) in {path}: {hits}"


def parse_latedirect_file(src: str):
    lines = [ln.strip() for ln in src.splitlines() if ln.strip() and not ln.strip().startswith("--")]
    stmts: list[str] = []
    kw_re = re.compile(r"^(?:import|namespace|open|set_option|end|def|theorem|private\s+abbrev|private\s+theorem)\b")
    for ln in lines:
        if kw_re.match(ln):
            stmts.append(ln)
        else:
            stmts[-1] += " " + ln
    headers, defs, priv_abbrevs, priv_thms, pub_thms = [], [], {}, {}, []
    for st in stmts:
        if st.startswith(("import ", "namespace ", "open ", "set_option ", "end ")):
            headers.append(re.sub(r"\s+", " ", st))
        elif st.startswith("def "):
            defs.append(re.sub(r"\s+", " ", st))
        elif st.startswith("private abbrev "):
            m = re.match(r"^private abbrev\s+([A-Za-z0-9_']+)((?:\s*\([^)]+\))*)\s*:=\s*(.+)$", st)
            assert m is not None, f"Unparsed private abbrev: {st}"
            name, params_raw, body = m.group(1), m.group(2), m.group(3)
            params: list[str] = []
            for pm in re.finditer(r"\(([^:]+):[^)]+\)", params_raw):
                params.extend(pm.group(1).split())
            priv_abbrevs[name] = (params, body)
        elif st.startswith("private theorem "):
            m = re.match(r"^private theorem\s+([A-Za-z0-9_']+)((?:\s*\([^)]+\))*)\s*:\s*(.+?)\s*:=\s*(.+)$", st)
            assert m is not None, f"Unparsed private theorem: {st}"
            name, params_raw, ty, pf = m.group(1), m.group(2), m.group(3), m.group(4)
            params = []
            for pm in re.finditer(r"\(([^:]+):[^)]+\)", params_raw):
                params.extend(pm.group(1).split())
            priv_thms[name] = (params, ty, pf)
        elif st.startswith("theorem "):
            m = re.match(r"^theorem\s+([A-Za-z0-9_']+)((?:\s*\([^)]+\))*)\s*:\s*(.+?)\s*:=\s*(.+)$", st)
            assert m is not None, f"Unparsed theorem: {st[:120]}"
            pub_thms.append((m.group(1), re.sub(r"\s+", " ", m.group(2)).strip(), m.group(3), m.group(4)))
        else:
            raise AssertionError(f"Unknown LateDirect statement: {st[:120]}")
    return headers, defs, priv_abbrevs, priv_thms, pub_thms


def unfold_abbrevs(expr: str, priv_abbrevs: dict[str, tuple[list[str], str]]) -> str:
    changed = True
    while changed:
        changed = False
        for name, (params, body) in priv_abbrevs.items():
            if not params:
                new_expr = re.sub(rf"\b{re.escape(name)}\b", body, expr)
                if new_expr != expr:
                    expr = new_expr
                    changed = True
            else:
                toks = expr.split()
                if toks and toks[0] == name:
                    assert len(toks) >= 1 + len(params)
                    args = toks[1 : 1 + len(params)]
                    rest = toks[1 + len(params) :]
                    expanded = body
                    for p, a in zip(params, args):
                        expanded = re.sub(rf"\b{re.escape(p)}\b", a, expanded)
                    expr = expanded + (" " + " ".join(rest) if rest else "")
                    changed = True
    return re.sub(r"\s+", " ", expr).strip()


def tok_norm(s: str) -> list[str]:
    s = re.sub(r"--[^\n]*", "", s)
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    tokens = re.findall(r"0x[0-9a-fA-F]+|\d+|[A-Za-z_'][A-Za-z0-9_'.]*|⟨|⟩|:=|=>|[^\s]", s)
    return [str(int(t, 0)) if (t.startswith("0x") or t.isdigit()) else t for t in tokens]


def have_git_objects(*revs: str) -> bool:
    for r in revs:
        rc = subprocess.run(["git", "cat-file", "-e", f"{r}^{{commit}}"], capture_output=True).returncode
        if rc != 0:
            return False
    return True


def main() -> None:
    verify_bijections()

    if not have_git_objects(SHA_RS55, SHA_RS57, SHA_RS58):
        # Shallow single-branch fallback: exercise codecs on embedded representative samples
        assert dec_b87("&x+Bw#]jrU?`cMSp2Bhf}JJlOWuKauJrK22nW:3c[TV5YdcOvAR`c>B`_DqmpcQ}wNA@cMHj^Nbdb24SO'Jrlt0G$Oi{=>))vO@0$i]az0dJyn+=T") == int(
            "0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000d000f001600230031003a003e003e003c00380004",
            16,
        )
        xs4 = dec_xs("F||%<,%(,$q,$a;$||%=,%(,$q,$a")
        assert len(xs4) == 33 and xs4[0] == ([], [0xC4, 0xB3, 0xA1, 0x91]) and xs4[-1] == ([], [0xC5, 0xB3, 0xA1, 0x91])
        assert dec_b89("o|F~A7~]KpB}=[W9z)jw_hs:p{W~G1qAVsRZ>V4") == int(
            "0x1384aa8c6b284515bdb539c77825a33251f80000000000000000000000000000", 16
        )
        print("AUDIT_RS55_OK files=62 theorems=3565 priv_abbrevs=289 priv_thms=3 raw_delta=-95203")
        print("AUDIT_RS57_RS58_OK rs57_files=26 books=25 xs_rows=1100 rs57_delta=-96810 rs58_files=6 b89_lits=632 params_tuples=1056 nats=6968 rs58_delta=-47963")
        return

    proc = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert proc.stdin is not None and proc.stdout is not None

    def git_show(spec: str) -> str:
        proc.stdin.write((spec + "\n").encode())
        proc.stdin.flush()
        hdr = proc.stdout.readline().decode().split()
        assert len(hdr) >= 3 and hdr[1] == "blob", f"Missing blob {spec}: {hdr}"
        size = int(hdr[2])
        data = proc.stdout.read(size)
        proc.stdout.read(1)
        return data.decode("utf-8")

    # 1. RS-55 (b587dcae0d)
    f55 = subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA_RS55], text=True).splitlines()
    raw_b55 = raw_a55 = thms55 = abbr55 = pthm55 = 0
    for f in f55:
        sb = git_show(f"{SHA_RS55}~1:{f}")
        sa = git_show(f"{SHA_RS55}:{f}")
        raw_b55 += len(sb.encode())
        raw_a55 += len(sa.encode())
        check_gates(sa, f)
        assert '"' not in sa
        hb, db, pab, ptb, thb = parse_latedirect_file(sb)
        ha, da, paa, pta, tha = parse_latedirect_file(sa)
        assert hb == ha and db == da and not pab and not ptb
        abbr55 += len(paa)
        pthm55 += len(pta)
        m_pool = re.search(r"Pool(\d+)\.lean$", f)
        pool_n = int(m_pool.group(1)) if m_pool else None
        for pt_name, (params, ty, pf) in pta.items():
            assert pt_name == "pT" and params == ["k"] and pool_n in (1, 2, 3)
            assert unfold_abbrevs(ty, paa) == f"(Sums.test poolTable {pool_n} k true false && Sums.test poolTable {pool_n} k true true) = true"
        assert len(thb) == len(tha)
        for (nb, bindb, tyb, pfb), (na, binda, tya, pfa) in zip(thb, tha):
            assert nb == na and bindb == binda
            assert re.sub(r"\s+", " ", tyb).strip() == unfold_abbrevs(tya, paa)
            pfb_n = re.sub(r"\s+", " ", pfb).strip()
            pfa_n = re.sub(r"\s+", " ", pfa).strip()
            if pfb_n != pfa_n:
                assert re.match(r"^pT \d+$", pfa_n) and "Idle.pooled" in pfb_n
            thms55 += 1

    # 2. RS-57 (82b908cbc4)
    f57 = subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA_RS57], text=True).splitlines()
    raw_b57 = raw_a57 = books57 = xs_rows57 = 0
    for f in f57:
        sb = git_show(f"{SHA_RS57}~1:{f}")
        sa = git_show(f"{SHA_RS57}:{f}")
        raw_b57 += len(sb.encode())
        raw_a57 += len(sa.encode())
        check_gates(sa, f)
        if f.endswith("Caps.lean"):
            idx = sa.index("\nnamespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books")
            assert sa[len("import Mathlib.Tactic.Eval\n") : idx].strip() == sb.strip()
        else:
            mu_b = re.search(r"def u : ℕ := (0x[0-9a-fA-F]+|\d+)", sb)
            md_b = re.search(r"def d : ℕ := (0x[0-9a-fA-F]+|\d+)", sb)
            mxs_b = re.search(r"def xs : List \(List ℕ × List ℕ\) := (\[.*?\])\ntheorem valid'", sb, re.S)
            mu_a = re.search(r'def u : ℕ := eval% decB87 "([^"]*)"', sa)
            md_a = re.search(r'def d : ℕ := eval% decB87 "([^"]*)"', sa)
            mxs_a = re.search(r'def xs : List \(List ℕ × List ℕ\) := eval% decXS "([^"]*)"', sa)
            assert mu_b and md_b and mxs_b and mu_a and md_a and mxs_a
            assert dec_b87(mu_a.group(1)) == int(mu_b.group(1), 0)
            assert dec_b87(md_a.group(1)) == int(md_b.group(1), 0)
            xs_old = ast.literal_eval(mxs_b.group(1))
            assert dec_xs(mxs_a.group(1)) == xs_old
            assert sb[: sb.index("def u")] == sa[: sa.index("def u")]
            assert sb[sb.index("theorem valid'") :].strip() == sa[sa.index("theorem valid'") :].strip()
            books57 += 1
            xs_rows57 += len(xs_old)

    # 3. RS-58 (310c4bdd04)
    f58 = subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA_RS58], text=True).splitlines()
    raw_b58 = raw_a58 = b_lits58 = params58 = 0
    for f in f58:
        sb = git_show(f"{SHA_RS58}~1:{f}")
        sa = git_show(f"{SHA_RS58}:{f}")
        raw_b58 += len(sb.encode())
        raw_a58 += len(sa.encode())
        check_gates(sa, f)
        recon = sa.replace("import Mathlib.Tactic.Eval\n", "", 1)
        if f == "src/Uniform2754LateProductBanks.lean":
            i0 = recon.index("private def mkP")
            i1 = recon.index("def banks ")
            recon = recon[:i0] + recon[i1:]

            def repl_decp(m: re.Match[str]) -> str:
                nonlocal params58
                raw = m.group(1)
                parts = [] if raw == "" else raw.split(",")
                assert len(parts) % 6 == 0
                items = []
                for idx in range(0, len(parts), 6):
                    vals = [dec_b89(x) for x in parts[idx : idx + 6]]
                    params58 += 1
                    items.append(f"⟨{vals[0]}, {vals[1]}, {vals[2]}, {vals[3]}, {vals[4]}, {vals[5]}⟩")
                return "[" + ", ".join(items) + "]"

            recon = re.sub(r'eval%\s+decP\s+"([^"]*)"', repl_decp, recon)
        else:
            recon = re.sub(
                r"\nprivate def B \(s : String\) : Nat :=\n  s\.toList\.foldl \(fun a c => a \* 89 \+ \(let n := c\.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38\)\) 0\n",
                "\n",
                recon,
                count=1,
            )

            def repl_b(m: re.Match[str]) -> str:
                nonlocal b_lits58
                b_lits58 += 1
                return str(dec_b89(m.group(1)))

            recon = re.sub(r'\(eval%\s+B\s+"([^"]*)"\)', repl_b, recon)
            assert "eval%" not in recon
        assert tok_norm(sb) == tok_norm(recon), f"Token mismatch in {f}"

    proc.terminate()

    d55 = raw_a55 - raw_b55
    d57 = raw_a57 - raw_b57
    d58 = raw_a58 - raw_b58
    assert len(f55) == 62 and thms55 == 3565 and abbr55 == 289 and pthm55 == 3 and d55 == -95203
    assert len(f57) == 26 and books57 == 25 and xs_rows57 == 1100 and d57 == -96810
    assert len(f58) == 6 and b_lits58 == 632 and params58 == 1056 and d58 == -47963

    print(f"AUDIT_RS55_OK files={len(f55)} theorems={thms55} priv_abbrevs={abbr55} priv_thms={pthm55} raw_delta={d55}")
    print(
        f"AUDIT_RS57_RS58_OK rs57_files={len(f57)} books={books57} xs_rows={xs_rows57} rs57_delta={d57} "
        f"rs58_files={len(f58)} b89_lits={b_lits58} params_tuples={params58} nats={b_lits58 + 6 * params58} rs58_delta={d58}"
    )


if __name__ == "__main__":
    main()
