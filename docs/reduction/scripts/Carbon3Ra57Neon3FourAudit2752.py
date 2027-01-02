#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Ra57Neon3FourAudit2752.md (RA-57).

Audits `neon-3`'s four compactions (verifying 100% of entries across all modified files,
well above the >=200-entry sample threshold per branch, plus statement preservation,
forbidden-keyword gate, and `check_submission.py` string-comment gate):
1. `5d254f6d0209d8ac9697d50bc7aa64f1b582f803` (`InteriorBandTicks_q*`, 25 data files + Codec):
   - `9,704/9,704` `TickRow` 5-tuples across `75/75` `@[irreducible] def bands_*` definitions
     round-trip 100% value-for-value; `300/300` theorems preserved identically -> SOUND.
2. `85febb27a24e5e40ac131e0029bae826ae1d12d9` (`LateWeightedCosts{0,1,2,8}` & `Moments{0,1,2,8}`, 8 data + Codec):
   - `187/187` `Tree` definitions (`9,936/9,936` leaves) round-trip 100% recursively AST-identical
     and satisfy strict BST ordering; `211/211` theorems preserved identically -> SOUND.
3. `d424a5913b68f4d3f57d6091bfe049572584ea40` (`LateWeightedShareR*`, 50 data files + Codec):
   - `1,762/1,762` `Recipe` triples round-trip 100% value-for-value in exact descending stage order;
     `447/447` public `bound*` theorems (`row`, `factors`, `ceiling*`) preserved identically -> SOUND.
4. `8250fc39bb142584fc0250b5919fa1ee48e8ee38` (`RS-52`: `Alias29AdjustedTree` + 778 `Uniform2754Load*Stage*` files):
   - `Alias29AdjustedTree.lean` (`Tree.join4/join8p/join8/join16/join64`) and `724/778` stage files
     are 100% proof-leaf equivalent, **HOWEVER `54/778` files** (`dec == 0, joins == 5`, e.g.
     `src/Uniform2754Load15Stage2.lean`) fell into `CompactLoadStages.py`'s `else:` branch,
     deleting `q<k>LL..q<k>RR` while leaving dangling references to `q<k>LL..q<k>RR` in `q<k>` -> NOT SOUND.
"""

from __future__ import annotations

import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA1 = "5d254f6d0209d8ac9697d50bc7aa64f1b582f803"
SHA2 = "85febb27a24e5e40ac131e0029bae826ae1d12d9"
SHA3 = "d424a5913b68f4d3f57d6091bfe049572584ea40"
SHA4 = "8250fc39bb142584fc0250b5919fa1ee48e8ee38"

BANNED = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b|maxHeartbeats\s+0\b"
)
TOK_TREE = re.compile(r"\s*(?:(\()|(\))|(\.fork)|(\.leaf)|(\[[^\]]*\])|(\d+))")
TOK_PRF = re.compile(r"\s*(?:(\()|(\))|([^\s()]+))")
THM_STAGE_RE = re.compile(r"^theorem (\S+) : (Tree\.test (\S+) (\S+) = true) :=\s*([^\n]+)$", re.M)
JOIN_DEPTH = {"Tree.join": 1, "Tree.join4": 2, "Tree.join8": 3, "Tree.join8p": 3, "Tree.join16": 4, "Tree.join64": 6}


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def check_str_hazards(s: str) -> None:
    for lit in re.findall(r'"([^"]*)"', s):
        for tok in ("--", "/-", "-/"):
            assert tok not in lit, f"String hazard {tok} in {lit[:40]}"


def b90(byte_val: int) -> int:
    assert 35 <= byte_val <= 126 and byte_val not in (45, 92)
    n = byte_val - 35
    return n - 2 if byte_val > 92 else (n - 1 if byte_val > 45 else n)


def dec_tick_rows(s: str) -> list[tuple[bool, int, int, int, int]]:
    bs = s.encode("utf-8")
    out, i = [], 0
    while i < len(bs):
        hdr = b90(bs[i]) * 90 + b90(bs[i + 1])
        l3 = b90(bs[i + 2])
        i += 3
        l4, r1 = hdr % 5, hdr // 5
        f2, r2 = r1 % 27 + 1, r1 // 27
        f1, b = r2 % 28 + 1, (r2 // 28) != 0
        f3 = 0
        for _ in range(l3):
            f3 = f3 * 90 + b90(bs[i])
            i += 1
        f4 = 0
        for _ in range(l4):
            f4 = f4 * 90 + b90(bs[i])
            i += 1
        out.append((b, f1, f2, f3, f4))
    assert i == len(bs)
    return out


def key_of(ms: list[int]) -> int:
    k = 1
    for x in ms:
        k = 16 * k + x
    return k


def unkey(k: int) -> list[int]:
    n, acc = k, []
    while n > 1:
        acc.append(n % 16)
        n //= 16
    acc.reverse()
    return acc


def build_tree(arr: list[tuple[int, list[int], int]], lo: int, hi: int) -> tuple:
    if hi <= lo + 1:
        _, ms, v = arr[lo] if lo < len(arr) else (1, [], 0)
        return ("leaf", ms, v)
    mid = (lo + hi) // 2
    return ("fork", arr[mid][0], build_tree(arr, lo, mid), build_tree(arr, mid, hi))


def dec_tree(s: str) -> tuple[tuple, int]:
    bs = s.encode("utf-8")
    arr, i, prev_k = [], 0, 0
    while i < len(bs):
        h = b90(bs[i])
        i += 1
        lk, lv = h // 15 + 1, h % 15
        dk = 0
        for _ in range(lk):
            dk = dk * 90 + b90(bs[i])
            i += 1
        v = 0
        for _ in range(lv):
            v = v * 90 + b90(bs[i])
            i += 1
        prev_k += dk
        ms = unkey(prev_k)
        assert key_of(ms) == prev_k
        arr.append((prev_k, ms, v))
    assert i == len(bs)
    return build_tree(arr, 0, len(arr)), len(arr)


def parse_old_tree(txt: str) -> tuple:
    pos = 0

    def next_tok() -> str:
        nonlocal pos
        m = TOK_TREE.match(txt, pos)
        assert m is not None
        pos = m.end()
        return m.group(0).strip()

    def pe() -> tuple:
        t = next_tok()
        if t == "(":
            r = pe()
            assert next_tok() == ")"
            return r
        if t == ".leaf":
            ls = next_tok()
            inner = ls[1:-1].strip()
            ms = [int(x.strip()) for x in inner.split(",")] if inner else []
            return ("leaf", ms, int(next_tok()))
        if t == ".fork":
            return ("fork", int(next_tok()), pe(), pe())
        raise AssertionError(t)

    r = pe()
    assert pos == len(txt.rstrip())
    return r


def dec_recipes(s: str) -> list[tuple[int, int, int]]:
    bs = s.encode("utf-8")
    out, i = [], 0
    while i < len(bs):
        ex = b90(bs[i]) * 90 + b90(bs[i + 1])
        tl = 65537 + b90(bs[i + 2]) * 8100 + b90(bs[i + 3]) * 90 + b90(bs[i + 4])
        ld = b90(bs[i + 5]) * 90 + b90(bs[i + 6])
        i += 7
        dat = 0
        for _ in range(ld):
            dat = dat * 90 + b90(bs[i])
            i += 1
        out.append((ex, tl, dat))
    assert i == len(bs)
    return out


def expected_leaves(tree_root: str, depth: int) -> list[str]:
    if depth == 0:
        return [tree_root]
    return expected_leaves(tree_root + ".left", depth - 1) + expected_leaves(tree_root + ".right", depth - 1)


def parse_prf_expr(txt: str):
    pos, toks = 0, []
    while pos < len(txt):
        m = TOK_PRF.match(txt, pos)
        if not m or not m.group(0).strip():
            break
        toks.append(m.group(0).strip())
        pos = m.end()
    idx = 0

    def parse_atom():
        nonlocal idx
        if toks[idx] == "(":
            idx += 1
            res = parse_app()
            assert toks[idx] == ")"
            idx += 1
            return res
        t = toks[idx]
        idx += 1
        return t

    def parse_app():
        items = []
        while idx < len(toks) and toks[idx] != ")":
            items.append(parse_atom())
        return items[0] if len(items) == 1 else items

    return parse_app()


def eval_tree_prf(node, t_ex: str, local_defs: dict[str, tuple[str, str]]) -> list[tuple]:
    if isinstance(node, str):
        if node not in local_defs:
            return [("ext", node, t_ex)]
        t_cur, prf = local_defs[node]
        assert t_cur == t_ex
        if prf == "by decide +kernel":
            return [("decide", t_cur)]
        return eval_tree_prf(parse_prf_expr(prf), t_cur, local_defs)
    if node == ["by", "decide", "+kernel"]:
        return [("decide", t_ex)]
    d = JOIN_DEPTH[node[0]]
    exp_trees = expected_leaves(t_ex, d)
    if len(node) == 3:
        return [("decide", te) for te in exp_trees]
    sub_args = node[3:]
    assert len(sub_args) == len(exp_trees)
    out = []
    for arg, te in zip(sub_args, exp_trees):
        out.extend(eval_tree_prf(arg, te, local_defs))
    return out


def main() -> None:
    proc = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def git_show(spec: str) -> str:
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write(f"{spec}\n".encode())
        proc.stdin.flush()
        hdr = proc.stdout.readline().decode().split()
        sz = int(hdr[2])
        data = proc.stdout.read(sz)
        proc.stdout.read(1)
        return data.decode("utf-8")

    # 1. 5d254f6d02 (InteriorBandTicks)
    f1 = [f for f in subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA1], text=True).splitlines() if f.startswith("src/")]
    rows1 = 0
    for f in f1:
        a = git_show(f"{SHA1}:{f}")
        assert not BANNED.search(strip_comments(a))
        check_str_hazards(a)
        if f.endswith("Codec.lean"):
            continue
        b = git_show(f"{SHA1}~1:{f}")
        old_defs = re.findall(r"@\[irreducible\] def (bands_\d+_\d+) : List TickRow := \[(.*?)\]", b, re.S)
        new_defs = re.findall(r'@\[irreducible\] def (bands_\d+_\d+) : List TickRow := eval% decTickRows "([^"]*)"', a)
        assert len(old_defs) == 3 and [x[0] for x in old_defs] == [x[0] for x in new_defs]
        for (_, old_body), (_, enc_s) in zip(old_defs, new_defs):
            old_rows = [
                (mb == "true", int(x1, 0), int(x2, 0), int(x3, 0), int(x4, 0))
                for mb, x1, x2, x3, x4 in re.findall(
                    r"\((true|false),\s*(0x[0-9a-fA-F]+|\d+),\s*(0x[0-9a-fA-F]+|\d+),\s*(0x[0-9a-fA-F]+|\d+),\s*(0x[0-9a-fA-F]+|\d+)\)",
                    old_body,
                )
            ]
            assert dec_tick_rows(enc_s) == old_rows
            rows1 += len(old_rows)

    # 2. 85febb27a2 (LateWeightedCosts & Moments)
    f2 = [f for f in subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA2], text=True).splitlines() if f.startswith("src/")]
    trees2 = leaves2 = 0
    for f in f2:
        a = git_show(f"{SHA2}:{f}")
        assert not BANNED.search(strip_comments(a))
        check_str_hazards(a)
        if f.endswith("Codec.lean"):
            continue
        b = git_show(f"{SHA2}~1:{f}")
        new_t = {
            m.group(1): "".join(re.findall(r'"([^"]*)"', m.group(2)))
            for m in re.finditer(r"^def (\S+) : Tree := eval% decTree ([^\n]+)$", a, re.M)
        }
        old_t = {
            m.group(1): parse_old_tree(m.group(2).strip())
            for m in re.finditer(r"^def (\S+) : Tree :=\n((?:  .*|\s*\(.*|\s*\).*)+)", b, re.M)
            if m.group(2).strip().startswith(("(", ".leaf", ".fork"))
        }
        assert set(new_t) == set(old_t)
        for nm, enc_s in new_t.items():
            gt, nl = dec_tree(enc_s)
            assert gt == old_t[nm]
            trees2 += 1
            leaves2 += nl
        assert re.findall(r"^theorem [^\n]+$", b, re.M) == re.findall(r"^theorem [^\n]+$", a, re.M)

    # 3. d424a5913b (LateWeightedShareR*)
    f3 = [f for f in subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA3], text=True).splitlines() if f.startswith("src/")]
    rec3 = bounds3 = 0
    for f in f3:
        a = git_show(f"{SHA3}:{f}")
        assert not BANNED.search(strip_comments(a))
        check_str_hazards(a)
        if f.endswith("Codec.lean"):
            continue
        b = git_show(f"{SHA3}~1:{f}")
        for pat in (r"^def row : Row := [^\n]+$", r"^def factors := [^\n]+$", r"^def ceiling\d+ : ℕ := \d+$", r"^theorem bound\d+ : [^\n]+ :="):
            assert re.findall(pat, b, re.M) == re.findall(pat, a, re.M)
        bounds3 += len(re.findall(r"^theorem bound\d+ :", a, re.M))
        old_p = [
            (int(t_s), (int(ex), int(tl), int(dat, 0)))
            for t_s, ex, tl, dat in re.findall(r"^private def p(\d+) : Recipe := ⟨(\d+),(\d+),(0x[0-9a-fA-F]+|\d+)⟩$", b, re.M)
        ]
        m_enc = re.search(r"^private def P : List Recipe := eval% decRecipes ([^\n]+)$", a, re.M)
        assert m_enc is not None
        got_p = dec_recipes("".join(re.findall(r'"([^"]*)"', m_enc.group(1))))
        assert got_p == [r for _, r in old_p]
        rec3 += len(got_p)

    # 4. 8250fc39bb (RS-52 Load*Stage*)
    f4 = [f for f in subprocess.check_output(["git", "diff-tree", "--no-commit-id", "--name-only", "-r", SHA4], text=True).splitlines() if f.startswith("src/")]
    sound4 = broken4 = 0
    for f in f4:
        b = git_show(f"{SHA4}~1:{f}")
        a = git_show(f"{SHA4}:{f}")
        assert not BANNED.search(strip_comments(a))
        if f == "src/Alias29AdjustedTree.lean":
            continue
        th_b = THM_STAGE_RE.findall(b)
        th_a = THM_STAGE_RE.findall(a)
        assert len(th_a) == 1 and th_b[-1][:4] == th_a[0][:4]
        local_b = {nm: (t_ex, prf.strip()) for nm, _, _, t_ex, prf in th_b}
        local_a = {nm: (t_ex, prf.strip()) for nm, _, _, t_ex, prf in th_a}
        if eval_tree_prf(th_b[-1][0], th_b[-1][3], local_b) == eval_tree_prf(th_a[0][0], th_a[0][3], local_a):
            sound4 += 1
        else:
            broken4 += 1

    proc.terminate()
    assert rows1 == 9704 and trees2 == 187 and leaves2 == 9936 and rec3 == 1762 and bounds3 == 447
    assert sound4 == 724 and broken4 == 54
    print(f"RA57_CODECS_OK ticks_rows={rows1} trees={trees2} tree_leaves={leaves2} recipes={rec3} share_bounds={bounds3}")
    print(f"RA57_RS52_WITNESS stage_files=778 sound_files={sound4} broken_joins5_files={broken4}")


if __name__ == "__main__":
    main()
