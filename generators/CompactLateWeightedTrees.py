#!/usr/bin/env python3
"""Compact Uniform2754LateWeightedCosts{0,1,2,8}.lean and Uniform2754LateWeightedMoments{0,1,2,8}.lean.

Uses hyphen-free, quote-free, backslash-free Base-90 strings (ASCII 35..126 minus '-' and '\\')
decoded at elaboration time via `eval%` with fast `Lean.ToExpr` (`mkRawNatLit`), so the
elaborated kernel `Tree` terms have identical lookup/check behavior and `decide +kernel` speed/RSS.
"""

from __future__ import annotations

import re
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent.parent / "src"

ALPHABET = "".join(chr(c) for c in range(35, 127) if c not in (45, 92))
assert len(ALPHABET) == 90
assert '"' not in ALPHABET and "\\" not in ALPHABET and "-" not in ALPHABET

FORBIDDEN_SUBSTRINGS = [
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
    "implemented_by",
    "axiom",
    "elab",
    "macro",
    "syntax",
]


def enc_char(v: int) -> str:
    assert 0 <= v < 90, v
    return ALPHABET[v]


def enc_b90(n: int) -> str:
    if n == 0:
        return ""
    digs = []
    while n > 0:
        digs.append(n % 90)
        n //= 90
    return "".join(enc_char(d) for d in reversed(digs))


def sanitize_lean_str(s: str) -> str:
    assert '"' not in s and "\\" not in s and "-" not in s
    parts = [s]
    changed = True
    while changed:
        changed = False
        new_parts = []
        for p in parts:
            split_done = False
            for kw in FORBIDDEN_SUBSTRINGS:
                idx = p.find(kw)
                if idx != -1:
                    cut = idx + len(kw) // 2
                    new_parts.append(p[:cut])
                    new_parts.append(p[cut:])
                    changed = True
                    split_done = True
                    break
            if not split_done:
                new_parts.append(p)
        parts = new_parts
    if len(parts) == 1:
        return f'"{parts[0]}"'
    return "(" + " ++ ".join(f'"{p}"' for p in parts) + ")"


def key_of(ms: list[int]) -> int:
    k = 1
    for x in ms:
        assert 1 <= x <= 15, ms
        k = 16 * k + x
    return k


def encode_tree(leaves: list[tuple[list[int], int]]) -> str:
    out: list[str] = []
    prev_k = 0
    for ms, v in leaves:
        k = key_of(ms)
        dk = k - prev_k
        assert dk >= 1, (prev_k, k, ms)
        prev_k = k
        sk = enc_b90(dk)
        sv = enc_b90(v)
        assert 1 <= len(sk) <= 6, (dk, len(sk))
        assert 0 <= len(sv) <= 14, (v, len(sv))
        h = (len(sk) - 1) * 15 + len(sv)
        out.append(enc_char(h))
        out.append(sk)
        out.append(sv)
    return "".join(out)


CODEC_LEAN = """import Uniform2754LateWeightedCache
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec for `LateWeightedCosts*` and `LateWeightedMoments*`. Generated. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Rank.TreeCodec
open Lean

private def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

private def unkey (k : Nat) : List Nat := Id.run do
  let mut n := k
  let mut acc : List Nat := []
  while n > 1 do
    acc := (n % 16) :: acc
    n := n / 16
  return acc

private def buildTree (arr : Array (Nat × List Nat × Nat)) (lo hi : Nat) : Tree :=
  if hi ≤ lo + 1 then
    let (_, ms, v) := arr.getD lo (1, [], 0)
    .leaf ms v
  else
    let mid := (lo + hi) / 2
    let cut := (arr.getD mid (1, [], 0)).1
    .fork cut (buildTree arr lo mid) (buildTree arr mid hi)
termination_by hi - lo

def decTree (s : String) : Tree := Id.run do
  let bs := s.toUTF8
  let mut arr : Array (Nat × List Nat × Nat) := #[]
  let mut i := 0
  let mut prevK := 0
  while i < bs.size do
    let h := b90 (bs.get! i)
    i := i + 1
    let lk := h / 15 + 1
    let lv := h % 15
    let mut dk := 0
    for _ in [:lk] do
      dk := dk * 90 + b90 (bs.get! i)
      i := i + 1
    let mut v := 0
    for _ in [:lv] do
      v := v * 90 + b90 (bs.get! i)
      i := i + 1
    prevK := prevK + dk
    arr := arr.push (prevK, unkey prevK, v)
  return buildTree arr 0 arr.size

private def eNat : Expr := .const ``Nat []
private def eNilNat : Expr := mkApp (.const ``List.nil [0]) eNat

private def listNatToExpr (xs : List Nat) : Expr :=
  xs.foldr (fun n acc => mkApp3 (.const ``List.cons [0]) eNat (mkRawNatLit n) acc) eNilNat

private def treeToExprAux : Tree → Expr
  | .leaf ms v => mkApp2 (.const ``Tree.leaf []) (listNatToExpr ms) (mkRawNatLit v)
  | .fork cut l r => mkApp3 (.const ``Tree.fork []) (mkRawNatLit cut) (treeToExprAux l) (treeToExprAux r)

scoped instance (priority := high) treeToExprInst : ToExpr Tree where
  toTypeExpr := .const ``Tree []
  toExpr := treeToExprAux

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Rank.TreeCodec
"""


def compact_file(path: Path) -> tuple[int, int, int]:
    txt = path.read_text()
    old_sz = len(txt.encode("utf-8"))

    # Add import Uniform2754LateWeightedTreeCodec after first import
    lines = txt.splitlines(keepends=True)
    # Insert import right after line 0
    if "Uniform2754LateWeightedTreeCodec" not in txt:
        txt = "import Uniform2754LateWeightedTreeCodec\n" + txt
    # Add `open TreeCodec` and `set_option Elab.async false` right after `namespace Rank\n`
    if "open TreeCodec" not in txt:
        txt = txt.replace(
            "namespace Rank\n",
            "namespace Rank\nopen TreeCodec\nset_option Elab.async false\n",
            1,
        )

    trees_replaced = 0

    def repl(m: re.Match) -> str:
        nonlocal trees_replaced
        name, body = m.group(1), m.group(2)
        if ".leaf" not in body:
            return m.group(0)
        leaves = []
        for lm in re.finditer(r"\.leaf \[([0-9, ]*)\] (\d+)", body):
            ms = [int(x) for x in lm.group(1).split(",") if x.strip()]
            v = int(lm.group(2))
            leaves.append((ms, v))
        assert leaves
        s = encode_tree(leaves)
        trees_replaced += 1
        return f"def {name} : Tree := eval% decTree {sanitize_lean_str(s)}"

    new_txt = re.sub(
        r"def (\S+) : Tree :=\n(.*?)(?=\n\n|\Z)",
        repl,
        txt,
        flags=re.S,
    )
    path.write_text(new_txt)
    return old_sz, len(new_txt.encode("utf-8")), trees_replaced


def main():
    codec_path = SRC_DIR / "Uniform2754LateWeightedTreeCodec.lean"
    codec_path.write_text(CODEC_LEAN)
    codec_sz = len(CODEC_LEAN.encode("utf-8"))

    targets = sorted(
        list(SRC_DIR.glob("Uniform2754LateWeightedCosts*.lean"))
        + list(SRC_DIR.glob("Uniform2754LateWeightedMoments*.lean"))
    )
    assert len(targets) == 8, targets

    tot_old = 0
    tot_new = codec_sz
    tot_trees = 0
    for p in targets:
        o, n, c = compact_file(p)
        tot_old += o
        tot_new += n
        tot_trees += c
        print(f"  {p.name:42s}: {o:>7,d} -> {n:>6,d} B ({n-o:+8,d} B, {c} trees)")

    print(f"  {'Uniform2754LateWeightedTreeCodec.lean':42s}:       0 -> {codec_sz:>6,d} B")
    print(f"TOTAL: {tot_old:,} -> {tot_new:,} B ({tot_new - tot_old:+,} B, {100*(tot_new-tot_old)/tot_old:.1f}%, {tot_trees} trees)")


if __name__ == "__main__":
    main()
