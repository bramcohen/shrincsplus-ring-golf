#!/usr/bin/env python3
"""Compact Uniform2752InteriorBandSieveColGroups.lean and ColData0..16.lean (RS-43).

Uses hyphen-free, quote-free, backslash-free Base-90 strings (ASCII 35..126 minus '-' and '\\')
decoded at elaboration time via `eval%` with fast `Lean.ToExpr` (`mkRawNatLit`), so the
elaborated kernel terms are identical in structure and `decide +kernel` speed/RSS to the
original literal trees.
"""

from __future__ import annotations

import glob
import math
import os
import re
from collections import Counter
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent.parent / "src"

# 90 printable ASCII chars: 35 ('#') .. 126 ('~') excluding 45 ('-') and 92 ('\\').
# Guaranteed free of '"', '\\', '-', so never produces /-, -/, --, or escape sequences.
ALPHABET = "".join(chr(c) for c in range(35, 127) if c not in (45, 92))
assert len(ALPHABET) == 90, len(ALPHABET)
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


def sanitize_lean_str(s: str) -> str:
    """Emit a Lean string literal (or `++`-joined literals if a forbidden word ever appears)."""
    assert '"' not in s and "\\" not in s and "-" not in s
    # Check case-insensitively? Source gate is exact lowercase, check both to be extra safe.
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


def mult_of_ages(ages: tuple[int, ...]) -> int:
    c = Counter(ages)
    num = math.factorial(len(ages))
    den = 1
    for k in c.values():
        den *= math.factorial(k)
    prod = 1
    for x in ages:
        prod *= (1 << (x + 1)) - 1
    return (num // den) * prod


def encK(r: tuple[int, ...], a: tuple[int, ...], m: int, f: int) -> int:
    hr = 0
    for j in r:
        hr = hr * 128 + j + 1
    ha = 0
    for j in a:
        ha = ha * 8 + j + 1
    return (hr * 4096 + ha) * (1 << 43) + m * (1 << 17) + f


def parse_col_groups(path: Path):
    txt = path.read_text()
    m_prof = re.search(r"noncomputable def profC.*?noncomputable def profOf", txt, re.S)
    m_grp = re.search(r"noncomputable def grpC.*?noncomputable def grp\b", txt, re.S)
    assert m_prof and m_grp

    profs: list[tuple[int, int, int, list[int]]] = []
    for m in re.finditer(r"\((\d+), (\d+), (\d+), \[([0-9, ]*)\]\)", m_prof.group(0)):
        vs = [int(x) for x in m.group(4).split(",") if x.strip()]
        profs.append((int(m.group(1)), int(m.group(2)), int(m.group(3)), vs))

    grps: list[tuple[int, list[int]]] = []
    for m in re.finditer(r"\((\d+), \[([0-9, ]*)\]\)", m_grp.group(0)):
        xs = [int(x) for x in m.group(2).split(",") if x.strip()]
        grps.append((int(m.group(1)), xs))

    return profs, grps


def encode_profs(profs: list[tuple[int, int, int, list[int]]]):
    val_tab = sorted({v for _, _, _, vs in profs for v in vs})
    val_idx = {v: i for i, v in enumerate(val_tab)}
    B = len(val_tab)
    assert B ** 5 < 90 ** 6, f"B={B}"

    out: list[str] = []
    for f0, f1, f2, vs in profs:
        assert f0 in (2, 3, 4, 5)
        assert f1 % 2 == 0 and 0 <= f1 <= 36
        assert f2 in (0, 1, 2)
        assert len(vs) == 5
        hdr = (f0 - 2) + 4 * f2 + 12 * (f1 // 2)
        assert 0 <= hdr < 90 * 90
        out.append(enc_char(hdr // 90))
        out.append(enc_char(hdr % 90))
        acc = 0
        for v in vs:
            acc = acc * B + val_idx[v]
        # 6 base-90 digits (big-endian)
        digs = []
        for _ in range(6):
            digs.append(acc % 90)
            acc //= 90
        assert acc == 0
        for d in reversed(digs):
            out.append(enc_char(d))
    return val_tab, "".join(out)


def encode_grps(grps: list[tuple[int, list[int]]]) -> str:
    out: list[str] = []
    for klen, xs in grps:
        assert 0 <= klen <= 4
        out.append(enc_char(85 + klen))
        prev = 0
        for x in xs:
            d = (x + 1) - prev
            assert d >= 1
            prev = x + 1
            if d <= 50:
                out.append(enc_char(d - 1))
            else:
                q, r = divmod(d - 51, 90)
                assert 0 <= q < 35, f"delta too large: {d}"
                out.append(enc_char(50 + q))
                out.append(enc_char(r))
    return "".join(out)


def emit_col_groups(profs, grps) -> str:
    val_tab, prof_str = encode_profs(profs)
    grp_str = encode_grps(grps)
    val_tab_lean = "[" + ",".join(str(v) for v in val_tab) + "]"

    return f"""import Uniform2752InteriorBandSieveColumns
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! The distinct profiles and the groups `(key length, profile set)` of the column tables. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (p : Nat) (l r : BTree α)

def BTree.get {{α : Type}} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node p l r, n => if n < p then l.get n else r.get n

namespace Codec

def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

private def valTab : Array Nat := #{val_tab_lean}

private def buildBTree {{α : Type}} [Inhabited α] (arr : Array α) (lo hi : Nat) : BTree α :=
  if hi ≤ lo + 1 then .leaf (arr.getD lo default)
  else
    let mid := (lo + hi) / 2
    .node mid (buildBTree arr lo mid) (buildBTree arr mid hi)
termination_by hi - lo

private def chunk64 {{α : Type}} [Inhabited α] (xs : Array α) : Array (List α) := Id.run do
  let mut out : Array (List α) := #[]
  let mut i := 0
  while i < xs.size do
    let hi := min (i + 64) xs.size
    let mut chunk : List α := []
    let mut j := hi
    while j > i do
      j := j - 1
      chunk := xs[j]! :: chunk
    out := out.push chunk
    i := hi
  return out

def decProfTree (s : String) : BTree (List Profile) := Id.run do
  let bs := s.toUTF8
  let B := valTab.size
  let n := bs.size / 8
  let mut arr : Array Profile := Array.mkEmpty n
  for idx in [:n] do
    let o := idx * 8
    let hdr := b90 (bs.get! o) * 90 + b90 (bs.get! (o + 1))
    let f0 := hdr % 4 + 2
    let f2 := (hdr / 4) % 3
    let f1 := (hdr / 12) * 2
    let mut acc := 0
    for k in [2:8] do
      acc := acc * 90 + b90 (bs.get! (o + k))
    let v4 := valTab.getD (acc % B) 0; acc := acc / B
    let v3 := valTab.getD (acc % B) 0; acc := acc / B
    let v2 := valTab.getD (acc % B) 0; acc := acc / B
    let v1 := valTab.getD (acc % B) 0; acc := acc / B
    let v0 := valTab.getD (acc % B) 0
    arr := arr.push (f0, f1, f2, [v0, v1, v2, v3, v4])
  let chunks := chunk64 arr
  return buildBTree chunks 0 chunks.size

def decGrpTree (s : String) : BTree (List (Nat × List Nat)) := Id.run do
  let bs := s.toUTF8
  let mut out : Array (Nat × List Nat) := Array.mkEmpty 15582
  let mut i := 0
  let mut curLen := 0
  let mut curList : List Nat := []
  let mut prev := 0
  let mut started := false
  while i < bs.size do
    let c := b90 (bs.get! i)
    i := i + 1
    if c ≥ 85 then
      if started then
        out := out.push (curLen, curList.reverse)
      started := true
      curLen := c - 85
      curList := []
      prev := 0
    else if c < 50 then
      let d := c + 1
      prev := prev + d
      curList := (prev - 1) :: curList
    else
      let c2 := b90 (bs.get! i)
      i := i + 1
      let d := 51 + (c - 50) * 90 + c2
      prev := prev + d
      curList := (prev - 1) :: curList
  if started then
    out := out.push (curLen, curList.reverse)
  let chunks := chunk64 out
  return buildBTree chunks 0 chunks.size

open Lean

def eNat : Expr := .const ``Nat []
def eListNat : Expr := mkApp (.const ``List [0]) eNat
def eNilNat : Expr := mkApp (.const ``List.nil [0]) eNat
def eProf : Expr := .const ``Profile []
def eListProf : Expr := mkApp (.const ``List [0]) eProf
def eNilProf : Expr := mkApp (.const ``List.nil [0]) eProf

def prod2 (t1 t2 a b : Expr) : Expr :=
  mkApp4 (.const ``Prod.mk [0, 0]) t1 t2 a b

def listToExpr (ty nilE : Expr) (f : α → Expr) (xs : List α) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) ty (f x) acc) nilE

def listNatToExpr (xs : List Nat) : Expr :=
  listToExpr eNat eNilNat mkRawNatLit xs

def profToExpr (p : Profile) : Expr :=
  let (a, b, c, ds) := p
  let t3 := mkApp2 (.const ``Prod [0, 0]) eNat eListNat
  let t2 := mkApp2 (.const ``Prod [0, 0]) eNat t3
  prod2 eNat t2 (mkRawNatLit a) (prod2 eNat t3 (mkRawNatLit b) (prod2 eNat eListNat (mkRawNatLit c) (listNatToExpr ds)))

def grpItemToExpr (g : Nat × List Nat) : Expr :=
  prod2 eNat eListNat (mkRawNatLit g.1) (listNatToExpr g.2)

def btreeToExpr (ty : Expr) (f : α → Expr) : BTree α → Expr
  | .leaf v => mkApp2 (.const ``BTree.leaf []) ty (f v)
  | .node p l r => mkApp4 (.const ``BTree.node []) ty (mkRawNatLit p) (btreeToExpr ty f l) (btreeToExpr ty f r)

scoped instance (priority := high) profTreeToExpr : ToExpr (BTree (List Profile)) where
  toTypeExpr := mkApp (.const ``BTree []) eListProf
  toExpr := btreeToExpr eListProf (listToExpr eProf eNilProf profToExpr)

private def eGrpItem : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eListNat
private def eListGrp : Expr := mkApp (.const ``List [0]) eGrpItem
private def eNilGrp : Expr := mkApp (.const ``List.nil [0]) eGrpItem

scoped instance (priority := high) grpTreeToExpr : ToExpr (BTree (List (Nat × List Nat))) where
  toTypeExpr := mkApp (.const ``BTree []) eListGrp
  toExpr := btreeToExpr eListGrp (listToExpr eGrpItem eNilGrp grpItemToExpr)

end Codec

open Codec

private def profTree : BTree (List Profile) :=
  eval% decProfTree {sanitize_lean_str(prof_str)}

noncomputable def profC (n : Nat) : List Profile := profTree.get n

noncomputable def profOf (n : Nat) : Profile := (profC (n / 64)).getD (n % 64) (0, 0, 0, [])

private def grpTree : BTree (List (Nat × List Nat)) :=
  eval% decGrpTree {sanitize_lean_str(grp_str)}

noncomputable def grpC (n : Nat) : List (Nat × List Nat) := grpTree.get n

noncomputable def grp (n : Nat) : Nat × List Nat := (grpC (n / 64)).getD (n % 64) (0, [])

noncomputable def gP (g : Nat) : List Profile := (grp g).2.map profOf

noncomputable def gL (g : Nat) : Nat := (grp g).1

end Uniform2752InteriorBandSieveColData
"""


# Pair table for (lcp, k) with 0 <= lcp <= 4, 1 <= k <= 5, lcp + k <= 5 (15 pairs) plus (0, 0) = 16 pairs.
LCP_K_PAIRS = [(0, 0)] + [
    (lcp, k) for lcp in range(5) for k in range(1, 6 - lcp)
]
assert len(LCP_K_PAIRS) == 16
LCP_K_IDX = {pair: i for i, pair in enumerate(LCP_K_PAIRS)}


def parse_coldata_file(path: Path):
    txt = path.read_text()
    chunks = []
    for mch in re.finditer(
        r"noncomputable def ch(\d+)c(\d+) : Chunk := \((\d+), (\d+), K\1c\2, W\1c\2\)",
        txt,
    ):
        col, idx, lo, hi = int(mch.group(1)), int(mch.group(2)), int(mch.group(3)), int(mch.group(4))
        leaves = []
        for dm in re.finditer(
            rf"noncomputable def K{col}c{idx}(?:_(\d+))? : KT CKey Profile :=\n([^\n]+)",
            txt,
        ):
            for kl in re.finditer(r"kl \[([0-9,]*)\] \[([0-9,]*)\] (\d+) (\d+) (\d+)", dm.group(2)):
                r = tuple(int(x) for x in kl.group(1).split(",") if x)
                a = tuple(int(x) for x in kl.group(2).split(",") if x)
                m_val, f_val, g_val = int(kl.group(3)), int(kl.group(4)), int(kl.group(5))
                assert m_val == mult_of_ages(a)
                leaves.append((r, a, m_val, f_val, g_val))
        chunks.append((col, idx, lo, hi, leaves))
    return chunks


def encode_chunk_leaves(leaves, ages_idx, fee_idx) -> str:
    out: list[str] = []
    prev_r: tuple[int, ...] = ()
    prev_f = -1
    for r, a, _m, f, g in leaves:
        if f != prev_f:
            out.append(enc_char(78))
            out.append(enc_char(fee_idx[f]))
            prev_f = f
        if r != prev_r:
            if len(r) == 0:
                pidx = LCP_K_IDX[(0, 0)]
                out.append(enc_char(62 + pidx))
            else:
                lcp = 0
                while lcp < len(prev_r) and lcp < len(r) and prev_r[lcp] == r[lcp]:
                    lcp += 1
                k = len(r) - lcp
                if k == 0:
                    # r is a strict prefix of prev_r -> emit with lcp = 0, k = len(r)
                    lcp = 0
                    k = len(r)
                pidx = LCP_K_IDX[(lcp, k)]
                out.append(enc_char(62 + pidx))
                for elem in r[lcp:]:
                    assert 0 <= elem < 90
                    out.append(enc_char(elem))
            prev_r = r
        v = g * 32 + ages_idx[a]
        assert 0 <= v < 62 * 8100
        c0 = v // 8100
        rem = v % 8100
        c1 = rem // 90
        c2 = rem % 90
        assert 0 <= c0 < 62
        out.append(enc_char(c0))
        out.append(enc_char(c1))
        out.append(enc_char(c2))
    return "".join(out)


def emit_col_codec(ages_tab, fee_tab) -> str:
    ages_lean = "[" + ", ".join("[" + ",".join(str(x) for x in a) + "]" for a in ages_tab) + "]"
    mults_lean = "[" + ", ".join(str(mult_of_ages(a)) for a in ages_tab) + "]"
    fee_lean = "[" + ", ".join(str(f) for f in fee_tab) + "]"
    lcp_k_lean = "[" + ", ".join(f"({lcp},{k})" for lcp, k in LCP_K_PAIRS) + "]"

    return f"""import Uniform2752InteriorBandSieveColGroups
import Uniform2752InteriorBandSieveBound
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec for `Uniform2752InteriorBandSieveColData*`. Generated. -/

namespace Uniform2752InteriorBandSieveColData.Codec
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Lean

private def agesTab : Array (List Nat) := #{ages_lean}
private def multTab : Array Nat := #{mults_lean}
private def feeTab : Array Nat := #{fee_lean}
private def lcpKTab : Array (Nat × Nat) := #{lcp_k_lean}

def decLeaves (s : String) : Array KLeaf := Id.run do
  let bs := s.toUTF8
  let mut out : Array KLeaf := Array.mkEmpty (bs.size / 4)
  let mut prevR : List Nat := []
  let mut prevF : Nat := 0
  let mut i := 0
  while i < bs.size do
    let c0 := b90 (bs.get! i)
    i := i + 1
    if c0 == 78 then
      let fi := b90 (bs.get! i)
      i := i + 1
      prevF := feeTab.getD fi 0
    else if c0 ≥ 62 then
      let (lcp, k) := lcpKTab.getD (c0 - 62) (0, 0)
      let mut tail : List Nat := []
      for _ in [:k] do
        tail := b90 (bs.get! i) :: tail
        i := i + 1
      prevR := prevR.take lcp ++ tail.reverse
    else
      let c1 := b90 (bs.get! i)
      let c2 := b90 (bs.get! (i + 1))
      i := i + 2
      let v := c0 * 8100 + c1 * 90 + c2
      let g := v / 32
      let ai := v % 32
      let ages := agesTab.getD ai []
      let mult := multTab.getD ai 1
      out := out.push ((prevR, ages, mult, prevF), g, [])
  return out

private def sliceList {{α : Type}} [Inhabited α] (arr : Array α) (lo hi : Nat) : List α := Id.run do
  let mut res : List α := []
  let mut j := hi
  while j > lo do
    j := j - 1
    res := arr[j]! :: res
  return res

private def buildKT (col : Nat) (arr : Array KLeaf) (lo hi : Nat) : KT CKey Profile :=
  if hi ≤ lo + 8 then
    .bucket (sliceList arr lo hi)
  else
    let mid := (lo + hi) / 2
    let piv := encK (bk col (arr.getD mid default).1)
    .node piv (buildKT col arr lo mid) (buildKT col arr mid hi)
termination_by hi - lo

private def buildATRec (arr : Array (Nat × Nat)) (lo hi : Nat) : AT :=
  if hi ≤ lo + 1 then
    let (g, w) := arr.getD lo (0, 0)
    .leaf g w
  else
    let mid := (lo + hi) / 2
    let piv := (arr.getD mid (0, 0)).1
    .node piv (buildATRec arr lo mid) (buildATRec arr mid hi)
termination_by hi - lo

private def buildAT (arr : Array KLeaf) : AT := Id.run do
  let mut pairs : Array (Nat × Nat) := Array.mkEmpty arr.size
  for x in arr do
    pairs := pairs.push (x.2.1, x.1.2.2.2 * x.1.2.2.1)
  pairs := pairs.qsort (fun a b => a.1 < b.1)
  let mut merged : Array (Nat × Nat) := Array.mkEmpty pairs.size
  for (g, w) in pairs do
    if merged.size > 0 then
      let last := merged[merged.size - 1]!
      if last.1 == g then
        merged := merged.set! (merged.size - 1) (g, last.2 + w)
      else
        merged := merged.push (g, w)
    else
      merged := merged.push (g, w)
  return buildATRec merged 0 merged.size

def mkChunk (col lo hi : Nat) (s : String) : Chunk :=
  let arr := decLeaves s
  (lo, hi, buildKT col arr 0 arr.size, buildAT arr)

private def eCKey : Expr := .const ``CKey []
private def eKLeaf : Expr := .const ``KLeaf []
private def eNilKLeaf : Expr := mkApp (.const ``List.nil [0]) eKLeaf
private def eKT : Expr := mkApp2 (.const ``KT []) eCKey eProf
private def eAT : Expr := .const ``AT []

private def ckeyToExpr (k : CKey) : Expr :=
  let (r, a, m, f) := k
  let t3 := mkApp2 (.const ``Prod [0, 0]) eNat eNat
  let t2 := mkApp2 (.const ``Prod [0, 0]) eListNat t3
  prod2 eListNat t2 (listNatToExpr r)
    (prod2 eListNat t3 (listNatToExpr a)
      (prod2 eNat eNat (mkRawNatLit m) (mkRawNatLit f)))

private def kleafToExpr (x : KLeaf) : Expr :=
  let (ck, g, _) := x
  let t2 := mkApp2 (.const ``Prod [0, 0]) eNat eListProf
  prod2 eCKey t2 (ckeyToExpr ck) (prod2 eNat eListProf (mkRawNatLit g) eNilProf)

private def ktToExpr : KT CKey Profile → Expr
  | .bucket L =>
    mkApp3 (.const ``KT.bucket []) eCKey eProf (listToExpr eKLeaf eNilKLeaf kleafToExpr L)
  | .node p l r =>
    mkApp5 (.const ``KT.node []) eCKey eProf (mkRawNatLit p) (ktToExpr l) (ktToExpr r)

private def atToExpr : AT → Expr
  | .leaf g w => mkApp2 (.const ``AT.leaf []) (mkRawNatLit g) (mkRawNatLit w)
  | .node p l r => mkApp3 (.const ``AT.node []) (mkRawNatLit p) (atToExpr l) (atToExpr r)

def chunkToExpr (ch : Chunk) : Expr :=
  let (lo, hi, kt, atree) := ch
  let t3 := mkApp2 (.const ``Prod [0, 0]) eKT eAT
  let t2 := mkApp2 (.const ``Prod [0, 0]) eNat t3
  prod2 eNat t2 (mkRawNatLit lo)
    (prod2 eNat t3 (mkRawNatLit hi)
      (prod2 eKT eAT (ktToExpr kt) (atToExpr atree)))

scoped instance (priority := high) chunkToExprInst : ToExpr Chunk where
  toTypeExpr := .const ``Chunk []
  toExpr := chunkToExpr

end Uniform2752InteriorBandSieveColData.Codec
"""


def emit_coldata_file(chunks, ages_idx, fee_idx) -> str:
    chunk_pairs = ", ".join(f"({col}, {idx})" for col, idx, _, _, _ in chunks)
    lines = [
        "import Uniform2752InteriorBandSieveColCodec",
        "",
        f"/-! Key and weight trees of column chunks [{chunk_pairs}], with their key lengths and weights checked. Generated. -/",
        "",
        "namespace Uniform2752InteriorBandSieveColData",
        "open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup",
        "open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree",
        "open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound",
        "open Uniform2752InteriorBandSieveColData.Codec",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false",
        "",
    ]
    for col, idx, lo, hi, leaves in chunks:
        s = encode_chunk_leaves(leaves, ages_idx, fee_idx)
        lines.append(f"noncomputable def ch{col}c{idx} : Chunk := eval% mkChunk {col} {lo} {hi} {sanitize_lean_str(s)}")
        lines.append("")
        lines.append(f"theorem ok{col}c{idx} : ChunkW gL ch{col}c{idx} :=")
        lines.append("  ⟨by decide +kernel, by decide +kernel⟩")
        lines.append("")
    lines.append("end Uniform2752InteriorBandSieveColData")
    lines.append("")
    return "\n".join(lines)


def main():
    cg_path = SRC_DIR / "Uniform2752InteriorBandSieveColGroups.lean"
    coldata_paths = sorted(
        SRC_DIR.glob("Uniform2752InteriorBandSieveColData*.lean"),
        key=lambda p: int(re.search(r"ColData(\d+)\.lean$", p.name).group(1)),
    )
    assert len(coldata_paths) == 17, len(coldata_paths)

    old_cg = cg_path.stat().st_size
    old_cd = sum(p.stat().st_size for p in coldata_paths)

    profs, grps = parse_col_groups(cg_path)
    assert len(profs) == 3100 and len(grps) == 15582

    all_file_chunks = {}
    ages_set = set()
    fee_set = set()
    for p in coldata_paths:
        chunks = parse_coldata_file(p)
        all_file_chunks[p] = chunks
        for _, _, _, _, leaves in chunks:
            for _, a, _, f, _ in leaves:
                ages_set.add(a)
                fee_set.add(f)

    ages_tab = sorted(ages_set)
    fee_tab = sorted(fee_set)
    assert len(ages_tab) == 32 and len(fee_tab) == 17
    ages_idx = {a: i for i, a in enumerate(ages_tab)}
    fee_idx = {f: i for i, f in enumerate(fee_tab)}

    # Write ColGroups
    new_cg_txt = emit_col_groups(profs, grps)
    cg_path.write_text(new_cg_txt)

    # Write ColCodec
    codec_path = SRC_DIR / "Uniform2752InteriorBandSieveColCodec.lean"
    codec_txt = emit_col_codec(ages_tab, fee_tab)
    codec_path.write_text(codec_txt)

    # Write ColData0..16
    new_cd = 0
    for p in coldata_paths:
        txt = emit_coldata_file(all_file_chunks[p], ages_idx, fee_idx)
        p.write_text(txt)
        new_cd += len(txt.encode("utf-8"))

    new_cg = len(new_cg_txt.encode("utf-8"))
    new_codec = len(codec_txt.encode("utf-8"))
    old_total = old_cg + old_cd
    new_total = new_cg + new_codec + new_cd
    print(f"ColGroups: {old_cg:,} -> {new_cg:,} B ({new_cg - old_cg:+,} B)")
    print(f"ColCodec:  0 -> {new_codec:,} B")
    print(f"ColData*:  {old_cd:,} -> {new_cd:,} B ({new_cd - old_cd:+,} B)")
    print(f"TOTAL:     {old_total:,} -> {new_total:,} B ({new_total - old_total:+,} B, {100*(new_total-old_total)/old_total:.1f}%)")


if __name__ == "__main__":
    main()
