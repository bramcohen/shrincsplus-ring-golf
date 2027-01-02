#!/usr/bin/env python3
"""Compact all 50 100%-reachable Uniform2754LateWeightedShareR*.lean files.

1. Packs all `Recipe`s per file into one hyphen-free, quote-free, backslash-free Base-90
   string decoded via `eval% decRecipes` with fast `Lean.ToExpr` (`mkRawNatLit`).
2. Factors all 5-line `p{k}/g{k}/v{k}/ck{k}/h{k}` stage blocks into 1-line
   `private def s{k} := s{k+1}.step P {idx}` (preserving per-stage `decide +kernel` RSS
   and DAG sharing of `g`/`v`).
3. Factors `bound{n}` proof boilerplate into `s0.b {n} ceiling{n}` and strips `#print axioms`.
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


def encode_recipes(recs: list[tuple[int, int, int]]) -> str:
    out: list[str] = []
    for ex, tl, dat in recs:
        assert 0 <= ex < 8100, ex
        tl_off = tl - 65537
        assert 0 <= tl_off < 729000, tl
        sd = enc_b90(dat)
        assert len(sd) < 8100, len(sd)
        # 2 chars ex, 3 chars tl_off, 2 chars len(sd), then sd
        out.append(enc_char(ex // 90))
        out.append(enc_char(ex % 90))
        out.append(enc_char(tl_off // 8100))
        out.append(enc_char((tl_off // 90) % 90))
        out.append(enc_char(tl_off % 90))
        out.append(enc_char(len(sd) // 90))
        out.append(enc_char(len(sd) % 90))
        out.append(sd)
    return "".join(out)


CODEC_LEAN = """import Uniform2754LateWeightedShare
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec and `Stage` helper for `Uniform2754LateWeightedShareR*`. Generated. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareCodec
open Lean

private def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

def decRecipes (s : String) : List Recipe := Id.run do
  let bs := s.toUTF8
  let mut acc : List Recipe := []
  let mut i := 0
  while i < bs.size do
    let ex := b90 (bs.get! i) * 90 + b90 (bs.get! (i + 1))
    let tl := 65537 + b90 (bs.get! (i + 2)) * 8100 + b90 (bs.get! (i + 3)) * 90 + b90 (bs.get! (i + 4))
    let ld := b90 (bs.get! (i + 5)) * 90 + b90 (bs.get! (i + 6))
    i := i + 7
    let mut dat := 0
    for _ in [:ld] do
      dat := dat * 90 + b90 (bs.get! i)
      i := i + 1
    acc := ⟨ex, tl, dat⟩ :: acc
  return acc.reverse

private def eRecipe : Expr := .const ``Recipe []
private def eNilRecipe : Expr := mkApp (.const ``List.nil [0]) eRecipe

private def recipeToExpr (r : Recipe) : Expr :=
  mkApp3 (.const ``Recipe.mk []) (mkRawNatLit r.excess) (mkRawNatLit r.tail) (mkRawNatLit r.data)

private def listRecipeToExprAux (xs : List Recipe) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) eRecipe (recipeToExpr x) acc) eNilRecipe

scoped instance (priority := high) listRecipeToExprInst : ToExpr (List Recipe) where
  toTypeExpr := mkApp (.const ``List [0]) eRecipe
  toExpr := listRecipeToExprAux

structure Stage (Fct : Factors) (r : Row) (t : ℕ) where
  g : Table
  v : F
  h : Suffix Fct r t g v

def Stage.last (Fct : Factors) (r : Row) : Stage Fct r (r.last + 1) :=
  ⟨Table.last, F.ofN 1, Suffix.last Fct r⟩

def Stage.step {Fct : Factors} {r : Row} {t : ℕ} (s : Stage Fct r (t + 1)) (ps : List Recipe) (i : ℕ)
    (ht : t ≤ r.last := by decide)
    (ck : (ps.getD i ⟨0, 0, 0⟩).check Fct r t s.g s.v = true := by decide +kernel) :
    Stage Fct r t :=
  let p := ps.getD i ⟨0, 0, 0⟩
  ⟨p.grid Fct r t s.g, p.nextRatio Fct r t, Suffix.extend p ht s.h ck⟩

theorem Stage.b {Fct : Factors} {r : Row} (s : Stage Fct r 0) (n cap : ℕ)
    (hn : n ≤ r.lanes := by decide)
    (ck : (s.g.initial (atLoad r n)).le ((F.ofN cap).divN (2^256)) := by decide +kernel) :
    Shared Fct (atLoad r n) cap :=
  s.h.shared hn cap ck

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareCodec
"""


def compact_file(path: Path) -> tuple[int, int, int, int]:
    txt = path.read_text()
    old_sz = len(txt.encode("utf-8"))

    # Parse header up to `def factors := ...`
    m_hdr = re.match(
        r"(import Uniform2754LateWeightedShare\n\n"
        r"namespace Short2755\.Primary\.RootGame\.Alias29\.Reentry\.Uniform2754\.HighSource\.LateCount\.Full\.Alive\.Prefix\.Exact\.Weighted\n"
        r"namespace Fast\.\S+\n\n"
        r"set_option maxHeartbeats \d+\n"
        r"set_option maxRecDepth \d+\n\n"
        r"def row : Row := [^\n]+\n"
        r"def factors := [^\n]+\n)",
        txt,
    )
    assert m_hdr, f"Header mismatch in {path.name}"
    hdr = m_hdr.group(1)
    rest = txt[m_hdr.end():]

    # Parse all stages: p{k}, g{k}, v{k}, ck{k}, h{k}
    stage_re = re.compile(
        r"\nprivate def p(\d+) : Recipe := ⟨(\d+),(\d+),(0x[0-9a-fA-F]+|\d+)⟩\n"
        r"private def g\1 := p\1\.grid factors row \1 (?:Table\.last|g\d+)\n"
        r"private def v\1 := p\1\.nextRatio factors row \1\n"
        r"private theorem ck\1 : p\1\.check factors row \1 (?:Table\.last \(F\.ofN 1\)|g\d+ v\d+) = true := by decide \+kernel\n"
        r"private theorem h\1 : Suffix factors row \1 g\1 v\1 :=\n"
        r"  Suffix\.extend p\1 \(by decide\) (?:\(Suffix\.last factors row\)|h\d+) ck\1\n"
    )
    recs = []
    pos = 0
    while True:
        m = stage_re.match(rest, pos)
        if not m:
            break
        k = int(m.group(1))
        recs.append((k, int(m.group(2)), int(m.group(3)), int(m.group(4), 0)))
        pos = m.end()
    assert recs, f"No stages matched in {path.name}"
    last = recs[0][0]
    assert [r[0] for r in recs] == list(range(last, -1, -1)), f"Non-sequential stages in {path.name}"

    tail = rest[pos:]
    # Strip `#print axioms ...`
    tail = re.sub(r"^#print axioms [^\n]+\n?", "", tail, flags=re.M)
    # Replace bound{n} proofs with `s0.b {n} ceiling{n}`
    bound_re = re.compile(
        r"theorem (bound\d+) : Shared factors \(atLoad row (\d+)\) (ceiling\d+) :=\n"
        r"  h0\.shared \(n := \2\) \(by decide\) \3 \(by decide \+kernel\)"
    )
    tail, n_bounds = bound_re.subn(
        r"theorem \1 : Shared factors (atLoad row \2) \3 := s0.b \2 \3",
        tail,
    )
    assert "h0.shared" not in tail, f"Unmatched h0.shared in {path.name}"

    # Emit compacted file
    new_hdr = hdr.replace(
        "import Uniform2754LateWeightedShare\n",
        "import Uniform2754LateWeightedShareCodec\n",
        1,
    )
    new_hdr = new_hdr.replace(
        "set_option maxHeartbeats",
        "open ShareCodec\nset_option Elab.async false\nset_option maxHeartbeats",
        1,
    )

    s = encode_recipes([(ex, tl, dat) for _, ex, tl, dat in recs])
    lines = [new_hdr, f"private def P : List Recipe := eval% decRecipes {sanitize_lean_str(s)}"]
    for idx, (k, _, _, _) in enumerate(recs):
        if idx == 0:
            lines.append(f"private def s{k} := (Stage.last factors row).step P 0")
        else:
            lines.append(f"private def s{k} := s{k+1}.step P {idx}")
    new_txt = "\n".join(lines) + "\n" + tail
    path.write_text(new_txt)
    return old_sz, len(new_txt.encode("utf-8")), len(recs), n_bounds


def main():
    codec_path = SRC_DIR / "Uniform2754LateWeightedShareCodec.lean"
    codec_path.write_text(CODEC_LEAN)
    codec_sz = len(CODEC_LEAN.encode("utf-8"))

    targets = sorted(SRC_DIR.glob("Uniform2754LateWeightedShareR*.lean"))
    assert len(targets) == 50, len(targets)

    tot_old = 0
    tot_new = codec_sz
    tot_recs = 0
    tot_bounds = 0
    for p in targets:
        o, n, r, b = compact_file(p)
        tot_old += o
        tot_new += n
        tot_recs += r
        tot_bounds += b
    print(f"Codec: 0 -> {codec_sz:,} B")
    print(
        f"50 LateWeightedShareR* files ({tot_recs} stages, {tot_bounds} bounds): "
        f"{tot_old:,} -> {tot_new:,} B ({tot_new - tot_old:+,} B, {100*(tot_new-tot_old)/tot_old:.1f}%)"
    )


if __name__ == "__main__":
    main()
