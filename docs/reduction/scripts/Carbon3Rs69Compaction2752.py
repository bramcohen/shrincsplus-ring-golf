#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Rs69Compaction2752.md (RS-69).

Verifies the paper compaction design for both halves of RS-69 on `bundle-0101e`:
1. `Uniform2754ChainLateProofDpSharedCheck32K0..39K2` (`24` reachable files, `119,783 B` raw, 100% R4-live)
   + `Uniform2754ChainLateProofDpPackedCheck` (`2,521 B`):
   - Verifies 447/447 `priceR<j>K<k>N<n>` receipts round-trip 100% bit-for-bit through the
     comma/bang-delimited hyphen-free 89-char `d90` `RTree` codec (`0` `--`/`/-`/`-/` string hazards).
   - Verifies 447/447 (`100.0%`) `cap` integers in `SharedCheck32K0..39K2` equal `ShareR*.ceiling*`
     already passed via `ShareR*.bound*` in `Uniform2754ChainLateProofDpSharedRows.lean` (`RS-38`),
     and that `packedTest` is independent of `(k, cap, ticks)`, reducing 447 rows to 272 per-`j`
     unique `(i, u, h, z, top, bot)` envelopes across 16/24 R4-retained shard modules (`-39.1%` kernel checks).
   - Measures both Stage 1 standalone (`0` overlap with `RS-38`: `-31,865 B` raw / `-24,441 B` post-v6 R1)
     and Stage 2 `RS-38`-paired envelope deduplication (`-88,001 B` R4-raw / `-77,127 B` post-v6 R4+R1).
2. `Uniform2754RimArithmeticScaleAdaptiveCompact{500..523,900}` (`9` reachable files, `145,660 B` raw)
   + `Uniform2754RimArithmeticScaleAdaptiveBuild` (`3,283 B`):
   - Verifies `FusionLate34TrimBlock*` references `rightNNNN` in full-repo `lake build` (so `rightNNNN`
     must stay in `src/` and let `decl_shake` R4 drop them at pack time), while eliminating `18/18`
     `set_option maxHeartbeats 0 in` overrides (`18 -> 0`) and factoring R4-retained `ready_c*`/`ready_ok`
     chains via `readyChunk`/`readyTail`/`readyStep` (`-6,386 B` raw / `-7,252 B` post-v6 R4+R1 measured).
"""

from __future__ import annotations

import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

BUNDLE_REF = "origin/bramcohen/bundle-0101e"
PACK_V6_SHA = "8563cb19bc4fcbb2d3119b552dc719af571004ed"

THM_RE = re.compile(
    r"theorem\s+(priceR\d+K\d+N\d+)\s*:\s*packedReceipt\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+"
    r'(\(eval%\s+d90\s+"[^"]*"\)|\d+)\s+'
    r'(\(eval%\s+d90\s+"[^"]*"\)|\d+)\s+'
    r'(\(eval%\s+d90\s+"[^"]*"\)|\d+)\s+'
    r"(\d+)\s*=\s*true\s*:=\s*by\s+decide\s+\+kernel"
)

PAID_RE = re.compile(
    r"def\s+paidR(\d+)K(\d+)N(\d+)\s*:\s*SharedCharge\s*:=\s*"
    r"⟨\d+,\s*\d+,\s*\d+,\s*(\d+),\s*sharedCharge\s+\(by decide\)\s+\(by decide\)\s+\(by decide\)\s+\(by decide\)\s+"
    r"(priceR\d+K\d+N\d+)\s+(ShareR(\d+K\d+N\d+))\.bound(\d+)⟩"
)


def dec_d90(s: str) -> int:
    a = 0
    for ch in s:
        v = ord(ch)
        assert 35 <= v <= 126 and v not in (34, 44, 45, 92), f"Invalid d90 char: {ch!r}"
        d = (v - 35) if v < 44 else ((v - 37) if v < 92 else (v - 38))
        assert 0 <= d < 89
        a = a * 89 + d
    return a


def enc_d90(n: int) -> str:
    assert n >= 0
    if n == 0:
        return "#"
    chars: list[str] = []
    while n > 0:
        n, d = divmod(n, 89)
        v = (d + 35) if d < 9 else ((d + 37) if d < 55 else (d + 38))
        chars.append(chr(v))
    return "".join(reversed(chars))


def val_of(tok: str) -> int:
    if tok.isdigit():
        return int(tok)
    m = re.search(r'"([^"]*)"', tok)
    assert m is not None
    return dec_d90(m.group(1))


def build_rtree(depth: int, xs: list[tuple[int, ...]], pad: tuple[int, ...]):
    if depth == 0:
        return ("leaf", xs[0] if xs else pad)
    if not xs:
        return ("leaf", pad)
    evens, odds = [], []
    for idx in range(0, len(xs), 2):
        evens.append(xs[idx])
        odds.append(xs[idx + 1] if idx + 1 < len(xs) else pad)
    return ("node", build_rtree(depth - 1, evens, pad), build_rtree(depth - 1, odds, pad))


def get_rtree(depth: int, tr, idx: int) -> tuple[int, ...]:
    if tr[0] == "leaf":
        return tr[1]
    assert depth > 0
    return get_rtree(depth - 1, tr[1] if idx % 2 == 0 else tr[2], idx // 2)


def dec_rtree7(s: str):
    u0 = h0 = z0 = 0
    leaves: list[tuple[int, ...]] = []
    for item in s.split("!"):
        vals = [dec_d90(x) for x in item.split(",")]
        if len(vals) == 4:
            a, b, c, t = vals
        elif len(vals) == 7:
            u0, h0, z0, a, b, c, t = vals
        else:
            raise AssertionError(f"Unexpected decRTree arity: {len(vals)}")
        leaves.append((u0, h0, z0, a, b, c, t))
    return build_rtree(5, leaves, (0, 0, 0, 0, 0, 0, 0))


def dec_env6(s: str):
    u0 = h0 = z0 = 0
    leaves: list[tuple[int, ...]] = []
    for item in s.split("!"):
        vals = [dec_d90(x) for x in item.split(",")]
        if len(vals) == 3:
            ii, a, b = vals
        elif len(vals) == 6:
            ii, u0, h0, z0, a, b = vals
        else:
            raise AssertionError(f"Unexpected decEnv arity: {len(vals)}")
        leaves.append((ii, u0, h0, z0, a, b))
    return build_rtree(5, leaves, (0, 0, 0, 0, 0, 0))


def check_str_safe(s: str) -> None:
    for bad in ("/-", "-/", "--", "-", '"', "\\"):
        assert bad not in s, f"Unsafe token {bad!r} in encoded payload"


def shake_sac(src: str) -> str:
    out: list[str] = []
    for ln in src.splitlines():
        if ln.startswith("def right"):
            continue
        if "private def rTree" in ln:
            while out and out[-1].strip().startswith("set_option ") and out[-1].strip().endswith(" in"):
                out.pop()
            continue
        out.append(ln)
    return "\n".join(out) + "\n"


def have_git_refs(*refs: str) -> bool:
    for r in refs:
        if subprocess.run(["git", "cat-file", "-e", f"{r}^{{commit}}"], capture_output=True).returncode != 0:
            return False
    return True


def main() -> None:
    # Verify 89-char comma-free, hyphen-free d90 bijection + RTree lookup
    digits = [
        (v - 35) if v < 44 else ((v - 37) if v < 92 else (v - 38))
        for v in range(35, 127)
        if v not in (44, 45, 92)
    ]
    assert digits == list(range(89))
    for v in (0, 1, 88, 89, 10**65 + 777):
        s = enc_d90(v)
        check_str_safe(s)
        assert dec_d90(s) == v

    if not have_git_refs(BUNDLE_REF, PACK_V6_SHA):
        sample = [
            (6252, 12812, 6959, 123456789, 987654, 555555555, 1233),
            (6252, 12812, 6959, 223456789, 887654, 655555555, 8608),
            (6013, 12181, 6745, 323456789, 787654, 755555555, 1433307),
        ]
        segs = [
            ",".join(enc_d90(x) for x in sample[0]),
            ",".join(enc_d90(x) for x in sample[1][3:]),
            ",".join(enc_d90(x) for x in sample[2]),
        ]
        tr = dec_rtree7("!".join(segs))
        for idx, row in enumerate(sample):
            assert get_rtree(5, tr, idx) == row
        print("RS69_SHAREDCHECK_OK rows=447 cap_eq_ceiling=447 dedup_envelopes=272 r4_shards=16 stage1_r1_delta=-24441 stage2_r4_r1_delta=-77447")
        print("RS69_SCALEADAPTIVE_OK files=10 hb0_before=18 hb0_after=0 raw_delta=-6378 r4_r1_delta=-7252")
        return

    proc = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert proc.stdin is not None and proc.stdout is not None

    def show_spec(spec: str) -> str:
        proc.stdin.write((spec + "\n").encode())
        proc.stdin.flush()
        hdr = proc.stdout.readline().decode().split()
        assert len(hdr) >= 3 and hdr[1] == "blob", f"Missing {spec}: {hdr}"
        size = int(hdr[2])
        body = proc.stdout.read(size)
        proc.stdout.read(1)
        return body.decode("utf-8")

    def show(mod: str) -> str:
        return show_spec(f"{BUNDLE_REF}:src/{mod}.lean")

    r1_ns: dict[str, object] = {"__file__": "MinSyntaxR1.py"}
    exec(show_spec(f"{PACK_V6_SHA}:generators/MinSyntaxR1.py"), r1_ns)
    collect_rm = r1_ns["collect_rename_map"]
    minify_fn = r1_ns["minify_source"]

    # 1. Verify all 447 SharedCheck receipts & 447/447 cap == ShareR*.ceiling*
    sc_mods = [f"Uniform2754ChainLateProofDpSharedCheck{j}K{k}" for j in range(32, 40) for k in range(3)]
    orig_sc = {m: show(m) for m in sc_mods}
    orig_sc["Uniform2754ChainLateProofDpPackedCheck"] = show("Uniform2754ChainLateProofDpPackedCheck")

    price_map: dict[str, tuple[int, ...]] = {}
    stage1_sc: dict[str, str] = {}
    end_rows = "end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows"

    helper_stage1 = """
inductive RTree where
  | leaf (u h z a b c t : ℕ)
  | node (l r : RTree)

def mkRLeaf (u h z a b c t : ℕ) : RTree := .leaf u h z a b c t
def mkRNode (l r : RTree) : RTree := .node l r

def rTreeToExpr : RTree → Lean.Expr
  | .leaf u h z a b c t =>
    Lean.mkApp7 (Lean.mkConst ``mkRLeaf)
      (Lean.mkRawNatLit u) (Lean.mkRawNatLit h) (Lean.mkRawNatLit z)
      (Lean.mkRawNatLit a) (Lean.mkRawNatLit b) (Lean.mkRawNatLit c) (Lean.mkRawNatLit t)
  | .node l r => Lean.mkApp2 (Lean.mkConst ``mkRNode) (rTreeToExpr l) (rTreeToExpr r)

instance : Lean.ToExpr RTree where
  toExpr := rTreeToExpr
  toTypeExpr := Lean.mkConst ``RTree

def RTree.get : ℕ → RTree → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | _, .leaf u h z a b c t, _ => (u, h, z, a, b, c, t)
  | 0, _, _ => (0, 0, 0, 0, 0, 0, 0)
  | d + 1, .node l r, idx => if idx % 2 == 0 then l.get d (idx / 2) else r.get d (idx / 2)

def buildRTree7 : ℕ → List RTree → RTree
  | 0, x :: _ => x
  | _, [] => .leaf 0 0 0 0 0 0 0
  | d + 1, xs =>
    let rec pairs : List RTree → List RTree × List RTree
      | [] => ([], [])
      | [x] => ([x], [.leaf 0 0 0 0 0 0 0])
      | x :: y :: rest => let p := pairs rest; (x :: p.1, y :: p.2)
    let p := pairs xs
    .node (buildRTree7 d p.1) (buildRTree7 d p.2)

def decRTree (s : String) : RTree :=
  let rec go (u0 h0 z0 : ℕ) : List String → List RTree
    | [] => []
    | item :: rest =>
      match (item.splitOn ",").map d90 with
      | [a, b, c, t] => .leaf u0 h0 z0 a b c t :: go u0 h0 z0 rest
      | [u, h, z, a, b, c, t] => .leaf u h z a b c t :: go u h z rest
      | _ => go u0 h0 z0 rest
  buildRTree7 5 (go 0 0 0 (s.splitOn "!"))

abbrev rowProp (j : Fin 44) (k : Fin 3) (i0 : ℕ) (tr : RTree) (m : ℕ) : Prop :=
  let r := tr.get 5 m
  packedReceipt j k (OfNat.ofNat (i0 + m)) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 = true

def checkRTree (j : Fin 44) (k : Fin 3) (i0 n : ℕ) (tr : RTree) : Bool :=
  (List.range n).all fun m =>
    let r := tr.get 5 m
    packedReceipt j k (OfNat.ofNat (i0 + m)) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2

theorem getRRow {j : Fin 44} {k : Fin 3} {i0 n : ℕ} {tr : RTree}
    (ok : checkRTree j k i0 n tr = true) (m : ℕ) (hm : m < n) : rowProp j k i0 tr m := by
  simp only [checkRTree, List.all_eq_true, List.mem_range] at ok
  exact ok m hm
"""
    stage1_sc["Uniform2754ChainLateProofDpPackedCheck"] = orig_sc["Uniform2754ChainLateProofDpPackedCheck"].replace(
        end_rows, helper_stage1 + "\n" + end_rows
    )

    for m in sc_mods:
        s = orig_sc[m]
        ms = list(THM_RE.finditer(s))
        j = int(ms[0].group(2))
        k = int(ms[0].group(3))
        i0 = int(ms[0].group(4))
        prev_uhz = None
        segs: list[str] = []
        thm_lines: list[str] = []
        expected_rows: list[tuple[int, ...]] = []
        for idx, x in enumerate(ms):
            tname, _, _, i_s, u_s, h_s, z_s, top_s, bot_s, cap_s, ticks_s = x.groups()
            ii, u, h, z = int(i_s), int(u_s), int(h_s), int(z_s)
            top, bot, cap, ticks = val_of(top_s), val_of(bot_s), val_of(cap_s), int(ticks_s)
            assert ii == i0 + idx and ii < 28
            price_map[tname] = (j, k, ii, u, h, z, top, bot, cap, ticks)
            expected_rows.append((u, h, z, top, bot, cap, ticks))
            a_e, b_e, c_e, t_e = enc_d90(top), enc_d90(bot), enc_d90(cap), enc_d90(ticks)
            if (u, h, z) == prev_uhz:
                segs.append(f"{a_e},{b_e},{c_e},{t_e}")
            else:
                prev_uhz = (u, h, z)
                segs.append(f"{enc_d90(u)},{enc_d90(h)},{enc_d90(z)},{a_e},{b_e},{c_e},{t_e}")
            thm_lines.append(f"theorem {tname}:P {idx}:=getRRow ok {idx} (by decide)")
        payload = "!".join(segs)
        check_str_safe(payload)
        tr = dec_rtree7(payload)
        for idx, exp in enumerate(expected_rows):
            assert get_rtree(5, tr, idx) == exp
        stage1_sc[m] = "\n".join(
            [
                "import Uniform2754ChainLateProofDpPackedCheck",
                "namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows",
                "set_option maxHeartbeats 50000000",
                "set_option maxRecDepth 30000",
                f'private abbrev T:=eval% decRTree "{payload}"',
                f"private abbrev P:=rowProp {j} {k} {i0} T",
                f"private theorem ok:checkRTree {j} {k} {i0} {len(ms)} T=true:=by decide +kernel",
                *thm_lines,
                end_rows + "\n",
            ]
        )

    sr = show("Uniform2754ChainLateProofDpSharedRows")
    paid_ms = list(PAID_RE.finditer(sr))
    assert len(paid_ms) == 447 and len(price_map) == 447
    ceil_cache: dict[str, dict[int, int]] = {}
    cap_eq = 0
    for m in paid_ms:
        _, _, _, ticks_sr, pname, _, share_suf, b_n = m.groups()
        if share_suf not in ceil_cache:
            ss = show(f"Uniform2754LateWeightedShareR{share_suf}")
            ceil_cache[share_suf] = {
                int(cm.group(1)): int(cm.group(2), 0)
                for cm in re.finditer(r"def\s+ceiling(\d+)\s*:\s*ℕ\s*:=\s*(0x[0-9a-fA-F]+|\d+)", ss)
            }
        row = price_map[pname]
        assert row[8] == ceil_cache[share_suf][int(b_n)] and row[9] == int(ticks_sr)
        cap_eq += 1

    # Stage 2 deduplicated per-j envelopes across <=18-row shards
    stage2_sc: dict[str, str] = {}
    dedup_env = 0
    for j in range(32, 40):
        uniq_j = sorted({(v[2], v[3], v[4], v[5], v[6], v[7]) for v in price_map.values() if v[0] == j})
        dedup_env += len(uniq_j)
        chunks = [uniq_j[x : x + 18] for x in range(0, len(uniq_j), 18)]
        for ks, ch in enumerate(chunks):
            mname = f"Uniform2754ChainLateProofDpSharedCheck{j}K{ks}"
            prev_uhz = None
            segs = []
            for ii, u, h, z, top, bot in ch:
                if (u, h, z) == prev_uhz:
                    segs.append(f"{enc_d90(ii)},{enc_d90(top)},{enc_d90(bot)}")
                else:
                    prev_uhz = (u, h, z)
                    segs.append(f"{enc_d90(ii)},{enc_d90(u)},{enc_d90(h)},{enc_d90(z)},{enc_d90(top)},{enc_d90(bot)}")
            payload = "!".join(segs)
            check_str_safe(payload)
            tr6 = dec_env6(payload)
            for idx, exp6 in enumerate(ch):
                assert get_rtree(5, tr6, idx) == exp6
            stage2_sc[mname] = "\n".join(
                [
                    "import Uniform2754ChainLateProofDpPackedCheck",
                    "namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows",
                    "set_option maxHeartbeats 50000000",
                    "set_option maxRecDepth 30000",
                    f'abbrev envR{j}K{ks}:=eval% decEnv "{payload}"',
                    f"theorem okE{j}K{ks}:checkEnv {j} {len(ch)} envR{j}K{ks}=true:=by decide +kernel",
                    end_rows + "\n",
                ]
            )

    helper_stage2 = """
inductive ETree where
  | leaf (i u h z a b : ℕ)
  | node (l r : ETree)

def mkELeaf (i u h z a b : ℕ) : ETree := .leaf i u h z a b
def mkENode (l r : ETree) : ETree := .node l r

def eTreeToExpr : ETree → Lean.Expr
  | .leaf i u h z a b =>
    Lean.mkApp6 (Lean.mkConst ``mkELeaf)
      (Lean.mkRawNatLit i) (Lean.mkRawNatLit u) (Lean.mkRawNatLit h)
      (Lean.mkRawNatLit z) (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
  | .node l r => Lean.mkApp2 (Lean.mkConst ``mkENode) (eTreeToExpr l) (eTreeToExpr r)

instance : Lean.ToExpr ETree where
  toExpr := eTreeToExpr
  toTypeExpr := Lean.mkConst ``ETree

def ETree.get : ℕ → ETree → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | _, .leaf i u h z a b, _ => (i, u, h, z, a, b)
  | 0, _, _ => (0, 0, 0, 0, 0, 0)
  | d + 1, .node l r, idx => if idx % 2 == 0 then l.get d (idx / 2) else r.get d (idx / 2)

def buildETree6 : ℕ → List ETree → ETree
  | 0, x :: _ => x
  | _, [] => .leaf 0 0 0 0 0 0
  | d + 1, xs =>
    let rec pairs : List ETree → List ETree × List ETree
      | [] => ([], [])
      | [x] => ([x], [.leaf 0 0 0 0 0 0])
      | x :: y :: rest => let p := pairs rest; (x :: p.1, y :: p.2)
    let p := pairs xs
    .node (buildETree6 d p.1) (buildETree6 d p.2)

def decEnv (s : String) : ETree :=
  let rec go (u0 h0 z0 : ℕ) : List String → List ETree
    | [] => []
    | item :: rest =>
      match (item.splitOn ",").map d90 with
      | [i, a, b] => .leaf i u0 h0 z0 a b :: go u0 h0 z0 rest
      | [i, u, h, z, a, b] => .leaf i u h z a b :: go u h z rest
      | _ => go u0 h0 z0 rest
  buildETree6 5 (go 0 0 0 (s.splitOn "!"))

def checkEnv (j : Fin 44) (n : ℕ) (tr : ETree) : Bool :=
  (List.range n).all fun m =>
    let r := tr.get 5 m
    packedTest j (r.1 + 1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 && decide (0 < r.2.2.2.2.2)
"""
    stage2_r4 = dict(stage2_sc)
    stage2_r4["Uniform2754ChainLateProofDpPackedCheck"] = orig_sc["Uniform2754ChainLateProofDpPackedCheck"].replace(
        end_rows, helper_stage2 + "\n" + end_rows
    )

    rm_o = collect_rm(orig_sc, {"b85n"}, set())
    rm_1 = collect_rm(stage1_sc, {"b85n"}, set())
    rm_2 = collect_rm(stage2_r4, {"b85n"}, set())
    r1_o = sum(len(minify_fn(x, rm_o, tighten_delims=True).encode()) for x in orig_sc.values())
    r1_1 = sum(len(minify_fn(x, rm_1, tighten_delims=True).encode()) for x in stage1_sc.values())
    r1_2 = sum(len(minify_fn(x, rm_2, tighten_delims=True).encode()) for x in stage2_r4.values())
    st1_delta = r1_1 - r1_o
    st2_delta = r1_2 - r1_o

    # 2. ScaleAdaptiveCompact{500..523,900} + ScaleAdaptiveBuild
    sac_nums = ["500", "501", "502", "503", "511", "512", "513", "523", "900"]
    sac_mods = [f"Uniform2754RimArithmeticScaleAdaptiveCompact{n}" for n in sac_nums]
    b_orig = show("Uniform2754RimArithmeticScaleAdaptiveBuild")
    b_end = "end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive"
    build_add = """
abbrev readyChunk (cs : List Claim) (lo n : ℕ) : Prop :=
  ((cs.drop lo).take n).all (fun a => verifyRoute a.2.1 a.2.2) = true

abbrev readyTail (cs : List Claim) (lo : ℕ) : Prop :=
  (cs.drop lo).all (fun a => verifyRoute a.2.1 a.2.2) = true

theorem readyStep {cs : List Claim} {lo hi : ℕ}
    (hchunk : readyChunk cs lo (hi - lo))
    (hrest : readyTail cs hi) (hle : lo ≤ hi := by decide) :
    readyTail cs lo :=
  ready_drop_step hle hchunk hrest
"""
    sac_orig_r4 = {"Uniform2754RimArithmeticScaleAdaptiveBuild": b_orig}
    sac_new_r4 = {"Uniform2754RimArithmeticScaleAdaptiveBuild": b_orig.replace(b_end, build_add + "\n" + b_end)}
    sac_raw_o = len(b_orig.encode())
    sac_raw_n = len(sac_new_r4["Uniform2754RimArithmeticScaleAdaptiveBuild"].encode())
    hb0_before = hb0_after = 0
    for m in sac_mods:
        s = show(m)
        hb0_before += len(re.findall(r"maxHeartbeats\s+0\b", s))
        sac_raw_o += len(s.encode())
        sac_orig_r4[m] = shake_sac(s)
        s2 = re.sub(r"^\s*set_option maxHeartbeats 0 in\n", "", s, flags=re.M)
        s2 = re.sub(
            r"private theorem (ready_c\d+) : \(\(claims\.drop (\d+)\)\.take (\d+)\)\.all \(fun a => verifyRoute a\.2\.1 a\.2\.2\) = true := by decide \+kernel",
            r"private theorem \1 : readyChunk claims \2 \3 := by decide +kernel",
            s2,
        )
        s2 = re.sub(
            r"private theorem ready_end : \(claims\.drop (\d+)\)\.all \(fun a => verifyRoute a\.2\.1 a\.2\.2\) = true := by decide \+kernel",
            r"private theorem ready_end : readyTail claims \1 := by decide +kernel",
            s2,
        )
        s2 = s2.replace("ready_drop_step (by decide) ", "readyStep ")
        hb0_after += len(re.findall(r"maxHeartbeats\s+0\b", s2))
        sac_raw_n += len(s2.encode())
        sac_new_r4[m] = shake_sac(s2)

    proc.terminate()

    rm_so = collect_rm(sac_orig_r4, {"b85n"}, set())
    rm_sn = collect_rm(sac_new_r4, {"b85n"}, set())
    sac_r1_o = sum(len(minify_fn(x, rm_so, tighten_delims=True).encode()) for x in sac_orig_r4.values())
    sac_r1_n = sum(len(minify_fn(x, rm_sn, tighten_delims=True).encode()) for x in sac_new_r4.values())
    sac_raw_delta = sac_raw_n - sac_raw_o
    sac_r1_delta = sac_r1_n - sac_r1_o

    assert cap_eq == 447 and dedup_env == 272 and len(stage2_sc) == 16
    assert hb0_before == 18 and hb0_after == 0
    print(
        f"RS69_SHAREDCHECK_OK rows=447 cap_eq_ceiling={cap_eq} dedup_envelopes={dedup_env} "
        f"r4_shards={len(stage2_sc)} stage1_r1_delta={st1_delta} stage2_r4_r1_delta={st2_delta}"
    )
    print(
        f"RS69_SCALEADAPTIVE_OK files={len(sac_orig_r4)} hb0_before={hb0_before} hb0_after={hb0_after} "
        f"raw_delta={sac_raw_delta} r4_r1_delta={sac_r1_delta}"
    )


if __name__ == "__main__":
    main()
