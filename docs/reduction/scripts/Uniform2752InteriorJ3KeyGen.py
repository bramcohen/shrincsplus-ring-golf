"""Per-key digit tables for the J3 long side (InteriorGroupCeil2752 option (b),
InteriorLongSum2752).

For load q, key (M, eta) and i <= q, the Lean run of the key alone
(Uniform2752InteriorJ3KeyOut.runL) has, at column col, row jj and sampled rate
r, the lane value

    sum over rows (low, ser) of keyRows (binsD i) M eta:  best(low)[jj] * cntSum col ser

with best = bestZero (i = 0) or bestAt (i > 0) of the reference levels of
SieveUpperRef (the packed lanes equal them exactly: pterm_eq, entriesP_spec).
This file computes those values from the reference definitions, ports of the
Lean ones, and the bins rows parsed from the BinsData modules. The digit is
t = ceil(lane / (91 * 26^i * 2^150)); digits of the sampled rates are packed in
64-bit lanes of one word per (i, col, jj). Lean checks lane <= 91*26^i*2^150*t.

Run: python3 -I -B Uniform2752InteriorJ3KeyGen.py REPO --stats
"""
import ast
import re
import sys
from pathlib import Path

B, T, CUT, SCALE = 2048, 26, 7, 2 ** 224
MAXM, MAXG = 5, 36
UC = 2 ** 150


def ceildiv(x, d):
    return (x + d - 1) // d


def sub(a, b):
    return a - b if a >= b else 0


def falling(r, j):
    v = 1
    for t in range(j):
        v *= sub(r, t)
    return v


def small(q, r, m, c, g):
    if q < m or 8 * sub(q, m) < c:
        return None
    d = max(1, 4 * g * T)
    k, num, den = 0, falling(r, m), B ** m
    for _ in range(q):
        if 8 * k < c and m + k < q:
            x = sub(sub(r, m), k) * 3 * (4 * g)
            y = B * max(0, c - 8 * k)
            if y * d <= x * max(d, (k + 1) * 1024):
                break
            k, num, den = k + 1, num * x, den * y
        else:
            break
    return (k, d, num, den)


def levels_top(i, k, d, f, l, a, b):
    while f > 0:
        if l < k:
            p = (i + l + 1) * (k - l) * 1024
            t = (l + 1) * d
            if p <= t:
                return ceildiv(a * SCALE, b)
            f, l, a, b = f - 1, l + 1, a * p, b * t
        else:
            return ceildiv(a * SCALE, b)
    return ceildiv(a * SCALE, b)


def levels(i, tail):
    k, d, a, b = tail
    out, l, f = [], 0, CUT
    while True:
        if f == 0:
            return out + [levels_top(i, k, d, k, l, a, b)]
        if i + l < CUT:
            v = ceildiv(a * SCALE, b)
            if k < l + 1:
                return out + [v] + [0] * sub(sub(CUT, i), l)
            out.append(v)
            a, b = a * ((i + l + 1) * sub(k + 1, l + 1) * 1024), b * ((l + 1) * d)
            l, f = l + 1, f - 1
        else:
            return out + [levels_top(i, k, d, k, l, a, b)]


def profiles(q, r, caps0, m, eta, gl):
    if q < m:
        return []
    out = []
    for g in reversed(gl):
        if m <= MAXM and g <= MAXG:
            continue
        c = 4 * g - caps0 // 4 - 4 * eta
        t = small(q, r, m, c, g)
        if t is not None:
            out.append((g, t))
    return out


def best_at(i, P, low, n):
    acc = [0] * n
    for g, t in P:
        if low <= g:
            acc = [max(x, y) for x, y in zip(acc, levels(i, t))]
    return acc


def best_zero(P, low, n):
    for g, t in P:
        if g == low:
            return levels(0, t)
    return [0] * n


def parse_rows(path):
    """The Rows literal of a BinsData module: [(M, eta, [(low, [(col, cnt)])])]."""
    text = Path(path).read_text()
    body = text[text.index(":= [", text.index("def rows")) + 3:]
    body = body[:body.rindex("]") + 1]
    return ast.literal_eval(body)


def key_rows(rows, M, eta):
    for m, e, r in rows:
        if m == M and e == eta:
            return r
    return []


def cnt_sum(col, ser):
    return sum(n for c, n in ser if c == col)


def lanes(q, caps0, i, M, eta, gl, rows, R):
    """lane[col][jj][idx] of the key run at i."""
    n = CUT + 1 - min(i, CUT)
    out = [[[0] * len(R) for _ in range(n)] for _ in range(21)]
    kr = key_rows(rows, M, eta)
    for idx, r in enumerate(R):
        P = profiles(q, r, caps0, M, eta, gl)
        for low, ser in kr:
            best = best_zero(P, low, n) if i == 0 else best_at(i, P, low, n)
            for col, cn in ser:
                if col < 21:
                    for jj in range(n):
                        out[col][jj][idx] += best[jj] * cn
    return out


def DI(i):
    return 91 * 26 ** i


def words(q, caps0, i, M, eta, gl, rows, R):
    L = lanes(q, caps0, i, M, eta, gl, rows, R)
    W = []
    for col in range(21):
        row = []
        for jj in range(len(L[col])):
            w = 0
            for idx in range(len(R)):
                t = ceildiv(L[col][jj][idx], DI(i) * UC)
                assert t < 2 ** 64
                w |= t << (64 * idx)
            row.append(w)
        W.append(row)
    return W


W_LANE, V_LEVEL = 2000, 232
MENU = list(range(64, 1601, 64))


def grid_rates(repo):
    """Sampled rates per load: tuned endpoints and EXTRA of Uniform2752InteriorGrid.py."""
    import ast as _ast
    src = (repo / "docs/reduction/scripts/Uniform2752InteriorGrid.py").read_text()
    ns = {}
    for node in _ast.parse(src).body:
        if (isinstance(node, _ast.FunctionDef) and node.name == "endpoints") or (
                isinstance(node, _ast.Assign) and getattr(node.targets[0], "id", "") == "EXTRA"):
            exec(compile(_ast.Module([node], []), "grid", "exec"), ns)
    return {q: sorted(set(ns["endpoints"](q, False)) | set(ns["EXTRA"][False].get(q, ()))) for q in range(4, 29)}


def nats(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def gaptab(G):
    tab = [[sorted(g for g in G.get((m, e), []) if g < 129) for m in range(34)] for e in range(3)]
    L = ["import Uniform2752InteriorBandSieveBinsPack", "",
         "/-! Literal gap lists `gapList m eta` for m < 34, eta < 3, generated by",
         "docs/reduction/scripts/Uniform2752InteriorJ3KeyGen.py and checked with `gapListN`. -/", "",
         "namespace Uniform2752InteriorJ3GapTab",
         "open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveBinsPack", ""]
    for e in range(3):
        L.append("def tab%d : List (List Nat) := %s" % (e, "[" + ", ".join(nats(x) for x in tab[e]) + "]"))
        L.append("")
        L.append("theorem tab%d_eq : ((List.range 34).map fun m => gapListN m %d) = tab%d := by decide +kernel" % (e, e, e))
        L.append("")
    L += ["def glOf (m eta' : Nat) : List Nat := (if eta' = 0 then tab0 else if eta' = 1 then tab1 else tab2).getD m []", "",
          "theorem map_getD {f : Nat → List Nat} {n m : Nat} (h : m < n) : ((List.range n).map f).getD m [] = f m := by",
          "  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]", "",
          "theorem glOf_eq (m eta' : Nat) (hm : m < 34) (he : eta' < 3) : glOf m eta' = gapList m eta' := by",
          "  rw [gapList_N m eta' hm he]",
          "  have h3 : eta' = 0 ∨ eta' = 1 ∨ eta' = 2 := by omega",
          "  rcases h3 with rfl | rfl | rfl",
          "  · show tab0.getD m [] = _",
          "    rw [← tab0_eq, map_getD hm]",
          "  · show tab1.getD m [] = _",
          "    rw [← tab1_eq, map_getD hm]",
          "  · show tab2.getD m [] = _",
          "    rw [← tab2_eq, map_getD hm]", "",
          "end Uniform2752InteriorJ3GapTab", ""]
    return "\n".join(L)


def keymod(q, keys, R, caps0, G, rows, name=None):
    name = name or "Uniform2752InteriorJ3Key%d" % q
    L = ["import Uniform2752InteriorJ3KeyOut", "import Uniform2752InteriorJ3GapTab", "",
         "/-! The keys of load %d (sampled rates %s), each checked over all i against its" % (q, ", ".join(map(str, R))),
         "literal digits (`keyFast`, which implies `keyAll`). Generated by docs/reduction/scripts/Uniform2752InteriorJ3KeyGen.py. -/", "",
         "namespace " + name,
         "open Uniform2752InteriorJ3 Uniform2752InteriorJ3GapTab Uniform2752InteriorBandSieveBinsTab",
         "open Uniform2752InteriorBandSieveBinsLookup", "",
         "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
         "def menu : List Nat := " + nats(MENU), "",
         "def R : List Nat := " + nats(R), ""]
    for (m, e) in keys:
        gl = sorted(g for g in G[m, e] if g < 129)
        S = [[[0] * len(R) for h in range(8)] for col in range(21)]
        for i in range(q + 1):
            Lk = lanes(q, caps0, i, m, e, gl, rows[i], R)
            mi = min(i, CUT)
            for col in range(21):
                for jj in range(len(Lk[col])):
                    for idx in range(len(R)):
                        S[col][mi + jj][idx] += ceildiv(Lk[col][jj][idx], DI(i) * UC)
        words = []
        for col in range(21):
            ws = []
            for h in range(8):
                w = 0
                for idx in range(len(R)):
                    assert S[col][h][idx] < 2 ** 64
                    w |= S[col][h][idx] << (64 * idx)
                ws.append(hex(w) if w else "0")
            words.append("[" + ", ".join(ws) + "]")
        L.append("def Wd_%d_%d : List (List Nat) := [%s]" % (m, e, ", ".join(words)))
        L.append("")
        L.append("theorem ok_%d_%d : keyFast %d %d menu R %d %d %d %d (glOf %d %d) (fun i => keyRows (binsD i) %d %d) Wd_%d_%d = true := by"
                 % (m, e, W_LANE, V_LEVEL, q, caps0, m, e, m, e, m, e, m, e))
        L.append("  decide +kernel")
        L.append("")
    L.append("end " + name)
    L.append("")
    return "\n".join(L)


if __name__ == "__main__":
    repo = Path(sys.argv[1])
    HERE = repo / "docs/reduction/scripts"
    sys.path.insert(0, str(HERE))
    import Uniform2754WorkerThreeEarlySieve as S
    G = S.gaps()
    if sys.argv[2] == "--gaptab":
        Path(sys.argv[3]).write_text(gaptab(G))
        sys.exit(0)
    rows = [parse_rows(repo / ("src/Uniform2752InteriorBandSieveBinsData%d.lean" % i)) for i in range(29)]
    rates = grid_rates(repo)
    q = int(sys.argv[3])
    keys = [(m, e) for (m, e) in sorted(G) if m < 34 and m <= q]
    if sys.argv[2] == "--assemble":
        # python3 -I -B ...KeyGen.py REPO --assemble Q SIZE: module Uniform2752InteriorJ3Load{Q}
        size = int(sys.argv[4])
        caps0 = list(S.caps(q))[0]
        parts = ["Uniform2752InteriorJ3Key%dp%d" % (q, n) for n in range((len(keys) + size - 1) // size)]
        part = {k: parts[n // size] for n, k in enumerate(keys)}
        name = "Uniform2752InteriorJ3Load%d" % q
        L = ["import Uniform2752InteriorJ3LongSum"] + ["import " + p for p in parts] + ["",
             "/-! The keys of load %d together (`hok`), and the long sum of each of its" % q,
             "sampled rates (`long`). Generated by docs/reduction/scripts/Uniform2752InteriorJ3KeyGen.py. -/", "",
             "namespace " + name,
             "open Uniform2752InteriorJ3 Uniform2752InteriorJ3GapTab Uniform2752InteriorBandSieveBinsTab",
             "open Uniform2752InteriorBandSieveBinsLookup Uniform2752InteriorBandSieveUpperRef", "",
             "set_option maxRecDepth 100000", "",
             "def menu : List Nat := %s.menu" % parts[0], "",
             "def R : List Nat := %s.R" % parts[0], "",
             "/-- The literal digits of each key of the load. -/",
             "def Wd : Nat → Nat → List (List Nat)"]
        L += ["  | %d, %d => %s.Wd_%d_%d" % (m, e, part[m, e], m, e) for (m, e) in keys]
        L += ["  | _, _ => []", "",
              "theorem keys_eq : keysQ %d = %s := by decide" % (q, "[" + ", ".join("(%d, %d)" % k for k in keys) + "]"), "",
              "theorem hok (caps : List Nat) (hcaps : caps.getD 0 0 = %d) : ∀ k ∈ keysQ %d," % (caps0, q),
              "    keyAll 2000 232 menu R %d (caps.getD 0 0) k.1 k.2 (glOf k.1 k.2) (fun i => keyRows (binsD i) k.1 k.2)" % q,
              "      (Wd k.1 k.2) = true := by",
              "  rw [keys_eq, hcaps]",
              "  intro k hk",
              "  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk",
              "  rcases hk with " + " | ".join(["rfl"] * len(keys))]
        for (m, e) in keys:
            L.append("  · exact keyFast_keyAll _ _ _ _ _ _ _ _ _ _ _ %s.ok_%d_%d" % (part[m, e], m, e))
        # decoded long totals from the part literals
        import re as _re
        words = {}
        for p in parts:
            txt = (repo / "src" / (p + ".lean")).read_text()
            for mm, ee, body in _re.findall(r"def Wd_(\d+)_(\d+) : List \(List Nat\) := (\[.*\])", txt):
                words[int(mm), int(ee)] = [[int(w, 16) if w.startswith("0x") else int(w) for w in _re.findall(r"0x[0-9a-f]+|\b0\b", row)]
                                           for row in _re.findall(r"\[([^\[\]]*)\]", body)]
        assert set(words) == set(keys)
        NL = len(rates[q])
        def dig(k, col, h, idx):
            return (words[k][col][h] >> (64 * idx)) % 2 ** 64
        Lt = [[[[sum(sum(dig(k, 7 * a + z, h, idx) for k in keys) for a in range(3) if f <= a) for z in range(7)]
                for f in range(3)] for h in range(8)] for idx in range(NL)]
        L += ["", "/-- `Lsum` of this load at `[idx][h][f][z]`. -/",
              "def Ltab : List (List (List (List Nat))) := " + repr(Lt).replace(" ", ""), "",
              "theorem Ltab_eq : ((List.range R.length).all fun idx => (List.range 8).all fun h => (List.range 3).all fun f =>",
              "    (List.range 7).all fun z => Lsum (keysQ %d) Wd idx h f z == (((Ltab.getD idx []).getD h []).getD f []).getD z 0) = true := by" % q,
              "  decide +kernel"]
        L += ["",
              "/-- The long sum of load %d at a sampled rate `R[idx]`. -/" % q,
              "theorem long (caps : List Nat) (hcaps : caps.getD 0 0 = %d) (col : Nat) (hcol : col < 21) (h : Nat)" % caps0,
              "    (hh : h < CUT + 1) (idx : Nat) (hidx : idx < R.length) :",
              "    mainH %d (R.getD idx 0) caps h col ≤ UC * ((keysQ %d).map fun k => digit (Wd k.1 k.2) col h idx).sum :=" % (q, q),
              "  mainH_le %d menu R (by decide) caps Wd (hok caps hcaps) col hcol h hh idx hidx" % q, "",
              "/-- The first inequality of InteriorLongSum2752 with the literal total. -/",
              "theorem longL (caps : List Nat) (hcaps : caps.getD 0 0 = %d) (h : Nat) (hh : h < CUT + 1) (idx : Nat)" % caps0,
              "    (hidx : idx < R.length) (f : Nat) (hf : f < 3) (z : Nat) (hz : z < 7) :",
              "    ((List.range 3).map fun a => if f ≤ a then mainH %d (R.getD idx 0) caps h (7 * a + z) else 0).sum ≤" % q,
              "      UC * (((Ltab.getD idx []).getD h []).getD f []).getD z 0 := by",
              "  have e := Ltab_eq",
              "  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at e",
              "  rw [← e idx hidx h (by unfold CUT at hh; omega) f hf z hz]",
              "  exact mainH_cols_le %d menu R (by decide) caps Wd (hok caps hcaps) h hh idx hidx f z hz" % q, "",
              "end " + name, ""]
        (repo / "src" / (name + ".lean")).write_text("\n".join(L))
        print(name)
        sys.exit(0)
    if sys.argv[2] == "--keyparts":
        # python3 -I -B ...KeyGen.py REPO --keyparts Q SIZE: modules Uniform2752InteriorJ3Key{Q}p{n}
        size = int(sys.argv[4])
        caps0 = list(S.caps(q))[0]
        for n in range(0, (len(keys) + size - 1) // size):
            name = "Uniform2752InteriorJ3Key%dp%d" % (q, n)
            (repo / "src" / (name + ".lean")).write_text(
                keymod(q, keys[n * size:(n + 1) * size], rates[q], caps0, G, rows, name))
            print(name)
        sys.exit(0)
    if len(sys.argv) > 5:
        want = set(tuple(map(int, k.split("_"))) for k in sys.argv[5].split(","))
        keys = [k for k in keys if k in want]
    caps0 = list(S.caps(q))[0]
    Path(sys.argv[4]).write_text(keymod(q, keys, rates[q], caps0, G, rows))
