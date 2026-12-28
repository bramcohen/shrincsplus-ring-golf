"""Split the load checks into reductions and join their endpoints."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_cells import cell, encode, evaluate, order, pg, replay

SHARED = "Uniform2754.LateProduct.Fast.Bank.Run.Shared"
SIX = ("Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple."
       "Repair.Lag.Physical.Late.Rows.Six")


def section(n, *imports):
    return [*(f"import {i}" for i in imports), "", f"namespace {SHARED}.N{n}",
            "set_option Elab.async false", "set_option maxRecDepth 65000",
            "set_option maxHeartbeats 500000000", "set_option exponentiation.threshold 2000000",
            ""]


def save(path, name, n, lines):
    text = "\n".join(lines + ["", f"end {SHARED}.N{n}", ""])
    (path/f"LateDirect{name}{n}.lean").write_text(text)


def parts(lines, name, expr, bounds):
    last = ".first"
    for i, end in enumerate(bounds):
        cur = name if i+1 == len(bounds) else f"{name}_{i}"
        lines.append(f"theorem {cur} : Pass ({expr}) {end} := .add {last} (by decide +kernel)")
        last = cur
    lines.append("")


def cuts(length, size):
    return [*range(size, length, size), length]


def frame_splits(n, b, length):
    if b in (1, 10):
        return [8192]
    size = 400 if b in (2, 4, 6, 8) else 500
    if n >= 23:
        size = 300
    return cuts(length, size)[:-1] + [8192]


def generate(path, n, content, idx, mapping):
    cells, pages, bills, _ = content
    frames, sizes = cell(n, content, idx, mapping)
    assert (path/f"LateDirectFrames{n}.lean").read_text() == frames
    lines = section(n, f"LateDirectFrames{n}")
    for u, b, kind in sorted(pages[n]):
        if kind or b == 0:
            continue
        name = f"x{u}" if b == 1 else f"b{b}"
        expr = f"(tape {u}) rates {u} {b} {n}"
        parts(lines, name+"range", f"(tape {u}).range rates {u} {b} {n}",
              frame_splits(n, b, sizes[u, b]))
        lines.append(f"theorem {name}ok : PagePass {expr} := ⟨{name}range,by decide +kernel⟩")
    save(path, "State", n, lines)

    lines = section(n, f"LateDirectFrames{n}")
    for p in range(32, 44):
        b, c = divmod(p, 4)
        expr = f"Span.scan Span.terminalLevels {n} {p} (u{b} {c})"
        parts(lines, f"d{p}", expr, cuts(n+1, 8 if n < 26 else 3))
    save(path, "Dates", n, lines)

    lines = section(n, f"LateDirectFrames{n}", "LateDirectReuseBills")
    for b in range(8, 11):
        size = encode(idx, mapping, bills, n, b)[0]
        bounds = [4, n+1] if n <= 22 else [4, 12, n+1]
        parts(lines, f"pool{b}", f"optCoarse q{b} rates a{b} {b} {n}", bounds)
        lines.append(f"def keptRows{b} := optBill (optEnds Span.terminalLevels {n} {b} u{b})"
                     f" rates a{b} key indexMap {b} {n}")
        parts(lines, f"kept{b}", f"keptRows{b}", cuts(size, 16 if n <= 8 else 32))
    save(path, "Charges", n, lines)

    lines = section(n, "LateDirectLoad",
                    *(f"LateDirect{kind}{n}" for kind in ("State", "Dates", "Charges")))
    for b in range(8, 11):
        args = ",".join([*(f"d{4*b+c}" for c in range(4)), f"useOther pool{b}", f"useKept kept{b}"])
        lines.append(f"theorem paid{b} : Paid {n} {b} a{b} u{b} := ⟨{args}⟩")
    for k, u in enumerate((16, 32, 64)):
        # PagePass carries u as an index. The row and pool fields reduce
        # to the shared width on every page after the opening.
        shared = [f"b{b}ok" if u == 16 else f"⟨b{b}ok.rows,b{b}ok.pool⟩" for b in range(2, 11)]
        args = ",".join([f"x{u}ok", *shared])
        lines += ["", f"theorem load{u} : Load {n} {u} {hex(cells[k, n][0])} :=",
                  f"  ⟨row {u},prices,u8,u9,u10,⟨paid8,paid9,paid10⟩,",
                  f"    ⟨by decide +kernel,{args}⟩⟩"]
    save(path, "Ready", n, lines)


def high():
    lines = ["import LateDirectBankVerified", "import LateDirectLoadRead",
             *(f"import LateDirectReady{n}" for n in range(7, 29)), "",
             f"namespace {SIX}", "open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat",
             "open Numeric.Lookup", f"open _root_.{SHARED}",
             "set_option maxRecDepth 16000", "set_option maxHeartbeats 4500000", "",
             "theorem loads (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :",
             "    Load (i.val+1) (Event.width k) (numerator k i) := by",
             "  fin_cases i"]
    lines += ["  · exact absurd hi (by decide)"]*6
    for n in range(7, 29):
        lines.append("  · fin_cases k")
        lines += [f"    · exact N{n}.load{u}" for u in (16, 32, 64)]
    lines += ["", "theorem verified (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :",
              "    acrossDates direct k i ≤ directFee k i (numerator k i) :=",
              "  from_loads tables_ok loads k i hi", "",
              "theorem weighted (lo : ∀ k (i : Fin 28), 3 ≤ i.val+1 → i.val+1 ≤ 6 →",
              "    (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ)) :",
              "    pooled direct ≤ 723609753 := weightedDirect lo verified", "",
              f"end {SIX}", ""]
    return "\n".join(lines)


def write(path, content):
    idx = pg.directory(content[1])
    mapping = order(idx, content[2])
    for n in range(7, 29):
        generate(path, n, content, idx, mapping)
    (path/"LateDirectChecked.lean").write_text(high())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    write(Path(__file__).resolve().parents[3]/"src", evaluate(replay.R.generate(verify=True)))
