"""Pack the rounded levels and emit the per-date tests for the direct evaluator."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_blocks import blocks, stream
from late_direct_level_scale import T, quantized

INVOICE = ("Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single."
           "Prefix.Mixed.Ending.Invoice")
MOMENTS = ("Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered."
           "Census.Moments")


def code(v):
    if not v:
        return 0
    shift = max(0, (v-1).bit_length()-16)
    entry = shift*32768 + ((v-1) >> shift) + 1
    q, r = divmod(entry, 32768)
    assert 0 < entry < 2**23
    assert (entry if q < 2 else (32768+r) << (q-1)) == quantized(v, 16) < 2**224
    return entry


def values(level):
    offsets = [0]*216
    codes = []
    for p in range(32, 44):
        for d in sorted(T.degrees(p)):
            assert d < 18
            offsets[(p-32)*18+d] = len(codes)
            codes.extend(code(level(p, d, a, j-a)) for j in range(29-d) for a in range(j+1))
    assert len(codes) == 22761
    return blocks(offsets, 15), blocks(codes, 23)


def data(level):
    result = ["import LateDirectLevelRun", "",
              "namespace Uniform2754.LateProduct.Fast.Bank.Run.Span", "",
              "def terminalLevels : Levels where"]
    for name, words in zip(("offsets", "values"), values(level)):
        result.append(f"  {name} j :=\n    " + stream(words).replace("\n", "\n    "))
    result += ["", "end Uniform2754.LateProduct.Fast.Bank.Run.Span", ""]
    return "\n".join(result)


def proofs():
    lines = ["import LateDirectLevelTests", "import LateDirectLevelData", "",
             f"namespace {INVOICE}.Scale", f"open {MOMENTS}",
             "open _root_.Uniform2754.LateProduct.Fast.Bank.Run.Span",
             "set_option maxRecDepth 65000", "set_option maxHeartbeats 350000000",
             "set_option Elab.async false", ""]
    for p in range(32, 44):
        case = "early" if p < 36 else "middle" if p < 40 else "final"
        name = ("pair" if p < 40 else "chart") + str(p+1)
        lines += [f"theorem check{p} : Rows.Bound {p} (terminalLevels.read {p}) := by",
                  f"  apply {case}_audit (p:={p}) (U:=terminalLevels) {name} rfl",
                  "  decide +kernel", ""]
    lines += ["theorem checked (p : Fin 44) (lo : 32 ≤ p.val) :",
              "    Rows.Bound p (terminalLevels.read p.val) := by",
              "  have top := p.isLt",
              "  have cases : " + " ∨ ".join(f"p = {p}" for p in range(32, 44)) + " := by",
              "    simp only [Fin.ext_iff]", "    norm_num", "    omega",
              "  rcases cases with " + "|".join(["rfl"]*12)]
    lines += [f"  · exact check{p}" for p in range(32, 44)]
    return "\n".join(lines + ["", f"end {INVOICE}.Scale", ""])


def write(path, level):
    (path/"LateDirectLevelData.lean").write_text(data(level))
    (path/"LateDirectLevelProof.lean").write_text(proofs())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    write(Path(__file__).resolve().parents[3]/"src", T.level)
