"""Generate the direct-kernel L.3.4.1 pair modules from the checked weight source."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
NAMESPACE = "Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History"
BRIDGE = "Uniform2752InteriorPairBridge2752"
ASSEMBLY = "Uniform2752InteriorPairAll75"
PILOT = (2, 4)
WEIGHT = re.compile(
    r"^theorem weight_(\d+)_(\d+) : W (\d+) (\d+)"
    r" = \((0x[\da-f]+) : ℚ\) / (0x[\da-f]+) := by$",
    re.M,
)


@dataclass(frozen=True)
class Pair:
    width: int
    load: int
    numerator: str
    denominator: str

    @property
    def symbol(self):
        return f"pair_{self.width}_{self.load:02d}"

    @property
    def module(self):
        return f"Uniform2752InteriorPair_{self.width}_{self.load:02d}"


def read_weights():
    weights = {}
    for load in range(4, 29):
        path = ROOT / "src" / f"Uniform2752InteriorBandTicks_q{load}.lean"
        for k, q, kk, qq, a, b in WEIGHT.findall(path.read_text()):
            key = int(k), int(q)
            if (k, q) != (kk, qq) or int(q) != load or key in weights or int(b, 16) <= 0:
                raise ValueError(f"invalid weight identity for {key} in {path.name}")
            weights[key] = Pair(*key, a, b)
    expected = {(k, q) for k in range(3) for q in range(4, 29)}
    if weights.keys() != expected:
        raise ValueError(f"missing {sorted(expected - weights.keys())}, extra {sorted(weights.keys() - expected)}")
    return [weights[key] for key in sorted(weights)]


def render_pair(pair):
    k, q = pair.width, pair.load
    a, b, name = pair.numerator, pair.denominator, pair.symbol
    return f"""import {BRIDGE}
import Uniform2752InteriorBandTicks_q{q}

namespace {NAMESPACE}
open Bands

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

theorem {name}_nat :
    {a} * pairY fastJointKernel {k} {q} ≤
      cs75 {k} {q} * ({b} * ((16 * 2 ^ ({k} : Fin 3).val) ^ {q} * 2 ^ 200)) := by
  decide +kernel

theorem {name} :
    W {k} {q} * ((pairY (Dated.kernel (supplyOf jointLedgers)) {k} {q} : ℚ) /
      ((16 * 2 ^ ({k} : Fin 3).val : ℚ) ^ {q} * 2 ^ 200)) ≤ (cs75 {k} {q} : ℚ) :=
  pairBound_of_nat {k} {q} {a} {b}
    (by decide) weight_{k}_{q} {name}_nat

#print axioms {name}_nat
#print axioms {name}
end {NAMESPACE}
"""


def render_assembly(pairs):
    lines = [f"import {pair.module}" for pair in pairs]
    lines.extend([
        "",
        f"namespace {NAMESPACE}",
        "set_option autoImplicit false",
        "",
        "theorem pairBound_all_75 : PairBound fastJointKernel cs75 := by",
        "  rw [fastJointKernel_eq]",
        "  intro k q hlo hhi",
        "  fin_cases k",
    ])
    for width in range(3):
        lines.append("  · interval_cases q")
        lines.extend(f"    · exact {pair.symbol}" for pair in pairs if pair.width == width)
    lines.extend(["", "#print axioms pairBound_all_75", f"end {NAMESPACE}", ""])
    return "\n".join(lines)


def render_modules(pairs, only):
    if only is not None:
        return {pair.module: render_pair(pair) for pair in pairs if (pair.width, pair.load) == only}
    modules = {pair.module: render_pair(pair) for pair in pairs if (pair.width, pair.load) != PILOT}
    modules[ASSEMBLY] = render_assembly(pairs)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pair", nargs=2, type=int, metavar=("K", "Q"))
    parser.add_argument("--out", type=Path, help="directory for the emitted Lean sources")
    args = parser.parse_args()
    pairs = read_weights()
    modules = render_modules(pairs, tuple(args.pair) if args.pair is not None else None)
    if not modules:
        parser.error("--pair must have K in 0..2 and Q in 4..28")
    print(f"{len(pairs)} weight identities checked in source")
    if args.out is not None:
        args.out.mkdir(parents=True, exist_ok=True)
    for module, source in modules.items():
        data = source.encode()
        if args.out is not None:
            path = args.out / (module + ".lean")
            if path.exists() and path.read_bytes() != data:
                raise ValueError(f"will not overwrite differing source {path}")
            path.write_bytes(data)
        print(module, sha256(data).hexdigest())


if __name__ == "__main__":
    main()
