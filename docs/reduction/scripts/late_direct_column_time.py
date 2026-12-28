"""Emit timing-only Lean checks of four degree sums in the last alphabet."""

from math import prod
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_closed import replay

SRC = Path(__file__).resolve().parents[3] / "src"

PREFIX = """namespace DirectSetup
set_option profiler true
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false
"""

BODY = """

open Uniform2754.LateProduct
def rate (e l : Nat) (i o : Bool) (t : Nat) :=
  let m := Fast.Box.eval 16 8 e l i o t
  let f := fun j => Raw.readRate (2^544,m) 7 j
  (List.range (8+e+l)).foldl (fun a j => a + f j) 0
def both (e l : Nat) (i : Bool) :=
  let split := fun o => rate e l i o 0 + rate e l i o 1 + rate e l i o 2
  split false + split true
def splits (d : Nat) :=
  (List.range (d+1)).foldl (fun v e => v + both e (d-e) false) 0
"""


def setup():
    src = (SRC / "Alias29Alphabet.lean").read_text()
    w = int(re.search("def last : Nat := (0x[0-9a-f]+)", src)[1], 16)
    rows = [tuple(w >> (16*j+4*t) & 15 for t in range(4)) for j in range(2025)]
    packed = sum(1 << (24*sum(d*17**i for i, d in enumerate(row))) for row in rows)
    packed *= prod(sum(1 << (24*v*17**i) for v in range(9)) for i in range(4))
    mass = sum(prod((1 << (16*d*10**i)) + (1 << (128*10**i)) for i, d in enumerate(row))
               for row in rows)
    return (f"theorem histogram : Alias29.FastRows.packed 8 % 1000000007 = {packed%1000000007} "
            ":= by decide +kernel\n"
            f"theorem projections : Alias29.FastEnd.projectAll 8 % 1000000007 = {mass%1000000007} "
            ":= by decide +kernel\n")


def ten():
    src = (SRC / "Uniform2754LateProductRateBox.lean").read_text()
    body = src[src.index("def base"):src.index("end Uniform2754.LateProduct.Fast.Box")]
    body = body[:body.index("def side")] + body[body.index("def inner"):]
    return """import Uniform2754LateProductRateBox

namespace Uniform2754.LateProduct.Fast.Ten
open Alias29 PairLite
open Box (side)

def R : Nat := 2^224
def B : Nat := R^11

def geom (p j : Nat) :=
  if p = 0 then 1 else ((p^(j+1) <<< (2464*(j+1))) - 1) / ((p <<< 2464) - 1)

""" + body.replace("28-", "10-") + "end Uniform2754.LateProduct.Fast.Ten\n\n"


def generate(deck, mode):
    if mode == "full":
        src = "import Uniform2754LateProductRateBox\n" + PREFIX + setup() + BODY
    else:
        assert mode in ("raw", "ten")
        prelude = "import Uniform2754LateProductRaw\n" if mode == "raw" else ten()
        matrix = ("Raw.matrix 16 8 e l (2^224) (2^2464) (10-(e+l))"
                  if mode == "raw" else "Fast.Ten.eval 16 8 e l")
        src = prelude + PREFIX + BODY.replace("Fast.Box.eval 16 8 e l", matrix).replace(
            "fun j => Raw.readRate (2^544,m) 7 j",
            "fun j : Nat => ((m >>> (2464*7+224*j)) &&& (2^224-1))")
    for d in range(4):
        v = sum(row[-1] for e in range(d+1) for row in deck[5].fine.get((0, 7, e, d-e), ()))
        src += f"theorem sum{d} : splits {d} = {v} := by decide +kernel\n"
    return src + "end DirectSetup\n"


if __name__ == "__main__":
    print(generate(replay.R.generate(verify=True), sys.argv[1]), end="")
