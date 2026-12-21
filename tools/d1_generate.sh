#!/bin/sh
# Write Lean sources and print one module name per line in dependency order.
set -eu
if [ "$#" -ne 1 ] || [ -z "$1" ]; then
    echo "usage: $0 OUT" >&2
    exit 2
fi
tools=$(CDPATH= cd "$(dirname "$0")" && pwd)
exec python3 -B - "$tools" "$1" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, sys.argv[1])
from incomplete_side_batch import bridge, generate

out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
recipes = """\
Joint1P4B0 1 4 1,2 1,7 1,8 --bits 83 --work 85 --budget 320000000
Joint1P5B0 1 5 1,3 1,6 1,5 --bits 79 --work 81 --budget 320000000
Joint1P5B1 1 5 1,4 1,10 1,28 --bits 77 --work 79 --budget 320000000
Joint1P6B0 1 6 1,12 1,16 --bits 68 --work 70 --budget 320000000
Joint1P7B0 1 7 1,12 2,28 --bits 68 --work 70 --budget 320000000
Joint1P8B0 1 8 1,2 1,7 1,5 --bits 76 --work 78 --budget 320000000
Joint1P8B1 1 8 2,6 1,8 2,10 --bits 79 --work 81 --budget 320000000
Joint1P9B0 1 9 1,3 1,2 2,3 1,6 --bits 81 --work 83 --budget 320000000
Joint1P9B1 1 9 1,4 1,10 3,10 1,22 --bits 92 --work 94 --budget 270000000
Joint2P4B0 2 4 1,2 --bits 79 --work 81 --budget 320000000
Joint2P5B0 2 5 1,3 1,7 1,6 --bits 76 --work 78 --budget 320000000
Joint2P5B1 2 5 1,5 1,4 1,8 --bits 74 --work 76 --budget 320000000
Joint2P6B0 2 6 1,10 --bits 66 --work 68 --budget 320000000
Joint2P7B0 2 7 1,12 1,16 --bits 64 --work 66 --budget 320000000
Joint2P8B0 2 8 1,2 1,6 1,10 1,8 --bits 73 --work 75 --budget 320000000
Joint2P8B1 2 8 2,10 1,22 1,28 2,28 --bits 72 --work 74 --budget 320000000
Joint2P9B0 2 9 1,3 1,2 2,3 1,7 --bits 78 --work 80 --budget 320000000
Joint2P9B1 2 9 1,5 1,4 2,6 3,10 --bits 88 --work 90 --budget 270000000
Joint3P4B0 3 4 1,6 --bits 70 --work 72 --budget 320000000
Joint3P5B0 3 5 1,3 1,2 1,7 1,5 --bits 75 --work 77 --budget 320000000
Joint3P5B1 3 5 1,4 1,10 1,8 1,28 --bits 72 --work 74 --budget 320000000
Joint3P6B0 3 6 1,12 1,22 2,28 --bits 63 --work 65 --budget 320000000
Joint3P7B0 3 7 1,6 1,12 1,16 --bits 68 --work 70 --budget 320000000
Joint3P8B0 3 8 1,2 1,10 1,8 2,10 --bits 71 --work 73 --budget 320000000
Joint3P9B0 3 9 1,3 2,3 1,7 --bits 76 --work 78 --budget 320000000
Joint3P9B1 3 9 1,6 1,5 1,4 2,6 --bits 73 --work 75 --budget 320000000
Joint3P10B0 3 10 1,2 3,10 --bits 85 --work 87 --budget 320000000
Joint4P5B0 4 5 1,3 1,2 1,5 1,4 --bits 72 --work 74 --budget 320000000
Joint4P6B0 4 6 1,6 --bits 64 --work 66 --budget 320000000
Joint4P7B0 4 7 1,7 1,8 --bits 62 --work 64 --budget 320000000
Joint4P8B0 4 8 1,3 1,2 1,12 1,10 3,10 --bits 82 --work 84 --budget 270000000
Joint4P9B0 4 9 2,3 1,7 1,6 1,5 --bits 73 --work 75 --budget 320000000
Joint4P9B1 4 9 1,4 2,6 1,8 2,10 2,28 --bits 69 --work 75 --budget 270000000
Joint4P10B0 4 10 1,3 1,2 1,16 --bits 66 --work 68 --budget 320000000
Joint4P11B0 4 11 1,22 --bits 56 --work 58 --budget 320000000
Joint4P12B0 4 12 1,28 --bits 56 --work 60 --budget 320000000
Joint5P4B0 5 4 1,12 1,10 --bits 64 --work 66 --budget 320000000
Joint5P5B0 5 5 1,7 1,6 1,5 1,4 --bits 69 --work 71 --budget 320000000
Joint5P5B1 5 5 1,10 1,8 1,22 2,28 1,16 --bits 65 --work 67 --budget 270000000
Joint5P6B0 5 6 1,3 1,2 1,12 --bits 71 --work 73 --budget 320000000
Joint5P7B0 5 7 1,7 1,12 1,16 --bits 64 --work 66 --budget 320000000
Joint5P8B0 5 8 1,6 1,5 1,4 --bits 66 --work 68 --budget 320000000
Joint5P8B1 5 8 1,10 1,8 2,10 1,28 --bits 68 --work 70 --budget 320000000
Joint5P9B0 5 9 1,3 1,7 1,6 --bits 66 --work 68 --budget 320000000
Joint5P9B1 5 9 1,5 2,6 3,10 --bits 83 --work 85 --budget 320000000
Joint5P10B0 5 10 1,3 1,2 2,3 1,4 --bits 72 --work 74 --budget 320000000
Joint6P5B0 6 5 1,7 1,6 1,5 --bits 66 --work 68 --budget 320000000
Joint6P5B1 6 5 1,4 1,10 1,8 --bits 68 --work 70 --budget 320000000
Joint6P6B0 6 6 1,3 1,2 1,12 1,22 2,28 --bits 69 --work 71 --budget 270000000
Joint6P7B0 6 7 1,7 1,12 1,28 1,16 --bits 62 --work 64 --budget 320000000
Joint6P8B0 6 8 1,6 1,5 1,4 --bits 65 --work 67 --budget 320000000
Joint6P8B1 6 8 1,10 1,8 3,10 --bits 82 --work 84 --budget 320000000
Joint6P9B0 6 9 1,7 1,6 1,5 2,6 2,10 --bits 68 --work 70 --budget 270000000
Joint6P10B0 6 10 1,3 1,2 2,3 1,4 --bits 71 --work 73 --budget 320000000
Joint7P5B0 7 5 1,2 1,6 1,5 --bits 68 --work 70 --budget 320000000
Joint7P6B0 7 6 1,3 1,7 1,4 1,8 --bits 65 --work 67 --budget 320000000
Joint7P7B0 7 7 1,22 1,28 --bits 56 --work 62 --budget 320000000
Joint7P8B0 7 8 1,2 1,6 1,5 --bits 65 --work 67 --budget 320000000
Joint7P8B1 7 8 1,10 1,12 3,10 1,16 --bits 77 --work 79 --budget 320000000
Joint7P9B0 7 9 1,7 1,6 1,10 1,8 2,10 --bits 61 --work 63 --budget 320000000
Joint7P10B0 7 10 1,3 1,2 2,3 --bits 69 --work 71 --budget 320000000
Joint7P10B1 7 10 1,5 1,4 2,6 --bits 65 --work 67 --budget 320000000
Joint8P6B0 8 6 1,2 1,28 --bits 64 --work 154 --budget 320000000
Joint8P7B0 8 7 1,3 1,5 --bits 61 --work 63 --budget 320000000
Joint8P8B0 8 8 1,6 1,4 --bits 59 --work 61 --budget 320000000
Joint8P9B0 8 9 1,2 1,10 1,12 1,8 2,10 --bits 61 --work 63 --budget 320000000
Joint8P10B0 8 10 1,3 2,3 1,5 1,6 --bits 66 --work 68 --budget 320000000
Joint8P10B1 8 10 1,7 1,4 2,6 3,6 --bits 78 --work 80 --budget 320000000
Joint8P11B0 8 11 1,2 1,22 --bits 59 --work 80 --budget 320000000
Joint8P12B0 8 12 1,16 --bits 56 --work 61 --budget 320000000
"""
order = []
imports = ["import Uniform2754IncompleteSideCatalog"]
quotes = []


def write(name, body):
    if name in order:
        raise ValueError(f"duplicate module {name}")
    (out / (name + ".lean")).write_text(body.rstrip() + "\n", encoding="utf-8")
    order.append(name)


lanes = 0
for recipe in recipes.splitlines():
    name, length, price, *args = recipe.split()
    length, price = int(length), int(price)
    split = args.index("--bits")
    keys = [tuple(map(int, pair.split(","))) for pair in args[:split]]
    opts = dict(zip(args[split::2], map(int, args[split+1::2]), strict=True))
    params = (name, length, price, keys, opts["--bits"], opts["--work"],
              29, 2048-length, opts["--budget"])
    replay, link = "D1Replay" + name, "D1Proof" + name
    write(replay, generate(*params))
    write(link, "import Uniform2754IncompleteSideBatchTotal\n"
          "import Uniform2754IncompleteSideCertificate\n"
          f"import {replay}\n" + bridge(*params))
    imports.append(f"import {link}")
    lanes += len(keys)
    count = sum(2 if m == 1 else 1 for m, _ in keys)
    quotes.extend(f"Wide.{name}.key{i}.quote" for i in range(count))

if (len(order), lanes, len(quotes)) != (140, 220, 402):
    raise ValueError("unexpected D1 grid")

write("D1Catalog", "\n".join(imports) + """

namespace Uniform2754.SideEval.D1
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def keys : List CheckedQuote := [
  """ + ",\n  ".join(quotes) + """]

def prices := keys.map CheckedQuote.toQuote

theorem count : prices.length = 402 := by
  rw [prices, List.length_map]
  rfl

theorem valid : ∀ r ∈ prices, r.Valid := checkedQuotes keys

end Uniform2754.SideEval.D1""")

write("D1Bound", """import D1Catalog
import Uniform2754IncompleteSideKey

namespace Uniform2754.SideEval.D1
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly.Stem.Layout

theorem bound (r : Quote) (hr : r ∈ prices) (m h c : Nat)
    (ht : h ≤ r.h) (age : r.m ≤ m) (cap : c ≤ r.c) :
    ∃ a : Key m r.L h c, a.price = r.price ∧ a.bits = r.bits ∧ a.amount = r.amount ∧
      ∀ q, StartChoice m q r.L h c a.primary := by
  obtain ⟨a, hp, hb, ha⟩ := valid r hr m h c ht age cap
  exact ⟨a, hp, hb, ha, Backward.keyChoice a⟩

end Uniform2754.SideEval.D1""")

write("D1Root", """import D1Bound
import Uniform2754IncompleteD1Assembly
import Uniform2754IncompleteStartTable

#print axioms Uniform2754.SideEval.D1.count
#print axioms Uniform2754.SideEval.D1.bound
#print axioms Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly.Stem.D1.bound""")
print("\n".join(order))
PY
