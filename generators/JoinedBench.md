# Two transitions of the joined replay at load seven

`JoinedBench.py` measures the kernel cost of the arithmetic inside two
successive transitions at width 16, seen = true. It writes two modules
that import only Init and each other. Both use `decide +kernel`.

The benchmark has a **unit terminal fee**. It measures transitions without
billing a terminal menu. The mode tables are inputs to the Lean checks.
The generator computes their four tags separately from the alphabet,
checks their sum against the untagged calculation and uses exact mask
counts through five arrivals and broad counts for six and seven.
Connecting these tables and the recurrence to the semantic definitions,
and pricing the actual terminal, remain separate obligations.

## Running

Use the pinned Lean toolchain. The generator imports `CounterFees.py`
from the companion branch `bramcohen/w2-counter-fees` at
`7e7ff997d785a691ab5a10fa82f0120b7cee99ae`. That module reads
`src/Alias29Alphabet.lean` relative to its own checkout. To run from
this checkout with both commits available, use a fresh output directory.

```sh
out=$(mktemp -d)
mkdir -p "$out/generators" "$out/src"
git show 7e7ff997d785a691ab5a10fa82f0120b7cee99ae:generators/CounterFees.py > "$out/generators/CounterFees.py"
cp src/Alias29Alphabet.lean "$out/src/"
cp lean-toolchain "$out/"
PYTHONPATH="$out/generators" timeout 120 python3 -B generators/JoinedBench.py "$out"
cd "$out"
export LEAN_PATH="$PWD"
lean -j1 -M 7200 -o JoinedBenchSix.olean JoinedBenchSix.lean
lean -j1 -M 7200 -o JoinedBenchFive.olean JoinedBenchFive.lean
```

## What the checks exercise

* Stage six checks 5,448 combinations of counts, two older tags and
  incoming bit. The youngest tag does not affect a unit continuation.
  Each arrival polynomial uses 35-bit slots indexed by `e + 8*l`.
  The 64 mode lanes have index `s + 8*(tag + 4*h)`. Reduction modulo
  `2^320 - 1` sums these lanes.
* Stage five checks 15,024 combinations including the youngest tag.
  The 80,040 terms over total arrival count use the full age shift.
  Each count and outgoing bit receives its own continuation from stage
  six. The Python reference multiplies them individually. Lean reverses
  the continuation lanes, multiplies two packed integers and reads
  coefficient 63 at a spacing of 384 bits. Grouping expected values
  by the younger counts keeps the individual numerals small.
* Each arrival factor has coefficient sum at most 17, so the product
  has sum below 2^29. The generator checks that each supplied mode field
  is below 2^144 and each stage-six result is below 2^203. Thus even
  64 products in the second convolution total less than 2^382.
  These size checks run in Python. The Lean theorems check the packed
  results against the supplied tables.

These timings exclude matrix certification, prefix prices, terminal
menus and imported project proofs. They give no bound on the full
per-load price or total build time.
