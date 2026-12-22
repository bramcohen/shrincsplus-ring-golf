# Census inputs

These tools regenerate proposed prices outside the source tree. They require
the late_product rate generator and the compiled terminal joins for loads 7
through 28. The manifest checks reproducibility. The proposals are inputs
to Lean and carry no proof authority.

Run from the repository root with a C++17 compiler, GMP and GMPXX. Adjust
include and library paths if needed. Set LEAN_PATH to include the compiled
terminal modules and their dependencies, and use the repository Lean version.

```sh
set -eu
G=$PWD/generators/sat
L=$PWD/generators/late_product
T=$(mktemp -d)
cd "$T"
mkdir pages
for src in "$L/rategen.cpp" "$G/unpack.cpp" "$G/propose.cpp"; do
  timeout 60 c++ -std=c++17 -O3 "$src" -lgmpxx -lgmp -o "$(basename "$src" .cpp)"
done
for m in 0 1 2 3 4 5; do
  PYTHONPATH="$L" timeout 60 python3 -B "$G/terms.py" "$m" > terms
  timeout 360 ./rategen < terms > bank
  timeout 120 ./unpack "$m" < bank > "rates28b$m"
done
cp "$G/CensusExport.lean" .
export LEAN_PATH="$T:$LEAN_PATH"
timeout 120 lean -j1 -M 6000 -o CensusExport.olean CensusExport.lean
for n in $(seq 7 28); do
  timeout 30 python3 -B "$G/terminal.py" "$n" .
  timeout 240 lean -j1 -M 6000 "CensusFrames$n.lean" > "terminal$n.log"
  timeout 30 python3 -B "$G/terminal.py" "$n" . --log "terminal$n.log"
done
timeout 500 ./propose . . > values
shasum -a 256 -c "$G/inputs.sha256"
timeout 240 python3 -B "$G/archive.py" . proposals
```

Each rate word expands in the basis emitted by rategen. The last family
uses radix 2^544. The exporter reads the checked Memo.good and Memo.safe
batches in date order and converts their 26-bit keys and 2048-bit prices
to the terminal CSV schema. To test one load, run only its loop iteration
and check the corresponding line of inputs.sha256.

The recurrence uses degree zero initially and a pooled continuation for
more than ten active labels. It retains separate prices for each width
through block four and shares later blocks. The output `values` lists load,
width and opening numerator. The manifest covers the unpacked rates,
terminal CSVs, raw pages, suffix tables and opening numerators. The final
compression step stores local copies grouped by load.
