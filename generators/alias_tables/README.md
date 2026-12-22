# Alias29 invoice tables

Use the transition input from the paired low generator at
`data/paired/pairs.txt`. Run from the repository root with an absolute
external output directory.

```sh
timeout 180 python3 -B generators/alias_tables/generate.py "$OUT"
manifest="$PWD/data/Alias29.sha256"
(cd "$OUT" && shasum -a 256 -c "$manifest")
```

The driver checks the 45 original hashes before copying the files. These
sources account for 1,772,525 bytes in the imports of the physical invoice.

## Inputs and checks

* `cost.py` packs the reference pair-law rows and rebuilds the integer
  evaluator and eight cost searches using `src/Alt131.lean`. In
  `pairlaw.txt` each row gives a residue exponent, total count and 80
  upper bounds in units of 2⁻²⁰, unpacked from the original pair table.
* `images.py` reads the original RV64 words in program order from
  Keygen, Sign and Verify and the three byte arrays ms, ro and top.
  It derives the code slices from the section map. The block records
  specify a start offset, length and any branch destinations. The
  signing certificate uses the original moment lists in `moments.json`.
* `gather.py` repacks the low integer rows into the packet triples
  selected by the manifest. The cap proposals in `quotes.txt` are
  indexed by width and load.
* `columns.py` specializes the shared independent-table proof template
  for the five projection modules. The emitted comments preserve the
  original source attribution and historical script name.

The reference inputs live in `data/alias_tables` except where noted.
The module hashes check agreement with the archive. Lean checks the proofs.
