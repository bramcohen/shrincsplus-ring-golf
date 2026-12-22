# Paired high receipts

Use the shared `rates.py` and `data/paired/pairs.txt` from the paired low
generator. Run from the repository root with an external output directory.

```sh
timeout 1200 python3 -B generators/paired/high.py "$OUT"
manifest="$PWD/data/Uniform2754PairedHigh.sha256"
(cd "$OUT" && shasum -a 256 -c "$manifest")
```

The high generator checks 49 files totalling 19,580,300 bytes against their
original SHA-256 hashes. Use the output when building
`Uniform2754PairedHighComplete` and the physical invoice.

* `tiles.py` recomputes 35 tables at loads 30, 34 and 44. It evaluates the
  common stages once per load and branches by width at the first block.
  Below degree 13 the tail uses the largest charge over the possible
  splits. At higher degrees it uses the total coefficient mass and the
  sum of continuation prices.
* `broad.py` computes the degree sums and the broad continuations for
  loads 50 and 73. The mass table uses the original packet units, with
  16 units per coefficient in the shared transition data.
* `menus.py` emits the candidate price schedules and opening checks from
  `data/paired/high.json`. The records contain a width index, load and
  either a proposed price or a vector of initial bounds from the original
  Budget, Menu, Caps and Starts tables. The three entry modules reuse
  the Caps vectors. The Lean proofs check the bounds.
