# Paired low receipts

Run from the repository root with Python 3 and an external output directory.
The generator builds the tables in temporary storage. It checks the exact set
of module names and all 210 hashes before copying the files.

```sh
timeout 1200 python3 -B generators/paired/low.py "$OUT"
manifest="$PWD/data/Uniform2754PairedLow.sha256"
(cd "$OUT" && shasum -a 256 -c "$manifest")
```

The output supplies the low tables for `Uniform2754PairedLowComplete`.
The original sources occupy 98,920,870 bytes before compaction. Lean checks
the prices and the recurrence when building the import closure.

## Input records

The following small proposal inputs in `data/paired` preserve the choices of
the original search. The recurrence reads the 16 exact terminal cells from
`src/Alias29ContactsPairCapCodes.lean`.

* `pairs.txt` contains the nonzero low transition rows decoded from the
  original GatherPool packets. Each record gives block, follower count,
  two activation counts, input and output flags, tag, common denominator
  and coefficients in increasing survivor order. A coefficient is the
  corresponding 160-bit packet field divided by 16.
* `masks.txt` lists load, block and a hexadecimal selection bitset from
  each original run. The state index is `((k*9+x)*9+y)*9+z`. The bit
  records whether the original offer had a nonzero field. The generator
  recomputes the field values by backward induction.
* `step.txt` uses the same bit order for the load-17 restart.
* `schedules.json` records the price proposals and initial vectors by
  schedule, width index and load. The entries come from the original
  price, raised-price and starts tables.

`profiles.py` builds two profiles at each of loads 17 and 28 and extracts
the two shared matrix lookups. `restart.py` computes three checkpoints.
`prices.py` emits the three scalar tables. `runs.py` builds nine stages
for each load from 7 through 28 with the integer arithmetic in `rates.py`.
