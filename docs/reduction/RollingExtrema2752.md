# Extremal receipts and the least common archive

Use 30de3cd1a in Uniform2754.HighSource.Rolling. Keep tuned and
sparseTuned byte for byte. In each book move its receipt below its
tuned ledger. Use these proposal declarations in place of the three
large literals, keeping every original check.

```lean
def receipt : Ledger := eval% (List.range 79).map fun k =>
  curve (79-k) (lookup tuned k)

def sparseReceipt : Ledger := eval% (List.range 79).map fun k =>
  curve (79-k) (lookup sparseTuned k)

def archive : Ledger := eval% (List.range 79).map fun k =>
  (List.range (79-k)).map fun j =>
    let x := max (get (lookup tuned k) j) (get (lookup sparseTuned k) j)
    (x * 256^j + j.factorial - 1) / j.factorial

theorem tested : certified 78 receipt tuned = true := by decide +kernel
theorem sparseTested : certified 78 sparseReceipt sparseTuned = true := by decide +kernel
theorem twoCovered : coverAll sparseTuned archive=true := by decide +kernel
theorem threeCovered : coverAll tuned archive=true := by decide +kernel
```

Each pulse adds the following entry with implicit zero padding.
By Pascal's identity the head after h pulses is the sum over j of
choose(h,j) times the original entry j. Induct on h at every starting
index, extending the tail by zeros. Consequently each new receipt is
the upper endpoint allowed by agrees, and the old certified receipt
is pointwise at most this one. For fixed k,j, both old cover tests
demand a common y with j! y at least 256^j times either tuned entry.
Because j! is positive, the displayed natural ceiling is least. It
also gives zero beyond both short rows. The old archive has the
full triangular length and is at least the new archive everywhere.

The values change. The margin and endpoint consumers use sparseReceipt
as an upper bound and can only gain room. For check35 at k below six,
row35 appends zeros and a nonnegative premium after sparseTuned.
The first 35-k tests follow from monotonicity of the binomial sum.
The remaining targets are unchanged. Keep checked35 itself. For the
archive the two new checks suffice for noLoss. Do not transport
arbitrary predicates across this change, particularly equalities to
old literal values. Retain all consumers and recheck them on the
new data before crediting the change. No price or time credit.

The independent replay in generators/RollingExtrema2752.py reads
the three old files by Git object and checks all 9,480 comparisons
and the six check35 rows. The changes affect 2,674 ordinary receipt
entries, 2,677 sparse receipt entries and 3,158 archive entries.
The Python representation of the three proposed ledgers in that
order has SHA256
`c0c050afbf9e900234e198e2ff5c35a6f467ea11bca174cd016fae18c04c80aa`.
