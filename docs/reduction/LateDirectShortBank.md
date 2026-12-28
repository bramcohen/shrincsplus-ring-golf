# Smaller rate bank for the late direct proof

## Approach

Preserve families 0 through 5 in the prefix calculation. In the
terminal calculation retain the rows through total degree eight
in families 6 through 9. For higher degrees use a separate upper
bound on the total mass, as in [the terminal split](LateDirectSix.md).
The [zero incoming rows](LateDirectIdle.md) are independent of this
change and can use the same lemma for all three widths.

## Estimate

The reduced table source measures 994,193 bytes, down from 2,079,486.
This saves 1,085,293 bytes before changes to the row proofs. The
calculation concerns source size only.

## Proof and reproduction

Run from the repository root with assertions enabled.

```sh
python3 -I -B docs/reduction/scripts/late_direct_short_bank.py > src/LateDirectTables.lean
for f in 1 2 3; do
  for k in Prefix Pool; do
    python3 -I -B docs/reduction/scripts/late_direct_idle_rows.py "$k" "$f" > "src/LateDirect${k}${f}.lean"
  done
done
```

Filtering precedes layout and encoding. Each removed row has family
at least six and total degree at least nine. None of the prefix or
low terminal tests requests such a row. The layout function checks
the head and body for each retained row, including the effects of
flag merging, and the generator verifies each packed field. Removed
rows have empty headers. Their values cannot be used as upper bounds
on the original rates. The terminal proof needs the mass bound for
all queries beyond the retained range.

All prefix and pooled checks use the new concrete tables. For families
one through three the true incoming cases follow by the zero lemma
and induction over the tested columns. The remaining cases keep
their direct kernel checks.
