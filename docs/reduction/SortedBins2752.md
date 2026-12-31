# Reconstructing the support of each bin

Use the same 21 packed words per key as BinDifferences2752. Dispense
with all position streams by extracting their support. The intended
interface in Uniform2752InteriorBandSieveBinsTab is

```lean
private def levels (packed : Array Nat) : List (Nat × List (Nat × Nat))
def sortedRows (i : Nat) : Rows
```

For each of the 34 indices substitute its numeral for i in the
following supplier and retain the nine goodE checks and their join.

```lean
noncomputable def rows : Rows := (eval% sortedRows i)
theorem rows_good : good i rows
```

Enumerate M from i through 33 and e from 0 through 2 in lexicographic
order. For a nonempty array scan columns 20 down to 0. Each column
starts with the corresponding word as quotient and low equal to zero.
While the quotient is positive, prepend the column and remainder to
the bucket for low if the remainder is positive, then divide by
2^288 and increment low. An equivalent bounded loop stops at 129.
Scan lows from 0 through 128, prepending nonempty buckets. Omit
empty keys. Accumulate keys backwards and reverse once at the end.

After j divisions the quotient is the word divided by 2^(288j).
This follows by composing the two natural divisions, so the next
remainder is exactly fieldAt 288 at j. No word exceeds the 129-field
capacity by the final modulus in words. After processing columns
down through c, each bucket contains exactly the positive entries
with indices at least c in strictly increasing order. The inductive
step either prepends one new least index or leaves the list alone.
Consequently all lows are strictly decreasing and every series has
distinct columns below 21. The missing-key and missing-low cases
give zero for every column. The empty array also gives no lows.

For a series with distinct columns, look returns zero when the column
is absent and its unique value otherwise, by induction on the list.
Thus sorting preserves look. With keys and lows fixed this gives
identical colRow lists, hence identical goodE results and binsLook
values. The shapeOK check uses only bounds and distinctness within
each series. In the front walk, encW_ser rewrites the weighted series
as packR of its look function, so the order cannot affect the result.
Literal list equality would be false. At i = 4, M = 6, e = 0, low = 60
the original columns are [20,9,12,17,19,18,11,10].

Run docs/reduction/scripts/BinDifferences2752.py --sorted. For every
index the extracted table equals the reference after sorting each
series, including empty indices 32 and 33. There are 1584 keys,
33951 levels, 156588 positive pairs and 22325 changed series.
This removes 69720 stream bytes before syntax and reader changes.
Recheck all decisions and the downstream walk before adoption.
