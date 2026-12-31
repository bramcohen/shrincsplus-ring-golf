# Shared position tables for the sparse bin reader

W21.107 is incremental to the positions-only BP encoding in
FrontPayload2752 at b633c6274. Retain its rowN source of
counts, goodE, shape and walk checks. This proposal replaces
only the BP position words. Use the same 34 historical
BinsData modules at 3ebc95883. No change to the interface
Rows, including ordering within a series.

## Two small tables

Each of the 1584 keys has a strictly descending list of lows
below 129. Across the keys there are 185 such lists. Store
each as a 129-bit mask with bit l for low l, sorting the
lists lexicographically to assign their indices. Read the
mask by taking its highest set bit and removing it until
zero, with fuel 129. Strict decrease matters because the
reader returns the largest index first.

For each low retain the column list in original order.
There are 1459 distinct lists of length at most 15. Rank
these by descending occurrence count and then lexicographic
order. Pack column c as c+1 in a five-bit field. The list
is one 75-bit word in low-field-first order. At a nonzero
word read the low field, subtract one and shift right five.
Stop at zero or after 15 steps. Positive encoding preserves
trailing occurrences of column zero.

Both tables use 64 records per page. Use tags 3600 through
3602 and 3700 through 3722 respectively, in the low twelve
bits. To read field j shift by 12 + w·(j % 64) in page
j / 64 and reduce modulo 2^w. Earlier fields and the tag
sum to less than the divisor. Later fields contribute
multiples of the modulus.

## Key stream

Retain the BP key tag 102i + 3M + e in twelve bits, then
the mask index in eight bits. For each successive low store
the rank of the ordered column list. Ranks 0 through 62
take six bits. All others take six one bits and then the
full eleven-bit rank. This permits zero rank in the last
field since the mask determines the number of reads.

~~~lean
def pushColRank (j rest : Nat) : Nat :=
  if j < 63 then j + 64*rest else 63 + 64*(j + 2048*rest)

def popColRank (z : Nat) : Nat × Nat :=
  if z % 64 < 63 then (z % 64, z / 64)
  else (z / 64 % 2048, z / 64 / 2048)

theorem pop_pushColRank (j rest : Nat) (hj : j < 1459) :
    popColRank (pushColRank j rest) = (j,rest)

theorem topLow (l tail : Nat) (h : tail < 2^l) :
    Nat.log2 (2^l + tail) = l ∧ 2^l + tail - 2^l = tail
~~~

The first proof takes quotient and remainder by 64. In
the second branch the remainder is 63 and the quotient
has remainder j modulo 2048 by hj. For topLow the sum
lies in [2^l,2^(l+1)), so its floor log is l. The second
conjunct is cancellation. For a strictly descending list
headed by l the remaining distinct powers lie among
positions below l and sum to at most 2^l−1 by the geometric
series. Thus topLow applies. Induct on the remaining list
of lows, carrying the suffix of the rank stream. At the
head apply both lemmas. At that rank the column word
decodes by induction using 1 ≤ c+1 ≤ 21. Read each count
by BP at the same column and low. The recursion on the
remaining mask and ranks returns the original order.

## Replay and price

Run python3 -I -B docs/reduction/scripts/ReaderBinDirectory2752.py.
The script packs the old counts by column at stride 288,
then verifies all keys, 33951 lows and 156588 entries.
As in BP this does not independently evaluate rowN. The
goodE comparisons linking those words remain required.
The checks also cover the two empty input tables.

| Short rank width | Payload B |
|---|---:|
| 2 | 123349 |
| 3 | 119911 |
| 4 | 118090 |
| 5 | 115636 |
| 6 | 114723 |
| 7 | 115971 |
| 8 | 118883 |

These sizes include both tables, hexadecimal literals and
two separator bytes apiece. At width six the longest word
takes 2062 characters. Concatenated words in page then
key order, each followed by comma and space, have SHA-256
e6cb0531bfa173d6f91ee0b6bda5bb70b0ae28c5788912412efe2259c2372c4c.

Gross reduction 320417 − 114723 = 205694 B. Allow 35694 B
for the extra dispatch, readers and proof overhead. Net
−170000 B on BP only. Keep the full BP cost of computing
columns and reading counts. For 30 traversals of the same
positions in one kernel pass allow 20 μs extra per low
and 2 μs per column, giving 20.3706 + 9.39528 seconds.
Reserve 10.23412 seconds for shared overhead. Net +40
combined CPU seconds, zero μG. At k = 0.30 assign 28 s to
elaboration and 12 s to replay. Actual repeated expansion
needs measurement. Test a crowded page plus a full main
consumer before adopting this option.
