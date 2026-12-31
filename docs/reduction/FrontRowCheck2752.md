# Independent check of W17.BP2 and W17.BF pilot contract

At ba77e73e238c6e12f276bce4e08786de37de61dc run
`python3 -I -B docs/reduction/scripts/FrontRowCheck2752.py` with
the script from this commit. This closes a data check in W17
FrontPayload2752 at b633c6274. Its BP reader used words assembled
from the same literals. Here only the observed side uses BinsData.

## Independent side

For each of seven AggData files take d(e,eta) at column z+7e.
Read its descending indices as 129m+g. The values are below 2^50,
so the sum over 21 columns fits in 72 bits. Thus a nonzero sum at
(m,eta,g) is equivalent to a nonzero entry in any column. Remove
(m,g)=(3,0) only from the gap test. Write h for one plus the maximum
remaining gap at (M,eta), or zero if none.

Start a 129-vector v with a unit at zero. Each step distributes
v[d] to min(128,d+s) with multipliers 15,31,63 for s=16,8,4.
For targets below 128 only the source at target minus s contributes
if it exists. At 128 all d with d+s≥128 contribute. This proves by
induction that after i steps v equals BinsFast.erasV i. Its mass is
109^i. For each gap g pack the sum of v[g..128] in field zero,
then v[g-l] at positive fields l≤g, with other fields zero.
This is exactly wtN, since g<129. Use 288-bit fields.

For i≤M take the dot product of these words with AggData values
at (M−i,eta,col) over g≥i, reduced modulo 2^(288h). For i>M use
zero. Empty gap sets give zero even when M≥i. This computes rowN
directly by BinsPack. On the observed side verify key uniqueness,
descending lows, series column uniqueness and all index and field
bounds before packing by low. Compare the entire integer even for
missing keys and columns. A discrepancy in a single field changes
the integer by uniqueness of base 2^288 expansion.

All 72828 words agree, 13022 nonzero. This covers 9394812 fields,
1584 stored keys and 156588 series entries. SHA256 of the stream
in ascending (i,M,eta,col) order, 4644 little-endian bytes per word,
is 774c41b86a825ab810cf56913d988e3c2573855f9bae31bef76e4edf8e5585de.
Shard 4 has 84 keys, 11697 entries and 638 live columns.

## Pilot contract

Use only the two existing W17 encodings. For a 12-bit tag t recover
M=(t%102)/3, eta=t%3. The leading eight-bit length after the tag
counts lows. Recurse on that length, reading eight bits for low and
five for the series length. Recurse on the series length, reading
five bits per column. BF then reads eight bits for b and b bits
for the count. BP2 instead reads fieldAt 288 (rowN 4 M eta col) low.
Each step returns the ordered list and remaining high word. For a
width b field a below 2^b and suffix u, reducing a+2^b*u modulo 2^b
recovers a and shifting right by b gives u. Induct first on series
length then low count. This preserves order and all positions,
including the zero width BF case. BP2 count agreement on these
positions follows from the full word comparison above.

Keep the existing BinsData4 namespace and the following targets.

~~~lean
noncomputable def rows : Rows
theorem good00 : goodE 4 rows 0 0 = true
theorem rows_good : good 4 rows
~~~

Keep all nine goodE theorems through good22 with their original
proofs. They cover M by M/12 and eta by cases, including absent
entries. Thus bins_of_good remains applicable independently of this
script. Keep all downstream shape and walk checks. This is a Python
data result and a transcription plan only. No Lean pass, time saving
or additional source credit is claimed.
