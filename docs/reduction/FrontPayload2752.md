# Surviving retained-front literals and two bin readers

Use the 155-file exclusive RetainedFrontBound closure of FullScope2752
at 552d8ff54. Its 17026162 B are after layout cleanup and before
declaration removal. Do not subtract the numbers below from the
fractionally pruned submission forecast. They are for these exact
blobs only. The local declaration screen here is the census owner's
guarded cuts extract. A fresh closure after integration is still needed.

Run python3 -I -B docs/reduction/scripts/FrontPayload2752.py DIR at
ba77e73e2 plus this script. DIR supplies the historical front.tsv
and cuts extracts pinned by digest in the driver. Stdout SHA256
6927be29304e160e4518e1c3bf327652e802a6762c190f6b31ab6555aeebfd47.
The script verifies the exact source blob, cleaned size and zero
removed declarations for each of the 58 matched modules. All 58
survive that screen. These data expressions are disjoint.

| Modules | Files | Raw B | Clean B | Expression B |
|---|---:|---:|---:|---:|
| ShortData and SetsData | 7 | 3782888 | 3693737 | 3677072 |
| ColData numbered files | 17 | 4246064 | 4240154 | 4172621 |
| BinsData numbered files | 34 | 5006058 | 4997844 | 4957300 |

ShortStreams2752 at b7f805bdb keeps 302295+249793 B for pages,
28 B for the new value and 80000 B for changes. Relative to
cleaned expressions it saves 3044956 B, 87460 less than on raw
literals. ColumnSlots2752 at fd544f2c9 still saves 2420572 B since
the 961 K and W expressions are each one line. Neither counts
the removal of any headers or support modules.

## Bin encodings

Preserve Uniform2752InteriorBandSieveBinsTab.Rows exactly, including
the orders of keys, lows and series. At each i put one natural
literal per key (M,e). Its low 12 bits are 102i+3M+e so literals
of different keys cannot agree in their low 64 bits. Extract M,e
by first reducing the tag modulo 102 and then dividing by 3 with
remainder. Read the number of lows in eight bits. For each low
read its value in eight bits and its series length in five. Then
read each column in five bits. Two alternatives follow.

* BF stores an eight-bit length after the column and then the
  count in exactly that many bits. A zero length encodes zero.
* BP stores no further fields. At column c of low l, insert
  fieldAt 288 (rowN i M e c) l from SieveBinsPack. Reuse
  rowN per key and column, since l only selects a field.
  Its definition is upstream of BinsData.

Decode with structural recursion on the indicated small lengths,
using a shift and mask for each step. For a field x of width b
and remaining word z, x+2^b z has remainder x and quotient z
because x<2^b. This includes b=0, where x=0. Induction on the
fields proves BF round trip. For BP it proves the position
round trip. The driver checks the count replacements against
the 288-bit words formed from the old rows by column. Agreement
of those words with rowN is the old goodE comparison. The script
itself does not recompute rowN.

For either choice replace only the definitions of rows, and keep
the nine original goodE checks per i and every shapeOK and walk
check. Even a missing positive field in BP would fail comparison
with rowN, since good_spec and bins_of_good prove equality at
every in-range index and the omitted field reads zero. Keep Desc,
field-size and key and series conditions. No external decoder
correctness or equality with the old literals is a proof premise.
The same checked interface supplies every downstream use.

All 1584 keys, 33951 lows and 156588 entries round trip. Hex
words including separators cost 3455758 B for BF or 320417 B
for BP. The two word sequence digests appear in stdout, positions
first. Maximum literal lengths are 7589 and 840 characters. Reserve
80000 B per option for readers, wrappers and integration. Together
with cleaned SS and CS the gross modeled cuts net of reserves are
6887070 or 10022411 B respectively. Against the original 155-file
layout subtotal this would leave 10139092 or 7003751 B before
any other removal. Do not also credit a replacement of the front
root or the original SS.

## Time sensitivity

Price 30 traversals per entry, nine goodE, one shape and twenty
main rate consumers. Assume one shared decode across widths in
a main check. Two passes at 12 μs per entry add 112.74336 CPU s.
For BP also charge 400 μs per live column computation, 13022
per traversal for 312.528 s more. At 4 ms per column that extra
charge alone becomes 3125.28 s. These scenarios ignore reduced
elaboration cost and are sensitive to cache sharing, repeated
widths, low-level unfoldings and use of only i below 30 in main.
Test BinsData4 and a matching main rate before selection. No
timing or Lean validation is claimed.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 10.7.5 and 11.6.4 W17.SSC | 3 | astra-w17 | FrontPayload2752 replaces SS on cleaned layout | 0 | −3044956 | +17.1224 |
| 10.7.5 and 11.6.4 W17.CS | 3 | astra-w17 | same, survival evidence only, original delta unchanged | 0 | 0 | 0 |
| 10.7.5 and 11.6.4 W17.BF | 2 | astra-w17 | FrontPayload2752 stores counts | 0 | −1421542 | +112.74336 |
| 10.7.5 and 11.6.4 W17.BP2 | 2 | astra-w17 | FrontPayload2752 positions only instead of BF | 0 | −4556883 | +425.27136 |
