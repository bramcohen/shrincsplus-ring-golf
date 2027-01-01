# Generating the six FullLow lookup trees

W21.55 uses the same source as the packed plane definitions,
315d20a4c3fd2e91085b340eaacfafb9e81ff30a. In
Uniform2752FinalPProductFullLowDefs replace only the six literal
KeyTree expressions. Keep the banks and their checks unchanged.

## Construction and invariant

In the order of collapsePlane in Uniform2752FinalPProductScalarV2
visit each Dense.slot (p x y) (z * L + w) once. Skip code = 0.
Collect code % 2^72 into a sorted set, including key zero when
its code is nonzero. Check the size m is at most 2^h. Append
2^72 + i for 0 ≤ i < 2^h − m. Let f index this array.
Use Profile.part k j for j = 0 through 3 at each real key k.
At each padding key k use the leaf (k,0,0,0) without truncating k.

Proposed definitions and statement in Uniform2754.ChainDetailed.Product,
with leafOf performing the preceding case split and makeKeyTree doing
the collection and calling build at offset zero, are

~~~lean
def build (f : ℕ → ℕ) : ℕ → ℕ → KeyTree
  | 0, lo => leafOf (f lo)
  | h+1, lo =>
    let mid := lo + 2^h
    .node (f mid) (build f h lo) (build f h mid)

theorem wf_build (f : ℕ → ℕ) (h lo : ℕ) :
    KeyTree.wf h (build f h lo) = true

def kt4 : KeyTree := eval% makeKeyTree 12 10 Uniform2754.Small.Packed.Dense.S4.data
~~~

Induct on h generalizing lo. Both leaf cases pass wf and each
node conjoins the two induction results. For a strictly increasing
interval of length 2^h starting at lo, find on f (lo + j) returns j
for j < 2^h. At depth zero j = 0. At the successor the split is
at the first key of the right half. Strict increase selects the
left exactly for j < 2^h at child depth h. Otherwise recurse with
j − 2^h and restore the offset. The same two index cases in get
return the original leaf. Thus every nonzero slot passes the
quad comparison, and repeated keys still add every signed weight
in the original order. A size overflow or mismatch rejects the
candidate. Generate only data with the existing eval% facility
and a derived Lean.ToExpr instance if supported. Keep wf, collapse,
center-row and template proofs as the acceptance tests.

## Independent reconstruction

Run `python3 -I -B docs/reduction/scripts/ReaderKeyTree2752.py`.
The script reads the Alias29Alphabet words as four little-endian
nibbles. Histogram at digit + 1 and prefix along four axes give
the counts A. Apply the forward differences with zero outside
the cube to identify the nonzero quickDiff support. Every supported
(x,y) has the specified packedPlane arm, with zero default elsewhere.
The absolute difference is at most 16 times 2025, fitting 23 bits.

For a tuple p let C(l,h,v) read A at p on [l,h) and at the maximum
n elsewhere, returning zero when v < 4 and p[v] < n. Group the
evaluateList terms by their final visit. A center streak ending
at j contributes C(0,j,j) with multiplicity 2^(3−j) for j < 4 and
one at 4. For each free position i from start through 3 add eight
copies each of C(0,0,i) and C(i,i+1,4) to the inactive sum. For
each join j from i+1 through 4 add C(i+1,j,j) with multiplicity
2^(3−j+i) for j < 4 and 2^i at 4. Only streaks and joins ending
at 4 contribute to the live components. All components fit 18
bits. Assemble them in packedCode order, center inactive and live,
then free inactive and live. Compare every constructor and numeral
after whitespace normalization, including all padding.

| shape | width | b | start | L | depth | distinct | RHS bytes |
|---|---|---|---|---|---|---|---|
| 0 | 16 | 0 | 4 | 9 | 9 | 325 | 46005 |
| 1 | 16 | 1 | 3 | 8 | 9 | 508 | 48104 |
| 2 | 32 | 1 | 2 | 8 | 10 | 694 | 105122 |
| 3 | 64 | 1 | 1 | 8 | 11 | 1079 | 222454 |
| 4 | 16 | 2 | 0 | 10 | 12 | 2282 | 465779 |
| 5 | 16 | 8 | 0 | 9 | 11 | 1943 | 216997 |

All six agree. The normalized trees with one newline each give
SHA-256 c52c39834297a8c2d1a74b47604611d5aeeb76d840e70d4e9301596789359aeb.
This is a Python comparison only.

## Incremental estimate

The six stripped expressions total 1,104,461 bytes. Debit the full
653,039 already credited to S5 (10.8.6, SizeTrades2752 at b2173cee2)
and reserve 31,422 for helpers and overlap. The remaining target
is 420,000 bytes at zero μG change. Replace S5's implementation
while retaining its credit once. At 0.1 ms per slot including set
work and 0.75 ms per emitted constructor, 35,410 slots and 20,474
constructors cost 18.8965 CPU seconds, rounded up to 20 without a
parsing credit. This is a sensitivity estimate. Pilot shape 4
alone under the existing memory gate before adopting the trade.
Reification of a recursive tree and peak memory remain untested.
