# Offer slices and owner headers

Paper review at 3ad7f2a43 on bramcohen/w2-a5-integrate, the
a5follow4 pin. Both repairs preserve the consumer conclusions.
This is independent of whether the Lean job succeeds.

## Offer execution, step 7.8.5.5.12.17.3

The exclusion of all stops from [0x151c,0x2100) used before
42d70567f is false. Set the PC to the layer's successPC.
SignLowerPick.exitPC supplies 0x1d68, 0x1f0c and 0x2054,
each in the interval. This refutes the proposed intermediate
exclusion without assuming the whole interval is executable.

Use SignLogOfferDraw2752's separate routine intervals. In
Alias29Images, unpack is List.ofFn on Fin n. Consequently the
18 instructions of Alias29StartDiv occupy [0x151c,0x1564)
and the 15 of SignHalfUpper occupy [0x20b0,0x20ec).
All three success PCs are in the gap. SignLogSegments gives
miss PCs 0x142c, 0x143c and 0x8cd8, and the common stop
0x136c. These miss both slices too.

The repaired fromSlice supplies exactly the premise of
SignLogSlice.slice_run by applying clearPC to a hypothetical stop
and pairing the two fetch bounds. Each inductive step uses the
source PC. The zero-step case needs no exclusion at the final
state. CodeAt and the sliced run therefore give the same steps,
cost and quiet prefix. The two uses are divideRow and halves_run.
The existing paper claim about the two intervals stands.

## Header residue, step 7.5.7

Read the outer recursion of SignLogA5InnerHeaders2752 with
**i ≤ j < h.count**. The abstract lemma at 622738b4a is

~~~lean
theorem residue {rs : List Row} (ok : Plan rs i n)
    (hi : j < n) (lo : i ≤ j) :
    (header rs i j).toNat % 4096 = 1536
~~~

Without lo, take rs empty, i = n = 1 and j = 0.
Plan reduces to 1 ≤ 1 while the empty header is zero.
With lo the empty case contradicts n ≤ i ≤ j < n.
For a nonempty list and j < 2*i the word before reduction is

    0x10000000 * (rs.length - 1) + 0x600 + (j-i) * 65536

where rs now denotes the tail and subtraction is natural.
Both multipliers and the word modulus are divisible by 4096,
leaving 1536. Otherwise 2*i ≤ j and Plan gives the tail plan
at 2*i, so induction applies with the same upper limit.

Installed already requires 1 ≤ j. At the two explicit uses with
i = 1, ChildPair has j = 2 or 3 and DescriptorMoves has 4 ≤ j.
Both give the missing lower bound directly. Frame zero remains
outside the result. These are the bounds already recorded in
the two census rows. There is no change to the budget.
