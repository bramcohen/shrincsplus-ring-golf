# Physical inputs to the owner tip at 2,752

## Approach

Separate the inputs to the menu computation from the bounds needed when
serializing an opening. The menu needs its lookup table and two degrees.
The opening bound also refers to a third array, the HT0 chain marks.
Preserve each input from its own producer.

## Estimate

The first two inputs already hold at the exact entry state used by the
owner tree. Both reductions have constant proof cost and add no machine
work. The mark array occupies 21 × 54 × 24 = 27216 bytes. The last byte
is below 0x810000. Its address interval is disjoint from the table,
the digit word, and the menu clear. The existing projected ring input
does not constrain all these marks.

## Proof for the menu

Take `SearchStart d s t` from `SignLogRingSearch2752.lean`. Its
`ready.parameters` contains both `Stores.Menu.Table t` and
`Stores.Menu.Degrees t`. Unfolding the latter gives exactly the two
inequalities at word 5120. For a later state, keep the table by
`Table.high` on addresses at least 0xff6000 and the two inequalities by
`Degrees.keep` at 5120. Both are in the frozen input ranges of
`bramcohen/w8-child-insert`, `src/SignLogCapChildTipEntry2752.lean`.
The same `SearchStart` has the flag clear for every active owner in
`ready.clear`.

## Scope of the mark bound

`Choices` in `bramcohen/w8-child-insert`,
`src/SignLogCapChildLeaf2752.lean`, quantifies over every pair
j < 21 and d < 54. Its input is the three words at
0x800000 + 24(54j + d), including the high word at offset 16.
Neither the byte bounds of the menu table nor a high limb below two
implies that the 192-bit value is below 131 × 2^121. For example
2^128 + 3 × 2^121 equals the excluded endpoint.

For termination, `SignOwnerSelected.lean` requires `Records` with
valid menu links. Its selected endpoint permits arbitrary marks.
For the stronger serialization claim the following steps remain.

1. Select the actual HT0 leaf in the builder cuts. Carry its buffer
   through later leaves and groups as in `LowerLeafVisit.lean`.
   At round zero prove the full polynomial value from the coefficients.
   At later rounds use the value equation of `FoldRound.Represents`
   and the remainder modulo 131. Retain all three words of each save.
2. Extend the lower search frame to keep the marked buffer. Its current
   `LowerCall.Safe` stops at 0x80000 and resumes at 0xff6000.
   Pass the resulting mark bound alongside the HT0 return.
3. In the ring, keep the mark addresses via metadata, row frame and
   the final copy's write bounds before projecting to `AtClear`.
   The subsequent menu clear writes only below 0x100000.
4. Use the two actual directory limits for tree installation.
   `Beyond` in `SignLogOwnerTreeStart2752.lean` starts its upper range
   at 0x800200, omitting the first 512 bytes of the bank.
   The layout bound in `bramcohen/w8-child-insert`,
   `src/SignLogCapChildHeads2752.lean`, puts both complete directories
   below 0x800000. Apply this bound inside the installer before
   projecting to `Ready`. From there `Choices.move` suffices.

## Lean cost

The menu proof uses projections and two frame lemmas. Keep it separate
from the mark proof, which requires induction over the builder traces
and a stronger return predicate.
