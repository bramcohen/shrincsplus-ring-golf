# Sparse lane inputs for PairBatch

At cae8a714ff the 36 naturals in PairBatch0 through PairBatch5
occupy 92494 hexadecimal digits. Their consumers in PairFinish
need their exact values. PairCompute.unitAt uses spacing 28 and
every term of twoCodes has multiplier 4 or 8. Use the following
representation for the inputs alone, retaining all 36 fastBlock
rewrites and kernel decisions.

## Exact expansion

For a source natural X define c(j) = (X >> (28*j)) mod 2^28.
Check X < 2^(28*1024) and for each j < 1024 check
c(j) < 2^20 and 4 divides c(j). These conditions are tests
on the actual literals. They require no upper bound on a
hypothetical arbitrary block. For each nonzero digit put

    tag(j) = j + 1024*(c(j)/4).

It is positive and below 2^28. Pack the tags in increasing j
order with the first occupying the low 28 bits. An empty list
gives zero. For the decoder use the following recurrence with
fuel f, choosing f=1024 or the exact number of tags.

    expand(0,p) = 0
    expand(f+1,0) = 0
    expand(f+1,p) =
      let t = p mod 2^28
      ((4*(t / 1024)) << (28*(t mod 1024))) + expand(f,p >> 28)
      when p > 0.

Induct on the list of tags with fuel at least its length. In
the cons case packing gives t + 2^28 * pack(tail). Positivity
ensures the decoder takes the nonzero branch. The low residue
and quotient recover t and the packed tail. Division of t by
1024 gives c(j)/4 with remainder j. Exact divisibility by four
therefore restores c(j). Add the induction result for the tail.
The resulting sum is X by 1024 steps of Euclidean division in
base 2^28, using the checked upper bound to drop the last
quotient. No carries or index collisions have been assumed for
an unverified block.

## Pilot and trade

I scanned each def v followed by two digits and its hexadecimal
natural in file order. For all 36 inputs I extracted indices
0 through 1023, checked the coefficient conditions and tested
the decoded integer against the entire original. Equality also
checks the high quotient is zero. The 3388 nonzero digits had
maximum index 1020 and maximum value 1040400. Seven hexadecimal
digits per tag give at most 23716 digits overall.

Implement expansion once in PairBatchFast. Materialize each
literal with eval% and keep the original block check and its
axiom dependencies. This avoids re-expansion at every use.
The new input layer is only a producer of witnesses. Its
implementation need not be trusted to prove the block checks.

W19.15 in ReaderTradeCensus2752 reserves 8778 B from the
68778 B gross saving for expansion, imports, calls and overlap.
Allow 10 extra CPU seconds for elaboration including the added
evaluation import over six files. No timing is claimed. The
original input option buys back this cost. Use instead of any
other packing on these same 36 numbers. PairBatch is separate
from the MorePairs diagnostic rows and the 90 cost lists.
