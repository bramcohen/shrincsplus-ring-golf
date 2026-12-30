# Reading the ordinary ring rows at 2,752

## Approach

Strengthen the producer of the first owner seek. Return the ordinary
row equations alongside the same Front. Keep them through the loop
as a fact about the original seek state. At a retained offer, read
the guard and the deep marks from its wire, leaving both shallow
marks and the quarter nonce to the menu proof. The interface uses
SignLogRetainedWrites2752.lean on bramcohen/astra-w17-retained-join.

## Estimate

All comparisons are equalities. There are 44 rows from 45 down to 2.
At depth d in 4 through 6 the last width is exactly 8 times 2^d,
at most 512. The two selected entries are consecutive and the first
index is even. The read fits the copied interval with equality allowed
at its upper end. No additional signer instructions are required.

## Proof

Write c for the column before row j and e for route bit j. The
metadata records (2c+e) mod 2049 and (2c+1-e) mod 2049. These are
the active and opposite columns. Both fit the row by Forward.in_row.
The two children of any active column, in increasing branch order
before reduction, are the preceding pair used by the verifier.
At row 2 the active pair starts at index 2(4o+2l+j), with o the
owner and l,j the two low route bits. Neither of these indices wraps.

During a column, retain the three registers just before each serial
test. The tag at step k is the base address plus 256k. The selected
write therefore saves exactly the node with k links still to run.
The step to k-1 uses the same header, decremented tag and three words
as the unary verifier. At the guard there are 13 plus digit 46 links
left. The first uses radix 135 exactly when that digit is 22.
Opposite marks at rows 2 through 45 have the corresponding digit
left and use radix 131 throughout. At fixed row j, the tag for
column i and step k equals i·2^14 + j·2^26 + 256·(k+1).
With 0 ≤ k < 64, the largest
tag in a column is 256 below the smallest tag in the next.
Even at i = 2048 and j = 45 the upper bound is 3053469696.
Thus no later column or step can overwrite that selected triple.
Subsequent rows use disjoint mark slots and alternate the two label buffers.

Induct down the rows. At 45, completing the saved guard gives the
active label. Completing the opposite mark and ordering by the route
bit gives the two children. At each lower row the pair call uses
those children and the ordinary cap. Its decoded result followed by
the remaining links is exactly RingWalk.parent. Thus descending to
row 2 leaves the ordered pair just copied to Row2.dst .labels.
Unfolding descend one more time gives the stated equality at 1,
with the same fields on both sides, including the quarter nonce.

Retain the selected writes inside the stamped descent used by
SignLogA5Rows2752.lean. Pass them through the copy, clear and seek
frames before projecting to SearchStart. The latter alone only
exhibits a copy source. This construction keeps the hash and source
on one execution. The two low digits are read from the preserved
word at 5120. The accepted layout supplies both the owner index and
the packed header. The selected offer and Held transport the guard
and deep marks to the attached wire.

## Lean work

Separate the first-seek predicate, metadata arithmetic, serial and
column induction, row descent, copy frames and retained field reads.
The interface has no producer assumption in the signer semantics.
The producer must construct both conjuncts at the same endpoints.

In SignLogRingReadSeek2752, firstSeeksWithRows supplies Front and
OrdinaryRows at one seek. The loop can keep OrdinaryRows unchanged.
At the retained offer, OrdinaryRows.read takes the original Front
and the KeptCopy from its first state to the offer. This yields
the descent equation, both low degrees, the owner, the header and
both route bytes. Held.rowNonce separately preserves the two zero
upper nonce words. The selected low nonce enters only at row 1.
