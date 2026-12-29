# Owner directory trees at a boundary

## Approach

Index the tree invariant by the physical lists of addresses in each directory.
Require allocation recursively at each entry. Preserve this extra information
when the next pair starts, so the next insertion can use the same pool.

## Estimate

A successful insertion adds one tree to exactly one of 128 lists. The proof
needs only membership, even if subtrees share leaves. The finite check covers
all ordered choices of updated and observed lists and depths zero through four.

## Proof

The fixed memory ranges contain every allocated payload and child word, and
all nonrecord addresses of the opening predicate. They induce a tree frame.
Map old members through a frame and split membership in the extended bucket
at its final singleton. Pair a bank with this invariant and its base register
in memory. At a boundary the directory base survives by the low frame
guarantee and the bank survives by the high memory guarantee.

## Lean

SignLogCapForest2752 uses the pool as a hypothesis. It does not establish
allocation for the physical layout or the next fresh child.
