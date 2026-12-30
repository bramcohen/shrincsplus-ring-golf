# One endpoint function for each retained lower call

For any physical ResultLeaf with fixed layer, hash, seed, tree, group and
within-group position, choose its trace and take v immediately before export.
At column d read the three words L,M,B at endpointAddr d and offsets 8,16.
Define Y(d) as the concatenation of the low bit of B, M and L, in that order.
Via.bit implies B < 2 for every d < chains l. Thus the two 64-bit slices
recover L and M, and the word of the high bit recovers B. Put no requirement
on larger indices.

For two such traces the entry loads preserve x4 and x27 by leaf_entry.
AtLeaf.leaf and offset identify them. Memory is unchanged at this cut,
so AtLeaf.values identifies the coefficient table and AtLeaf.index the tree
word. No previous endpoints exist at column zero. Apply via_agree to these
facts, with digits ≤ 25 since size ≤ 12. Its Ends projection identifies
all three words at every active column, even for different mark flags.
Consequently both traces have EndRead for the same Y on every active
column. This includes the last three columns by computation of plain and
Leaf.first at each of the three lower layers.

For each retained l, KeptHead.tipRead and Builder.result supply an initial
ResultLeaf with seed and tree from lowerStart. Use the argument above to
obtain one Y for every ResultLeaf at those parameters. Assemble the three
tables with an arbitrary table at index 3. This gives Retained.exports,
hence Retained.triples, with a witness of the full table at every lower
layer for later column proofs. No statement that arbitrary Y satisfies
Columns follows. The upper layer must still use a table from its own run.
