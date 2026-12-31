# Layer induction for the physical owner rows

Work at a fixed height H in {4,5,6} and w = 2^H. A layer at heap
depth d with k levels remaining has d+k=H and d≥1. Bundle the shape,
the label kit K and, for each j<2^d, a Named embedding of K.Port
starting at j·2^(k+2), with width 2^(k+2) and rank bound 16+k.
At d=H these are tip and tipAt. To form a parent at depth d from
children at depth d+1, use branch and glue child 2j to child 2j+1.
Add one site for merge k j where k is the children's remaining depth.
Both children are contiguous by block_left and block_right. The
new site starts at the first child's start, since j·2^(k+3) is
the parent's start. Its rank is 17+k. The new width follows from
block_sum. The height and index bounds are k<5 and j<32. All
transports of the start or width can preserve the run field literally
by rebuilding the Named proof fields. Thus each of the three port
restrictions of this embedding computes by projection.

Glue the two depth-one names at indices 0 and 1 for the full embedding.
This is the same numbering procedure as subtreeAt and numberAt.
Use the arbitrary-embedding version of isolated.facts underlying
Basis.facts so no equality of dependent proof transports is required.
All names depend only on L and the dimensions. Compose with the same
fixed atom embedding e after gluing.

## Success invariant

At heap index i=2^d+j, evaluation of the named kit under z returning
some xs implies both of the following.

* Every o in [j·2^k,(j+1)·2^k) has TipAtOk for some list.
* For every global TipUnique witness, the Installed.Data row i with
  that witness, the fixed position proof and the thresholds below
  evaluates under f to some xs.

The second clause is an implication so the global witness is not needed
during descent. At a leaf the first clause is the given success. For
the second use Data.atLeaf and tipCapacity. The physical packet sequence
decodes pointwise to orderedTip, and TreeModel.phys_spec gives Nodup
for xs. Hence the physical singleTip succeeds with exactly xs.

At a parent, set ps to disc at stopStep truncated to the new cap.
The abstract join succeeds only if both children succeeded, and
ps.map read is duplicate free and has length at least the old cap.
The child intervals partition the parent interval at (2j+1)·2^k.
For any witness the two child evaluations therefore give the same
ordered lists in Data.node. The physical join uses the same filter
because rowTag is 2^b. Its read equals the abstract read on every
operand pair by mergeRead, since log2 i = d and i-2^d=j. Consequently
it reproduces ps, its map and both successful tests. The depth table
below gives (b,old,new) for the levels above the tips.

| d | H=4 | H=5 | H=6 |
|---|---|---|---|
| 1 | 9,9667,12250 | 9,9667,12250 | 9,9667,12250 |
| 2 | 9,2319,2640 | 9,2319,2640 | 9,2319,2640 |
| 3 | 8,1183,1250 | 4,1183,1250 | 4,1183,1250 |
| 4 | tip | 8,162,162 | 4,162,162 |
| 5 | | tip | 8,77,77 |

For Data.threshold take 2319 below 8, 1183 below 16 thereafter, and
the physical cap elsewhere. Data.old supplies 9667 below 4 and the
minimum with the physical cap everywhere. The table follows by
unfolding rowCap and rowModulus over [2^d,2^(d+1)).

Finally Good rules out a missing root child. The two successful
intervals cover all owners below w, so tipDistinct supplies the
single global witness. Specialize both second clauses at that
witness and use the identity label maps to obtain rawPhys equality.
