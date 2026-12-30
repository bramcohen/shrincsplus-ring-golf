# Reading a fixed owner model as heap rows

## Approach

Work at a single height, load and embedding of owner atoms into
answer coordinates. Use SignLogOwnerModel2752.md and
SignLogOwnerPorts2752.md on bramcohen/astra-w17-capped-rows.
The target is the execution interface of SignLogCapChildBeforePaid2752.md.
First separate the heap representation from the evaluation of a tip.
Use structural equations of the actual kits for the former. For the
latter ask only for the value at a live index of a successful tip.
In particular never require all physical tips to have distinct outputs.

## Size check

At depth d the heap indices are 2^d through 2^(d+1)-1.
Below the root the two halves start at depth one. There are
H-1 joining levels and one tip level, for H equal to 4, 5 or 6.
The parameters at each joining level are as follows.

| d | comparison bits | old | capacity |
| --- | --- | --- | --- |
| 1 | 9 | 9667 | 12250 |
| 2 | 9 | 2319 | 2640 |
| 3 | 8 if H=4, otherwise 4 | 1183 | 1250 |
| 4 if H≥5 | 8 if H=5, otherwise 4 | 162 | 162 |
| 5 if H=6 | 8 | 77 | 77 |

The tip capacities are 616, 274 and 211 in height order.
These are the entries of caps after the unused root position.
The exponentiated comparisons give the corresponding entries in
moduli. In particular the two models use the same truncation
even when old differs from capacity. This comparison needs three
short lists and no enumeration of individual nodes or labels.

## Heap indexing

Let w = 2^H. For 2 ≤ j < 2w set d = floor(log2 j),
x = j - 2^d and k = H-d. Thus x < 2^d, and x*2^k is the
first tip of this subtree. Its site bound is
(x+1)*2^(k+2) ≤ 4w ≤ 256. Its embedding is the run of
subtreeAt load k x followed by the atom embedding. At k=0
this is exactly tipAt load x. At k>0 the children are 2j
and 2j+1, with depth d+1 and offsets 2x and 2x+1.
The projections of its embedding on the two subtree injections
are the child embeddings. The projection on a label pair (a,b)
is the atom merge (k-1) x a b. To prove the projection equations,
erase the transports of the start and size indices of Named by
induction on the equality being transported. Its run type is
independent of both. Then reduce glue, addSite and either on
their corresponding injections. Use the same projection through
numberAt for the two roots, whose offsets are zero and one.

## Structural argument

Use a kit for the remaining k levels, starting at the tip and
applying branch in increasing k, using depth H-k in the table.
Its port type starts at TipPorts, then replaces P by
(P ⊕ P) ⊕ (Label × Label), exactly the recursion for Subtree.
Specializing the height and unrolling at most five levels gives
ownerKit for the side, with numberAt as above. Preserve the child
port types by building the kit together with an identification
of its port type with Subtree, or specialize each layer separately.

For each heap node use the tree built at its projected embedding.
Values outside the used indices may be the left root. At a join
apply the equation for Kit.pair. Its separate and includeBoth
proofs give the two disjointness fields. Its child trees are
the trees of the projected embeddings by the projection equations.
Its comparison compareLow b is sameTag at modulus 2^b by definition.
The rowCap and rowModulus recursions discard precisely d entries
because 2^d ≤ j < 2^(d+1). The decoder is labelDec and its low
bits follow from label_low. Hence JoinAt follows from the equality
of the merge reply and joinValue for this pair. The header has
height H-1-d = k-1 and index j-2^d = x, as required.

At the tip the new capacity follows from Built.fits and the shape.
Use the successful tip equation at offset j-w to get RowModel.tip.
This yields RowModel with no assumption on the success of the two
side trees. The side projections at indices 2 and 3 identify their
evaluations with those in model. Its toLabel is the identity, so
mapping over a successful list keeps it unchanged and mapping over
a failed evaluation keeps failure. Now Good supplies the two
successful evaluations in RowModel.ofRoot. Combining the result
with OwnerEntry.prepare and the bounds from the same seek gives
the stopped execution at the fixed carry.

The external equations in this step are the packet values at
joins and the live values of successful tips. Uniformity of the
entry load over the answer family is a separate execution obligation.
