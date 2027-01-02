# Last packets in the lower-builder reference walk

The lower-builder replay already identifies physical saved
endpoints with the terminal nodes of `BuilderReplay.reference`.
Here we identify each of those terminal nodes with a particular
classified query on the reference walk, without changing the
physical builder's selection or its hash.

Start at a digit's listed `run l tree f d es k X`, with
`k < rounds l` and the usual valid tree, leaf and digit bounds.
Induct on `rounds l - k - 1`, the number of turns after the
current turn. Unfold the first hash. The `Listed.parts` lemmas
give both membership of its query in the complete reference
walk and a listed tail at the actual next node. If the tail
has no turns, this query is the last query, its step is
`rounds l - 1`, and the final node is the projection
`chainNodeOf` of its reply. The class follows from `cls_step`.
Otherwise apply the induction hypothesis to the listed tail.
The head node prepended by `marks.more` does not change the
last node because the tail is nonempty by `marks.starts`.

For a listed `BuilderReplay.block` starting at digit `d`,
apply `blockStep` repeatedly until the requested digit (c).
At the selected digit the first mark list is the actual digit
run, so use the preceding argument. At every earlier digit
the list index (c-d) is positive, and removing its first
mark list leaves index (c-(d+1)) in the actual listed tail.
The continuation uses the exact prior last node.

Finally `leafListed` gives the listed block defining
`BuilderReplay.reference r H l tree f`. For
`c = 18 + (LowerLeaf.layer l) % 2 + j.val`, the chain bounds
follow by cases on the physical layer and `rounds l - 1 =
stop (LowerLeaf.layer l)`. Therefore the terminal node at
that digit is `chainNodeOf ((mixed r H) q)` at a visited
query of the exact canonical endpoint class. The fitted
terminal placement theorem can now identify that query's
reply. To finish the stored-word result, use the existing
`BuilderReplay.leafFacts` and `Builder.sourceResult` to
read the three limbs of this last node at the physical
stored addresses.
