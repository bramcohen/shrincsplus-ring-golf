# From installed owner memory to the child rows at 2,752

## Approach

Fix a hash function g and the actual machine state t at the first seek.
Build a tree for this execution with packet type Query, answers g and
values the full 128-bit labels of SignLogOrders2752. Use the two actual
subtrees as the root children. This supplies the model and the two
child equations to sourcePrepared in SignLogCapChildOwnerPrepared2752.
The construction is pointwise in g and t. In particular the cached
half values used to form a tip packet can depend on g. A single model
fixed before varying the answers on a restricted query domain would
require a separate argument. This construction makes no such claim.

## Estimate

The largest tree has 64 tips and 62 internal nonroot nodes. There are
six levels at most. The tag distinguishing two internal nodes uses a
depth field and an offset below 64. The owner field on a tip uses six
bits at most. None of these arguments needs enumeration of payloads,
lists or queries. There is no added machine work.

## Installed inputs and remaining condition

Put H = h.value.toNat, L = h.count = 2^H, h = height p, and
C(j) = (childLayout h).cap j. The layout in SignLogCapChildRowLayout2752
and childCaps give C(2) = C(3) = 12250. The three choices of h give
16 ≤ L ≤ 64. The tip capacities are 616, 274 and 211 respectively.
The position P is t.getMem 4320. Require P.toNat < 2^48. With Source
and Start, sourceControlData in SignLogCapChildInitialPoint2752 gives
FieldsAt t p, hence P.toNat = Keys.pos p < 2^37 by Keys.pos_lt.

For L ≤ j < 2L put o = j − L. For k < C(j) read the two bytes
selectByte t k b at 0xffb400 + 2k + b, for b = 0,1. Compute the two
triples as the first components of halfValue g t o b with those keys.
Form the actual one-block query T(j,k) by mkQuery on tipWords with
position P, owner o and these two triples. These definitions come from
SignLogCapChildLists2752, SignLogCapChildChains2752 and
SignLogCapChildPacket2752. The latter's words_eq and tip_eq are the
links to the cached implementation. The installed table and degrees
come from start.search.ready.parameters. The separate premise Choices
is used for executing the openings.

Require, at each fixed j, injectivity of k ↦ T(j,k) on Fin C(j).
Equivalently one may supply distinct ordered pairs of encoded half
values at distinct indices. Here is why the two shifted fields used
in this equivalence cannot overlap.

The endpoint is the **first** projection in MenuChainSpec2752.walk.
For every 256-bit reply a, SignLogCapChildMark2752.replyMark proves
MarkBound (unpack a). In particular the high word times 2^128 is at
most the full triple, which is below 131 × 2^121 < 2 × 2^128. Thus
the high word is below two. This applies to every absorb. Induct on
the remaining walk length with the invariant that the input triple
has high word below two. At zero the first projection is the input.
At a successor the first projection is the recursive endpoint from
a new absorb, so the same bound holds regardless of the selected
degree. In SignLogCapChildChains2752, chain starts from an absorb
and halfValue is a chain. This proves the bound for both halves.
The mark lemma for the second projection alone would not suffice.

Consequently word 0 as a natural number is exactly
1280 + l.hi.toNat × 2^40 + r.hi.toNat × 2^41. Quotient and remainder
recover the two bits. Words 2 through 5 recover the low and middle
words. Conversely equal ordered pairs give identical queries at the
same position and owner. See endpointHigh and halfHigh in
SignLogCapChildEndpointHigh2752 and the packet equivalence in
SignLogCapChildTipDistinct2752.

Pair injectivity is a condition on the menu and its computed values.
Distinct byte pairs alone do not prove it. Neither Start nor the
range bound Choices supplies this condition. Keep it explicit for
TreeModel.singleTip. Repeated final answers are allowed by this
construction, in which case the successful list may be absent.

## Distinguishing the actual packets

For 2 ≤ j < L write d = floor(log₂ j). Let J(j,x) be mkQuery on
joinWords (joinHeader H d j) P x, with x an ordered pair of full
labels. Use query_word to read each word of either query. Words
2 through 5 are wire x, so wire_injective in SignLogOrders2752 proves
the embedding at fixed j. This holds for all label pairs, including
pairs outside any particular execution.

Word 0 of J is exactly

    1536 + (H − 1 − d) * 2^28 + (j − 2^d) * 2^16.

Indeed 2^d ≤ j < 2^H implies d < H, and j < 64 rules out word
overflow. Its quotient by 2^28 identifies d, and then the offset
identifies j. Its low 16 bits are 1536. Word 0 of T has low 16 bits
1280 since the other terms are shifted by 40 and 41. Word 1 of T is
P.toNat + o * 2^48 as a natural number by the position bound and
o < 64. Thus equality of any two final packets identifies the same
node. Only final packets are used in the regions below. Chain calls
used to compute the two half values are outside this list model.

Use decoded from SignLogCapChildPayload2752 as decoder. Its value is
the low 120 bits of the answer plus a multiple of 2^120. Reducing
modulo 2^120 and then 2^119 proves the lowBits condition. Further
reduction of the low 120 bits modulo rowMod 0 gives label120.
For J the equality to joinValue and for T the equality to tipValue
are definitional with the above bytes, header and position.

## Building the tree

Write D(i) for the binary subtree rooted at i, containing i and closed
under appending either binary digit. A member is at least i. Subtrees
D(2i) and D(2i+1) are disjoint for i ≥ 1. To see this, strip the last
digit from two paths to the same number. If one path has length zero,
the other starts at the other sibling and cannot reach that number
since even one step reaches at least 4i. Otherwise both parents equal
the integer quotient by two. Neither subtree contains i.

Construct each node 2 ≤ j < 2L together with the invariant that every
query in its region is a final packet of a node in D(j). Recursion
decreases 2L − j. Outside this interval one may totalize the array by
any fixed valid node. No demand reads it there.

* At a tip take TreeModel.singleTip with cap C(j), embedding T(j,·)
  and decoder decoded. Its region is the image of this embedding.
  Its newCap is exactly C(j). By the definition of evalPhys, success
  gives the ordered List.ofFn of the decoded packet answers. Lookup
  at a live index gives the required tipValue. No list is reordered.
* At an internal node use the two constructed children. Their regions
  are disjoint by the sibling argument and packet identification.
  Their union misses the range of J(j,·) since neither subtree contains
  j. Use TreeModel.joinNode with sameTag (rowTag h j), new capacity
  C(j), the two children, the embedding J and decoder decoded. Use old
  capacity 9667 at 2 and 3, and any chosen threshold at most C(j)
  deeper down. The latter may be parameterized by taking the minimum
  of the supplied threshold and C(j). This choice affects the success
  predicate and must match any intended external model. Its region is
  the union of the child regions and the image at j, proving the
  invariant. Unfolding this one constructor supplies JoinAt, including
  the packet equation, without assuming success.

Take RootModel with left and right the nodes at 2 and 3, disjoint by
the same argument at 1. Their old and new widths are 9667 and 12250.
Their output decoders are decoded. Use the identity embedding of the
full label, so the two label_mod obligations follow from the reduction
above. Both child evalPhys equations follow by mapping the identity
over each successful list and leaving none unchanged. The preceding
internal and leaf equations give RowModel independently of Good.

Finally apply RowModel.ofRoot with Good for this root. The descent to
successful lists, including their freshness, is already proved in
SignLogCapChildDescend2752. For the whole prepared pass retain Good,
absence of overflow, Choices, carry, context, credit and a bounded
stopped prefix. The callback is supplied by SignLogOwnerHandle2752
after identifying the caller tree by the four place profiles. These
execution conditions remain separate from the packet equations.
