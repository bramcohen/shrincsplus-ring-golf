# Compare completed catalogue packets with a physical signing prefix

Fix the builder observation and the installed lower-stage inputs it
produces. Start the comparison at the resulting fixed search state.
Distinguish the ordinal answer array, indexed by record rank, from a
hash table, indexed by packets. A join's packet at a given rank
depends on the child labels. Changing a word at one rank in a hash
table independently of the packets would therefore be unjustified.

## Complete the packets in dependency order

Given an array on the **installed** site set, define a list of packet
and answer pairs. At a tip, the first packet is fixed by the inputs,
frame and rank. In a two-hash tip, form the second packet using the
first-slot word, and decode the final label from the second-slot
word. Next, at each join take the two completed child lists in
alternating discovery order, and use the operand pair at the output
ordinal to form the join packet. Match that packet to the word in the
join output slot and decode its label. At the root, bind the priced
offer words to the root packets in the same order.

This construction requires enough matches for every rank for which
it emits a join packet. It can stop at the count of available
matches, provided the resulting lists meet the catalogue's actual
minimum sizes. Installed HT0 and the priced HT0 have different
widths, so an installed completion also needs words for any extra
installed ranks that the construction uses. The old prefixes are
the projection used for the price.

A sufficient condition for this completed packet list to define a
function is packet distinctness. More generally it suffices that
equal packets in the list have equal words. For joins and the root,
the two child lists must be duplicate free to infer distinct
operands from distinct discovery positions. For tips, the rank
header separates positions within either packet kind, and the packet
tags separate the kinds. The remaining address comparison separates
frames and distinguishes root offers from data calls. The abstract
upper packet injectivity theorem is another route once the
constructed atoms have been identified.

Define the completed hash to return the assigned word for a packet
present in this list and the original hash otherwise. The agreement
condition makes the result independent of which occurrence of a
packet is used. This construction puts no constraint on original
hash values at unconsumed packets.

## Agreement along the physical tape

For a physical call, suppose the decoded rank agrees with the
completed rank and the completed packet at that rank is the physical
packet. On a first read the ordinal exchange identifies that rank's
word with the physical answer. On a reread, use the same packet's
earliest occurrence and its previously established agreement. For
a physical packet outside the completion, the completed hash agrees
by definition. A fixed builder packet that must retain its value
can use the latter argument once its disjointness has been proved.

The rank and packet identities must be maintained in execution
order. At a tip, identify the first packet by its header and use
agreement at that earlier packet when forming the second. At an
internal frame, maintain that its realized list is a prefix of its
completed list. With the cursor's remaining partner order, the next
emitted operands are the operands at the next completed rank. The
frame/operand packet identity then gives agreement for that call and
extends the prefix after a successful insertion. At the root use the
same ordered-discovery invariant. A refused insertion does not
extend a realized list. Its answer still needs a defined site if the
coupling covers that read.

At any fixed raw fuel, agreement on every packet in the actual call
list transfers both the call list and the entire evaluated result,
including the compression count and unfinished endpoint. This
follows by induction on the oracle computation. At a query bind,
the first packet is identical and the answers agree, so the two
runs select the same continuation. For a `TimedCalls` witness,
specialize its decomposition to zero residual fuel and apply this
argument at the witness's fuel. The comparison does not require
agreement after the endpoint.

This gives the replay transfer once the inductive rank and packet
identities are proved. It does not infer compatibility of all
completed packets from the ordinal exchange, whose value equality
only covers consumed sites.

## Fixed inverse for root offer packets

`completedOfferPacket_injective l p` identifies the key of any
completed root offer packet. Define an option-valued inverse on
queries: choose a key whose completed packet equals the query if
one exists, and return `none` otherwise. Injectivity makes the
choice equal to every matching key; a returned key really emits
that query, and two queries with the same returned key are equal.
This supplies a static packet-to-key map for root offers, separate
from the nondraw `RootModel.packetSlot` inverse. The actual callback
must still be shown to emit `completedOfferPacket l p x`, and the
key must still be identified with the ordinal position in the
priced offer list. Those are unit-5 gaps. No timing or size figure
is claimed in this inverse argument.

The data and offer inverses can share one static site type. Use
`Fin U.T ⊕ Index`: try the installed nondraw `upperPacketSlot` first,
then the root `offerPacketIndex`. For a completed offer packet, the
nondraw inverse must be `none`: a `some` result would give an atom
whose `Atom.query` equals the offer packet, contradicting
`upperAtom_ne_completedOffer`. Thus every completed offer packet
decodes to its offer key. Two queries decoding to the same left
slot are equal by `upperPacketSlot_unique`; two on the right are
equal by `offerPacketIndex_unique`; left and right constructors
cannot be equal. This gives packet-to-site uniqueness across both
families without a probabilistic premise. Native packet membership
and the offer key's ordinal rank remain open.

For the combined first-read decoder, retain one exact physical
classification premise: each next unread packet is either the
encoded `UpperModel.model.ask` of some completed nondraw slot or
`completedOfferPacket` at some key. The two `installedPacketSite_*_at`
lemmas supply the site in those cases. Finite call coverage and
reached-table agreement supply the unread coordinate, and
`installedPacketSite_unique` gives freshness. Thus the generic
`physicalSiteDecode_of_static` closes the logical trace once that
physical classification is proved. Builder or refused packets that
fit neither branch are still a named gap; no such classification is
asserted here.

## Native root-offer packet equality

The physical offer query is `UpperOffer.query (parent l) state`, whose
eight-word layout is measured by inspection of the exact `words`
definition in `SignUpperOfferHash`: word 0 is the leaf
memory word shifted by 12 and combined with tag `4 + 256 *
(parent l).idx`; word 1 is the position memory word shifted by the
tree's `shift`; words 2 through 5 are the two 128-bit child values
read through registers `x17` and `x18`; words 6 and 7 are zero.
The completed query is `completedOfferPacket l p x` with header
`rowIndex l`, `digit p (rowIndex l)`, `upperDigits p (rowIndex l)`,
and four limbs `payload x`. The definition of `rowIndex` identifies
its value with `(parent l).idx`.

The exact remaining comparisons are the leaf memory value with
`digit p (rowIndex l)`, the shifted position with `upperDigits p
(rowIndex l)`, and the four native child memory words with `payload
x`. The `2^52` bound is measured by inspection of `digit_bound`;
it puts the leaf below the no-overflow threshold, so its shift
does not overflow 64 bits; its low 12 bits do not overlap the tag.
`RootHit.occupied_ordered_ranks` identifies the child pointers as
`recAddr l 2 li` and `recAddr l 3 ri`. `RootChildValues.tags` and the
realized heap then have to identify the corresponding two labels
with the four words. Choosing `x := Orders.pack (leftLabel,
rightLabel)` gives those limbs by `payload_pack`. This is the
packet identity that should feed the root-offer branch of the
native site decoder. The reached-stage `Place` alignment and these
memory equalities are still open physical obligations; distinctness
of offers alone does not imply them. No run-time or probability
estimate is asserted by this decomposition.

There is a shorter existence route when only a packet site is needed.
Apply the inverse `payload.symm` to the physical words 2 through 5
to obtain an `Index`. The equivalence law makes `payload` of that
index exactly those four words. Thus the physical offer query equals
`completedOfferPacket` at this index as soon as header words 0 and 1
agree with the completed header. This removes the child-value
comparison from packet *existence*. It does not identify that index
with the ordered offer rank, which the price and answer coupling still
require. The physical header state and rank identity remain gaps.

The installed `OfferWire.FieldsAt` already implies both header
equalities: `OfferWire.tag` handles the leaf shift and tag, while
`OfferWire.shifted` handles the position word. Hence a reachable
physical offer state with `FieldsAt state p` emits some
`completedOfferPacket l p x` with no child-value premise. The existing
`OfferWire.lower_at` gives a stronger equality when `Limbs state
(leftLabel,rightLabel)` is known, but the static site decoder only
needs existence. Establishing `FieldsAt` at each reached first read,
and relating the recovered index to the priced ordinal rank, remain
the physical gaps.

For the priced A5 tape, a stronger existing proof is present inside
`Entry.catalogue_reads_root`. Its `Entry` supplies the decoded
request fields, `Preserved` transfers them to a root hit, and
`root_limbs` identifies the two physical child records. Before
applying `congrArg h`, `OfferWire.lower_at` gives the exact query
equality with the key `Orders.pack (rootPair H j)`. Export that
pre-hash equality as a separate lemma. `RootHit.partner` supplies
the tagged record pointer and its saved cursor; `tagged_mem`
therefore supplies the rank `j` and the cursor link. Every retained
offer whose frame is preserved from the same `Entry` then has a
`completedOfferPacket` witness. This reaches packet *existence* for
that tape without assuming a `FieldsAt` predicate separately. It
still does not show which abstract priced order position the key
occupies, or cover builder/refused and other stage reads.

## Ordered priced-offer packets on the common prefix

`Walk.emit` closes the remaining key position for a priced root
round. Begin with `Walk l M ⟨H,.seek,L₀⟩ (x::xs)` and a
`NativeOfferRound` from `H`. The existing `detPhases.reach` argument
in `predicted_round` advances that same `Walk` invariant through the
round's native seek. At its stopped state, `Walk.emit` gives a root
record rank `j`, the cursor link, a tail `Walk` at the offered heap,
and the exact equality `x = pack (rootPair offeredHeap j)`.
The exported `Entry.completed_offer_packet` lemma with that rank and
the preserved entry frame gives `round.offer.packet =
completedOfferPacket l p x`.

Induct on `NativeOfferTape`, carrying the current `Walk` and the
remaining abstract key list. The `miss` case has no offers. In the
`final` and `more` cases, an empty key list gives two empty taken
prefixes. For a nonempty list, use the round equality above, then
recurse on the offered heap and tail keys for `more`. This proves
equality of the physical offer-packet list taken to the key-list
length and the completed packet list taken to the offer-list length.
The initial `Walk` follows from `walk_zero_seek` when the key list
is a prefix of the installed catalogue's root order. This is an
exact list equality, not merely equality of hash answers. It does
not assert that either list is long enough to cover the other, or
assign sites to builder and refused asks. No numerical estimate is
made in this argument.
