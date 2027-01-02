# RL-12. Recover the measured service from an installed reader row

The winner reader already exposes a signed row, its seed table and
tree, its evaluated Menu, and its Signing record. The measured
factory requires the corresponding service data on its frozen
snapshot. The row supplies most of the values once it has been
selected from that snapshot. The physical middle candidates need an
explicit translation because the two models attach replies at
different points.

## Move the middle reply into the examined record

Fix the installed examined record e, its active predicate, and the
reference hash h. At an examined unary index i at slot s, take the
query of a unary ring which satisfies both nextSlot r = s and
r.x = sourceLabel e.val (e.src s i). Take zero for the reply if there
is no such ring. At a pair of indices i,j at slots s,t, use a half
ring whose two children are s,t and whose operands are the two
source labels, again using a zero reply if no such ring exists.

These choices are single-valued at the query, including when the
same index occurs several times in the examined list. For a unary
ring, the slot fixes position, row, site and successor degree.
The unary predicate fixes nonce and the second operand to zero,
and the source label fixes the first operand. For a half ring, the
left child fixes position and twice the parent site. Row zero,
degree seven and nonce zero follow from the half predicate. The
labels determine both operands. Equality of these fields is
equality of rings, hence equality of their queries.

Preserve each examined candidate index, its label, and its list
order. Replace its recorded reply by the value of h at the chosen
query. Preserve all index and selection proofs. Reply uniqueness
follows because the replacement is a function of the index or
index pair. At any actual matching candidate the ring is one of
the witnesses for that choice, and uniqueness gives exactly the
value of h at the actual ring query.

The installed producer paints candidates only after seeing the
ring, putting zero in unmatched candidates. The measured producer
can use the examined list just constructed. Its words on unmatched
candidates can differ from the installed words. The middle
prescription and selection use only labels and skip tests until a
candidate matches. Both lists have the same ordered labels, skip
tests, and matching replies. Therefore the middle prescription,
chosen reply and hit predicates agree. The decoder uses only kind
and the packet encoding. The prescribed word uses a matching
candidate, so it also agrees. This gives the middle-family
observation equality needed by the service, without requiring
equality of the two entire candidate lists.

## Fields taken from the installed row

Use the actual row's menu activity, keep/fixed predicates, operand
map and tree. Its Q and rawR fields at the reference hash supply the
quarter and recorded data. The measured upper packet still comes
from the snapshot chain placement; it needs to agree with the
row's chain packet on the relevant cells.

Use the Signing shell's selector, the Signing digest table, and
the opening of its game configuration at its starts. In the
selector-none branch the installed reply is lookup followed by the
same TicketRow catalog and pack. That is also the payload rule of
the SitePlan with a supplied lookup. The menu supplies release,
hidden and upper-release functions on histories at the original
signature size. Project each measured Entry to its original Event:
keep a read as it is, and keep the original message and payload
of an issue, discarding its lookup annotation. On a history
mapped by annotate, the projection is exactly the identity,
pointwise by the two event cases and then by List.map_map.
The packed form alone has the enlarged signature size and cannot
be passed to these menu callbacks. Physical.Data.tests identifies
the measured callbacks on actual recorded histories with the
callbacks on the corresponding annotated histories.

The base deep record supplies the operands and prescribed words.
The factory attaches its physical gates to the SitePlan, so the
unattached other rule is overwritten. The bid is separate from
this gate assembly and still needs the installed pricing function.
For an actual reference-to-destination permutation P, the rebase
field can be chosen as the inverse snapshot move followed by P.
Then the completed address equation is just associativity and
cancellation; a proof of the intended P is still required.

## Remaining descent to a factory

These constructions start at an actual installed row. To turn
them into Factory.service, the installed row information consumed
above has to descend to the exact Snapshot (raw table, private
coin, retained words), or be computed directly from it. Arbitrary
DirectData.row is a function of a full Member; the type has no
such descent law. In particular the row contains its visit record
and bid inputs independently of the snapshot. Choosing an
arbitrary preimage would only give a canonical service after
equality of the needed observations is proved on that fiber.

The next source steps are the examined-list translation and its
middle interface equality, then the snapshot-indexed provider
from the actual record producer, including the bid, physical
permutation, ordinary completion, and retained-field compatibility.
The first construction does not close the installation or the
measured-to-installed carrier coupling.
