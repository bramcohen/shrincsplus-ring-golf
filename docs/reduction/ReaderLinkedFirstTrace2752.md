# Canonical first packets throughout a successful paid trace

For a raw query q define FirstHeader to mean that word zero has
byte zero equal to 0 and bits 8–11 equal to 1. Define FirstPackets
at p, l, I on a query list to say that each member with this
header is the exact Atom.first query for some leaf and nonce,
using load I, layerNumber l and p. This is a property of the
whole query, not just of its first two words.

## Trace invariant

Fix Loaded l I p. At a physical tip use the existing
TipAt.of_case and Upper.first_query. The latter supplies the
exact canonical packet at the current logical leaf and nonce.
If the layer makes a second call, extraLowPaid gives its low
header with kind 9, so it cannot satisfy FirstHeader. At a
matched-pair phase the header computation used in phasePaid
gives kind 2, also excluded. All other phases emit no queries.
Thus the invariant holds for every individual phase's query list.

Use the same primitive taggedStep as in trailPaid. The initial
list is empty and appending two lists satisfying FirstPackets
preserves it. With I and Loaded fixed, induct on all logical
phases up to the stopped root, using the existing early-stop
premise. This includes interrupted lists and examined tips later
discarded, because the property is on emitted queries.

At a callback the existing entry_callbackPaid word-zero equation
is digit * 4096 + 4 + 256 * layer. Its low byte is 4. Before an
offer, retain the condition that each callback respecting the
entry frame lacks FirstHeader. After a nonterminal offer,
Preserved composes that condition with the frame of the
continued search. Apply the same recursive continuation as
togetherPaid and append its invariant. Keep the original
togetherPaid result as a projection for its existing callers.
The stronger result gives FirstPackets if supplied with Loaded
and the callback condition, leaving the general entry interface
usable without either input.

## Return to the exact selected cylinder

A witness of paidHit has startsPaid, the complete physical
query list qs and its recorded partial map seenMap. Reconstruct
the same logical search call from its witness at the tagged I
and recorded place p. The actual entry may have another place
x.p, but their row addresses agree by startsPaid. Rewrite
entry_callbackPaid's row address to p using
judgeIndex_eq_rowIndex. Loaded is tagged_loaded at p. The
callback condition follows from the exact word-zero equation
above using the entry frame and each subsequent frame.

Run the stronger togetherPaid at the same hash. The existing
replayed_hit compares it with the witness's successful run on
this identical hash. It gives equality of their entire query
lists. Hence every present seenMap coordinate with FirstHeader
is the exact canonical first packet, with the same fixed triple.
The classifier's first class implies FirstHeader by unfolding
the two classifier decisions. Its leaf and nonce fields can
then be read directly from Atom.word. Therefore the membership
test used by paidLeafFirst captures these examined records,
including discarded examinations, without searching any new
trace or selecting a new block.
