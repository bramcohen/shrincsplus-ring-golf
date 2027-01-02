# Source of the fixed linked-leaf records

ReaderLinkPolicy2752 requires an examined first query at a given
layer, tree, leaf and nonce, and the selected terminal node at that
leaf. These are records of the successful upper cylinder, made
before the service tape. A public replay or an issued signature can
identify an occurrence of a record later. It cannot supply the
fixed record itself, and does not include discarded examinations.

## Select the record on the paid member's ordinary table

For the installed member u use y(q) = (MemberTab.tab u q).toFin
on the installed domain. Use C = paidBase at the same signing input
and bank. For layer 2 the tree number t determines d : Fin 412;
for layer 1 division by 512 and its remainder give the two fields
of s : Tail. The inverse is s.1 + 512 * s.2. Outside these tree
ranges, or on the other layers, this double-leaf record is absent.

Apply the exact `top` or `suffix` Step.tag to y at the indicated
tree. Its output is absent for a disabled tree; otherwise it
contains the incoming triple t and carry c. Apply the corresponding
`(C.ht2 d).successes t c` or `(C.ht1 s).successes t c` cylinder to
the block restriction of y. Use both components of its one matching
witness (r,o), retaining the partial examined word map r as well
as the opposite-tip vector o. There is at most one such pair:
every conflicting overlap in the hypotheses of Cylinders.common
would contradict that both records match y at that coordinate.
Use none if no successful witness matches y. This omits a target
for a frozen or disabled block.

Define an exact option for the record itself by choosing a witness
when one exists. Its Some equation is equivalent to success and
matching against y. Its result carries the fixed incoming triple
along with r and o for the two projections below.

## The first and terminal projections

The canonical first packet for a valid leaf j and nonce n is
`Atom.first j n` queried at the actual `load (taggedInputs k p t)`,
layer k and the tree place p. These are p = (0,0,0,d) for HT2 and
p = (0,0,s) for HT1. This formula includes the triple's three high
bits and its full packet body. Return this exact query iff it occurs
in r, testing whether some local coordinate has this complete query
and a present word. Out-of-range coordinates return none. Reading
its word from W = ordinaryHash u gives the recorded response because
r matches the block restriction of y. This approach requires no
choice between packet bodies at one four-coordinate key.

For the terminal projection use `BitVec.ofNat 129 (o j).val` at
each valid leaf, including leading zero. The paid cylinder's
showsOpp property identifies o with Lower.label at the selected
path. The corresponding LeafAnswer.node has value below 2^128 by
LeafAnswer.bound and node_nat. Hence its low 128-bit value suffices
to identify the entire 129-bit value once the selected tip equality
is available. There is no terminal target when the cylinder is absent.

## Physical identification still needed

Carry the actual first-query equation alongside heapPaid through
the paid trace. The tip phase gives the canonical Atom.first packet
by SignLogUpperQueries.first_query on its actual TipAt and fixed
loaded I. The again, merge and callback offer phases have distinct
classifiers, so introduce no first queries. The trail induction
and callback continuation compose this invariant by list append.
Use the same fixed I throughout, including repeated visits to a
partially filled tip. Then every examined first at those coordinates
equals the canonical query, so the option above covers all examined
nonces, including discarded ones.

The paid cylinder's success includes the same fixed triple and
local query list. To use it for a selected physical trial, identify
its matched r and o via Cylinders.common against the actual
retained run, using the installed keeps agreement on the block.
The first-query side proof and the selected physical node bridge
from the retained tip readout are still separate obligations.
Until they are proved, the derived records are concrete projections
of the successful cylinder, not a replacement for the installed
machine's link coverage premise.
