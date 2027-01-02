# R.12 and R.13.3 — stability up to a deep or quarter read

Paper at f490388a8905af3ce8f8badea8637b0502dc5871. All constants and
locations below are exact, measured from ReaderInstalledOrdinary2752,
ReaderGrantClosure2752, Uniform2752CoupledDeepRule, ReaderQuarterShift2752
and Uniform2752NonceOrderedData. Work with the construction in #684,
the coordinate change of #687 and the completed catalog of #688.
The result is for the ordinary service with this particular menu.
In particular it does not assert stability for an arbitrary DirectData.

## Claim

Fix a step i, a side (deep or quarter) and the location μ in #687.
If one member of a group satisfies dqRead i at this side, μ and
operand v, every member does. Compare the reference member with
any other member of the group. The initial tree, tape and labels
Desk.labels agree. Use the same ordered policy as #688 on both.
There is no conditioning on agreement of previous hit indicators.

## Information available at a common history

The ticket sets agree for equal histories by equality on the message
queries in #687. Thus available and grantHide agree everywhere at those
histories. Grants increase when the history grows by cons. To see this,
include each old ticket subtype into the new one by its value and
induct on the grant depth. Transport a ticket witness by this inclusion
(the pos, dir and degree expressions inspect that ticket), retain a
previous grant or apply the induction hypothesis to each premise of
the unary or binary rule. Consequently μ is unavailable at every
reference prefix through the history just before i. This follows from
the selected miss or the selected false availability bit in dqRead.

If the sole input to a unary deep cell is available then its output
location is available. Take the witnessing p and apply the degree
predecessor clause of Grant at the next depth. For a pair with both
inputs available the witnessing positions give the same p by
position_inj. Raise the two grants to the larger depth by the first
clause. The pair clause now applies, since the row is below 45, the
degree equals cap, and Bottom.child and step both take
(2·site + bit) mod 2049. This proof works even though the deep
decoder accepts positions beyond the image of packed. We extract p
from the input grants, never from mere success of the decoder.

## Fixed tests away from the varied word

The ordinary hashes agree off the nonseed deep packets and quarter
packets touched by the two permutations. At each actual zero-vector
quarter packet the ordinary word equals the word at its zero-menu
reference address before undoing the quarter permutation. This follows
from cellSwap_at_Z, also for coincident ends. The reference words
are fixed. All row-zero and low-degree ring words used for the
remaining leaf computation are fixed when outside those packets.
Thus ordinaryVector and the ordered picker table agree by the vector
and earlier-picker calculations of #681–684, using the common starts,
higher outcomes and fixed Direct reads. Hence orderedCache agrees.
This comparison uses corresponding actual packets on the two sides,
not equality of the entire arrays of zero labels.

In particular the visits, active set and recorded predicates agree.
The normalized scan and chain packets agree by #668 with the fixed
classified and Direct cells of #687. The raw release policy has the
same inputs at a common history. The extra quarter examination in
orderedData still refers to actual zeros. We compare that predicate
only where used below. Take the underlying examined predicate fixed
as in the pinned construction.

## Induction through step i

Keep the same continuation and history. A stopped machine stays fixed.
For a signature before i use #688, since μ is unavailable even after
the reference issue. For an ask, equality of the history handles cache
lookup. At a fresh request compare the service rules in order.

* deepAt uses the fixed kind and address only. Seed and missing-input
  cases both return none from deepRule. In the remaining case the
  genuine operands agree since the needed inputs are available and
  therefore different from μ. If the operands match, the output
  location is itself available by the grant argument. Its D value is
  the full word a at this location by #687 and is unchanged. This
  last point needs equality of the full word, not merely its label.
* A Form read sees a common background word. All changed deep
  addresses pass deepAt by ReaderInstalledDecode2752.decode, and
  ring_shape followed by shape_disj excludes every quarter address
  from Form.
* For gateOther, membership in each family is fixed. Use physical
  disjointness to identify the unique decoding family. For quarters
  the packet itself fixes the ring by ring_inj. Both availability
  bits agree. If either is false, QData.ans returns none. Otherwise
  neither child zero is μ. The two labels at locator agree. For
  this packet both permutations therefore have the same partner,
  or both fix it. Indeed tupleCells_inj_pj fixes position, site
  and nonce for any candidate partner and the two zeros at that
  site determine its address. Thus W is fixed. The same argument
  compares each possible witness for quarterExam in orderedData:
  present is fixed by orderedTable, and equality to this packet
  forces the same position and site, with the same two labels.
  Consequently pnonce and Presc agree here.
* For middle cells use the same candidates and grantHide. In paint,
  a matching candidate takes a common low-ring word by separation
  from the quarters, and every other candidate takes zero. For the
  recorded family use no_decode, and for the upper family no_ring
  and the fixed scan and release tests above. With no gate the
  background word is unchanged because every modified address was
  already decoded by deepAt or by the quarter family.

A fallback consults the same suffix word at the common history
length. This completes the induction. At i the same uncached ask
is present. For a deep request kind and the availability bits fix
miss, including its operand. For a quarter request the same two
child locations and bits fix the first unavailable side and the
operand comes from the identical query. There is no need to compare
the answer at i.

This supplies the prefix premise in #687 for the specified menu,
so its group summation bounds D by the indicated live prices.
Realization of the seeded population and completed policy, the
middle and upper estimates, the aggregate inequalities of #686
and Lean transcription remain gaps.
