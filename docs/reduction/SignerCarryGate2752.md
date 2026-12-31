# Carry and offer comparisons within a fresh row

Use the SignLog files at 7861ba0a8, with names abbreviated below.
The paid launch equation A5TopTarget.Entry.topTarget is unchanged in
5f12e83796. These are references to written conditional results. The
physical incidence and cost hypotheses remain those of the signer
census.

## The physical target

At each live cut use the same hash h, place p, salt and digest
throughout the visit. Assume the top-root return, installed entry
and match reports of §§7.2–7.5. Obtain LaunchSupply.of_returned
from UpperStartup. The initial template in the target stages is
the result of launch on h. UpperLaunch.launch_eq preserves it
when just one classified row is replaced. To see why, project the
two tables to common. On a classified address this projection
uses the common default and elsewhere the tables agree.

The following numbers are newCT from Uniform2752ScreenCensus.
The word to compare is at 0x18f0 just before each callback.

| Search | Row number | Input to the reference segment | Physical carry | Exclusive bound |
|---|---:|---|---|---:|
| HT2 | 3 | 0 | HT3 label at d modulo 55304 | 55304 |
| HT1 | 2 | r3 outgoing target | same as input | 55713 |
| HT0 | 1 | r2 outgoing target | same as input | 55563 |
| Owner | 0 | r1 outgoing target | same as input | 54398 |

In CapProjection.rowTarget the initial zero is an argument to the
HT2 launch. The launch itself performs the HT3 descent. By
UpperLaunch.fixed_carry the memory word after this descent is the
label from the canonical launch at the last digit d reduced modulo
55304. The same last digit occurs in the base and chosen places.
A5TopTarget.Entry.topTarget uses savedLabel on the actual paid path
to equate both model words with the installed memory word.
LowerReturnLead.Entry.isolated uses this equality at the launch.
Thus substituting zero as the judge's carry would be unjustified.

For later searches use UpperRecorded.previous_bound on a reached
row. Its HT1 case uses the successful HT2 record and the selected
third digit, and its HT0 case uses the successful HT1 record and
the second digit. OwnerReferenceCarry.ownerReferenceBound uses
the successful HT0 record at the first digit. In each case
recordBoundEvery replays the zero-leaf computation on its recorded
answers and applies the selected path bound. In particular the
reference unranking target is in range even though the leaf
requested for the next stage can differ from the zero leaf.

To identify this target physically, expand A5Returns.AlignedAt
on a passing upper stage. LowerReturnResult.matchModels provides
the base and chosen computations and SameCells at the actual
return. ReturnReports.same_target compares the two child pointers,
the linked cells and their low and high limbs. The two paths then
have the same selected label by IssueCarry.Descent.target. The
actual route ends at the same state as the bounded path because
both run deterministically to the stop. This yields the target
equation used in A5Returns.productOfReturns. For HT1 and HT0 apply
the nontop branch of UpperLaunch.fixed_carry to read back the
installed input. For owner, OwnerPhysicalRows.physicalOwners uses
the r1 output as the finite carry passed to actualReady.

This use of earlier paths is conditional on having entered the
current stage. It exposes only completed upstream replies. On a
shared prefix this argument uses the **new** selected lower digit
at the first differing address. The preceding failed visit need
not have produced the same carry there.

## Matching the judge to the first screened hit

Write c for this finite carry. The offer models in CapOfferModels
fix the carry word, FieldsAt and LivePair at emission. The payload
is the two ordered retained operands. Use CapProjection.packet_projected
to remove the row projection on the offer packet. This makes f x
in the local gate lemmas the actual answer h(query s). Keeping this
equation for each reached x is essential. Equality of offer counts
alone would not suffice.

Let r be Draw.read of this answer interpreted as a natural number.
SignDirectList2752 defines matchOffer by accepting all ranks and
strictHit by accepting the strict ranks. CapGate.tests identifies
the former with r below cutoff and floor(r/newNX) modulo newCT
equal to c. The latter additionally checks Screened on unrank at
r modulo newNX. Uniform2752DrawCount.accept_card and screened_card
now give the two respective probabilities for a new word. In
particular a missed draw does not consume refusal credit.

Start the callback loop with pad zero and sufficient slots for
the promised prefix. At a continuing callback with pad r' < 14
use the following partition of possibilities.

* A miss returns status zero with the same pad.
* A matching but unscreened word increments the pad once. If it
  reaches 14, status four ends the local search. Otherwise it
  returns zero. There is no machine-word wrap since r'+1 ≤ 14.
* A screened hit returns one. On the ordinary prefix the two
  retained lists contain no twins, so the success veto is absent.

These are the cases of CapGate.play, upper and owner with the
status equations of OfferBody.afterAnswer and OwnerBody.after_hash.
For a prefix containing a screened hit before the fourteenth refusal,
lost is false by its recursion. At any earlier step Gate.play leaves
a nonempty suffix and the updated lost assertion. On the upper
path CapWin.winning charges one trace query and either returns the
selection or supplies Again with the slot and pad bounds. On the
owner path OwnerOrdered.Ready.execute and OwnerGate.winning give
the analogous dichotomy. Debit removes exactly one slot including
at the last possible hit. Ordered.run in OwnerFirstPass and
ordered_win in CapWalk iterate the winning case. No induction needs
to assume success on a prefix ending in refusal 14.

For the price, strengthen that induction to retain the ordinal.
Before callback j+1 the j replies were precisely the first j
assigned draw words. The case partition forces a continuation on
each strict miss before the first screened hit when sufficient
credit remains. The next packet therefore uses the next partner
in the ordered list. At the screened hit it takes the selection
branch. Its debit includes that one draw. This proves that the
successful charge on the ordinary prefix uses exactly the first
hit ordinal, even when the last offer exhausted the slots. On
the exceptional event one only needs the hard charge. In
particular the winning lemmas alone do not bound that event.

## What must survive integration

Keep the installed path and source comparison behind the carry
word. At every next emission retain the word, fields, pad, slots
and ordered operand witnesses. The pointwise comparison of the
judge needs these local facts. It does not require the requested
stage to pass for all row replacements. The price argument uses
the assignment on the actual trace in SignerFreshArrays2752,
separately from the failure implications HTReady.loss and
Ordered.loss. The latter assertions cannot be used as equality
of costs.
