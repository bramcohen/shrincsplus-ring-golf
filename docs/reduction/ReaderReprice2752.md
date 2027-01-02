# R.13.3 — install the bids after fixing the population

Source measured at bundle E 1aac672a7d in ReaderConcretePopulation2752,
Uniform2752ReaderCharge, Uniform2752NonceJointBids and
ReaderInstalledSuffixBill2752. This is an exact implication. There is
no increase in cost and no extra copies.

Fix a projection P, a ConcretePopulationSpec S for its panels, and η.
Use the following index type I for the row test of #685.

    I = { (b,i) | i ∈ PairGrid (S.P.space (Q−6)), gridTag i = some b }

In particular the prefix, suffix and both halves are retained, including
repetitions of the same observation on different copies. Use the tag b,
gameAt with the fallback also b, gridObs i, need η i and cost
LiveFees.installedFee i with the installed grid data. Run the test on
P.leaf with these inputs.

If a row assignment passes, sufficient_rows supplies a single bid family
A with fitsBids, pays and marks. Form V = projected P.leaf A. Each desk
has its old replies, with the bid at entries es and query y replaced by
A(b,es,y). In particular V.leaf b is bidding P.leaf A b. The fit test
gives Priced at every desk by bid_priced.

## Why this does not change the population

For any fallback and any present b, slots at some b has input quietScan
of the carry of b. That carry has not changed. Slot.selected uses only
the input, and optionsAt uses only the input and failure data. Thus the
game and the observation laws agree by reduction, including across
different fallbacks. The services themselves need not agree.

The only field of ConcretePopulationSpec referring to panels is
freshRowCount. Its right side uses only these laws, so reuse every field
of S on V. The projections defining gridTag, gridObs, installedFee and
the ordinary walk have unchanged data. In particular no equality of
arbitrary games, suffixes or compiled trees is a new premise here.

## From the joint test to the installed fields

Given gridTag i = some b, specialize pays and marks at (b,i). On usable
i the cost reduces to rowFee (r6Row …) (Q−6). This gives h_suffix_fee.
The marked implication gives h_suffix_hit even without using usability.
The original remainingReaderHypotheses_of_spec applies cast_sum_le only
after this rational comparison. For absent tags, require that each fresh
row has a tag and η implies usability. Use usable_tag_of_fresh_some and
η_off_of_usable unchanged. All other fields of ConcreteDirectSpec concern
the unchanged ordinary data and η, so can be supplied before A is fixed.

The implication leaves the row test, the original population, tag
presence, η support and the nonsuffix hypotheses open. In particular
one cannot use an arbitrary old projection for the new suffix bound.
A zero bid on that projection would not eliminate forced padding, as
explained in ReaderC2Count2752.

## Converse for priced replacements

For the same S and η, restrict replacements to desks with Priced quotes.
This check uses physicalCap. No converse for arbitrary guarded targets
is asserted. Then feasibility of the row test is also necessary for the
two suffix comparisons on all present points, with no extra fit premise.

Indeed, take any bid family A with priced quotes on the replaced desks.
Given a key (b, es, q), feed the quote the enlarged history es.map
Gated.pack, the constant false release flags and q. By Desk.quote and
Physical.Data.entry_roundtrip the bid seen is exactly A(b, es, q). Thus
Priced implies fitsBids, including on keys never seen on the grid.
Conversely bid_priced already gives the forward implication. This
round trip uses arbitrary annotated entries, independently of whether
they can arise in one run.

At each (b,i) in I use b as the fallback. The two comparisons on the
new population now give pays and marks for bidding P.leaf A on the old
index type. Usability follows from idle_of_unusable whenever a tag is
present, so the rowFee inequality suffices for installedFee there.
Apply necessary_rows. It preserves the number of ticks at each key,
keeps the target, activates the bid and changes its row to SixBids.row.
This proves the converse with exactly the six permitted rows of #685.

All constants here come from the same source revision. For example the
reason to retain Priced in the converse is visible already at row 7.
In units of 2^(-185) its physicalCap is ceil(2^64 / 135), whereas its
guard uses 2^64 / 135 + 1. Their difference is exactly 106 / 135 in
these units, measured by integer division of 2^64 by 135. Hence guard acceptance alone does not justify
appealing to fitsBids.

## Interface for opportunity fees

For the outer record use an arbitrary PairValues fee and η, together
with the idle equality and every nonsuffix field in
RemainingReaderHypotheses. On I replace installedFee by this fee in
the row test. Everything above through the two rational comparisons
holds verbatim: sufficient_rows is polymorphic in the cost. For the
first comparison apply monotonicity of the rational cast into the
reals and ENNReal.ofReal, followed by cast_sum_le at the actual
suffix ticks. For the second, marked unfolds to the required signal
or suffix hit. Both clean cores use the same reset of otherBad.
All the other fields, including budget at this very fee, are unchanged.

This version does not use the old r6Kind middle or upper classification
or require an estimate of a transfer against a count of successful
hits. It leaves the fee and opportunity estimates to their supplier.
The converse above concerns the rational comparison. No cancellation
of a possibly truncated ENNReal expression is needed.

## Fixed desk, with no pricing assumption

There is also a maximal choice directly on a fixed projection. For
each present grid point take the selected tag b, fallback b, original
gameAt and gridObs. Set the fee to rateSum and η to marked. At absent
points set both to zero (false for η). This satisfies idle, hfee and
hη without any bid constraints. Each suffix tick has nonnegative fee
by ExtPolicy.valid and ActionRate.Valid. Thus castQ commutes with the
finite sum, so hfee holds with equality. The change of fallback is
definitional at present points.

Assume every usable point has a tag, as follows from the fresh-row
condition. Any solution on this projection can be changed to the above
one while retaining every nonsuffix datum other than the fee and η.
Indeed, monotonicity and reflection of ofReal against a nonnegative
right side show the old fee is at most rateSum, even for a negative
old fee. On absent points idle bounds it by zero. Hence budget holds.
On usable points old η implies marked by hη. This suffices for signal.
For so, absence of the new event implies absence of the old event, so
use the original StepsOff with that last premise. Neither so nor signal
ranges over unusable points. All other fields are independent of the
two replacements. The forward construction with fixed values does not
require the tag-presence assumption.

This is a reduction of the outer existence problem for a given desk.
In particular one still needs budget and the event-dependent so and
signal. No pointwise comparison to the old hit-dependent classifier
or coverage by an independently postulated assignment is needed when
working with this choice.
