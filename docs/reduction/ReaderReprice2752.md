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
