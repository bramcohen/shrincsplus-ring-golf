# Section 3 paper review and source cross-check

Match the independent review by D against the stage 3 identifiers
at 7804c3cce7 in census order. The high group has nine rows. The
medium groups cover positions 1–25, 26–50, 51–75, 76–100 and
101–123 inclusive. The labels 3.3.2.1.2 through 3.3.2.1.6 denote
five rows. Exclude 3.1.1.5.2 and 3.1.1.5.3 from this transfer
because the statements changed. This leaves 9 + 23 + 25 + 25 +
25 + 23 = 130 reviewed implications. Evidence below supplements
the individual citations. The review assumes the named suppliers,
including numerical tables. It does not certify a compiled assembly.

## Installation and support

Use the corrected HeavyBookInstallation2752 and HeavyBookAssembly2752
at 517f5cfcc, now included at 694d149eae. In particular the transport
dispatch uses bramcohen/opus-e1-transport at 1b6c242561.
Uniform2752RetainedTransportCheck.lean lines 68–71 define triplesOk
and state spec_of_triples. Specialization requires the endpoint
case and membership in the checked list. For j below 36 use
membership in List.range 36. Separately, the Python comparison at
33f612f59 was replayed for both front flags. The 324 and 288 uses
give 612 cases with seven fields each. This confirms 4,284 values
and leaves the Lean transport obligation in place.

For the following locations use bramcohen/astra-w20-heavy at
aa5d12e5a. The count for non-first indices is bounded by

    44 × 2 + 9 × (255 + 8) + (510 − 8 + 36) + 4 + 11 × 14 = 3151.

The parenthesis sums the forest bounds for heights one through
eight. Count the large list once per distinct value, choosing one
of its occurrences. Nonnegative lengths let us bound that sum by
the sum over all occurrences. Adding the small lengths uses the
combined bound q+1 once per choice. HeavyFirstMiddle2752 lines
41–43 impose q = i+1 < 46. Hence multiplying the choice count
by 46 suffices. The strict live test converts by Alias29ExternalEvent
line 11 to 2^10 < 2^(4+k.val+t). The least passing exponent is 11.
For an outer visit substitute t+1 as in HeavySiteLive2752.outer.

## Membership and triples

The donor nonnegativity field is in Uniform2752InteriorBandLayout.
Use pickAge in Uniform2752LargeFirstLabels line 12. Book.present
is a predicate in HeavySiteHistory2752 line 36. Its witness for
a given trial is the trial itself under the image construction.
Facts.listed supplies this proof. The grid definition is in
HeavyEqualGrid2752 line 39. Transport the menu, grid and last
premises with move_menu, move_grid and move_last in HeavySlotMenus2752
lines 59, 47 and 51. The rank conclusion uses all_ranked in
HeavySlotRepresentative2752 line 69 given Representative.

For 3.3.2.4.11.3, .4, .5 and .7, HeavySlotTransport2752.md is
the paper argument for moving physical records. It uses site
equality through date 44 and direction equality strictly before
44. The Lean declaration Large.Direct.triple_sub is in
Uniform2752InteriorBandTripleCaps.lean line 22. It takes membership
in triples and gives containment of the donor set in early.
HeavyHeadPickTriple2752.lean line 48 applies it after rewriting
the coordinates. This containment alone does not prove footprint
cardinality. Keep the empty small list and the full triple length
with the enumeration bijection for that count.

## Low-risk group

The same review covers 52 low-risk identifiers at 7804c3cce7.
Row 3.1.1.5.1 already had an independent check, leaving 51 new
entries. The clarified hypothesis of 3.3.2.2.1.4 is the strict
bound from HeavyFirstMiddle above. For 3.2.3.3.6 at 1b6c242561
the nine Uniform2752RetainedTransportRows files give triplesOk at
1, 2, 3, 4, 5, 8, 13, 20 and 33 for List.range 36. After splitting
the endpoint membership, use the corresponding equality and
List.mem_range.mpr on the index bound. Pass the supported flag
from Tables.transport unchanged to spec_of_triples. It excludes
the skipped true-flag cases below four. This table uses the
non-sweep endpoint set, distinct from the sweep ending at 29.

## Revised sweep statements

D checked 3.1.1.5.2 and 3.1.1.5.3 separately at 694d149eae
against [SweepEight2752](SweepEight2752.md). In particular the
predecessor of five in the restricted set is three. The lower
test is omitted at the first endpoint only. The revised statements
pass paper review. No Lean declaration is inferred from that check.
