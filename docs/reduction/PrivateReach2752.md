# Main reach and the planned S replacements

At 1c37db3f2 the root still uses the old M1 supplier.
**The 74,664,543 B forecast does not include the four private
profile literals at 52,885,498 B.** It assumes the small profiles
and the width replay are wired. The checked-in main imports do
not perform that replacement. The forecast is conditional on a
different source graph and cannot establish the current root size.

## Current main

The December 31 06:18 snapshot follows images2752_security_of_bands
and images2752_security_of_bills. After the declaration pass the
reported public and private sizes are 30165316 and 130585675 B.
After layout they are 28313352 B in 5922 modules and 130499053 B
in 342 modules, hence **158812405 B**, or 125257973 B above
33554432 before any new work. This is a reach estimate. The root
and LowBalance references include older index data. The private
tree includes 19507798 B classified by the pass under modules
without exact index data. Check the actual integrated closure again.

| Private family | Live modules | Layout B | S names in corresponding group | S source B |
|---|---:|---:|---:|---:|
| PairedLowProfile | 4 | 52885498 | 14 | 594487 |
| PairedLowRun → PairedLowWidthRun | 198 | 41548308 | 220 | 794900 |
| PairedHighQ | 38 | 19158512 | 290 | 208574 |
| ChainCompactStore including Root | 11 | 11594716 | 0 | 0 |
| ChainCompactRows | 6 | 2422960 | 0 | 0 |
| Other private modules | 85 | 2889059 | see residual table | — |

The right columns are family counts, excluding shared dependencies
and replacement callers outside each family. They are not net
savings. Only 15 of the 342 private module names occur unchanged
as names in S, accounting for 53007953 private layout B versus
739715 planned source B. Even those names can denote different
implementations. Adding 130499053 to the forecast double counts
replaced obligations. Subtracting the four large literals from
the forecast would also be wrong.

## M1 still reaches replay

SecurityBands2752 imports LowBalance2752. Its bands theorem
calls images2752_low_bill_of_bands, which applies hM1_of_balance.
Uniform2752LocalFourHM1Fold uses m1_le_10375_balance and
paired_candidate. Uniform2752M1 at line 73 applies
Uniform2754.PairedLow.primaryLowClosed. PairedLowComplete
applies payRaised to verified, dispatching q=7 through 28 to
replay7 through replay28. This includes both old paths to the
private wide tables. No alternative M1 inequality is assumed.

S keeps that theorem boundary and replaces its suppliers.
Use bramcohen/astra-w23-shrink at 315d20a4c. For each profile
use the same suffix followed by Closed2752, and its ClosedProfile
namespace consistently through the checks. The size ledger uses
the unsuffixed key. Do not import competing old definitions.

| Suffix | Private layout B | Closed source B |
|---|---:|---:|
| 17B7 | 7257169 | 60109 |
| 17B9 | 7258722 | 60269 |
| 28B7 | 19170489 | 233271 |
| 28B9 | 19199118 | 233662 |

The four replacements total 587311 B. Both low and wide are
functions of capital and slab on registered at 16 and the
given block. The high suffix keeps the witnesses and comparison
proofs. Use the 17 checks for the prefix and exactData_extend
for the three high slices at 28. Keep the b=8,10 conversions.
See Shrink2752 at that revision and ReaderProfileAudit2752 at
13af7017e for the accounting issue. The additional ten profile
modules are high slices and checks.

For the rest use scripts/ShrinkRunWidth2752.py on the generated
mask chain. The 220-file manifest before namespace adjustment is
449500a52ccddd5f60100049ba70fdb640c768549893cd0ca895c437acf79556.
Only the pilot subset is present in the shrink source tree.
Use ShrinkMaskCut, Tests, Digit and Columns with suffix 2752.
Expose the final replay theorems in PairedLow by removing
.WidthReplay from both namespace commands in each Done module.
The 22 pairs of edits remove 528 B from 795428. For example
WidthRun28DoneClosed2752 exports replay28 : ReplayBound 28
using its result, schedule, below and three price comparisons.
Its B3 predecessor uses ClosedProfile28B7.data in trimStage.
The new definitions and proofs must travel together.

Redirect all 38 outside imports of PairedLowRunQDone to
PairedLowWidthRunQDoneClosed2752. The Uniform2754 callers are
Limited (6), PairedLowComplete (22), RaisedLedger (1),
Remaining (5), RetainedLedger (3) and TightLedger (1).
The frozen S graph reaches all 220 replacements from
SecurityBands2752. Its shortest module path to 28B7 goes
through WidthRun18Done and WidthRun18B2. The graph does
not certify any of the rewrites. Require the 22 ReplayBound
checks, verified, primaryLowClosed, both security roots and
a fresh declaration pass before taking the replacement as built.

## Other large groups

At 6263f64d0 on bramcohen/astra-w23-product inspect
ProductScalarStore2752 and the three changed callers
Uniform2752FinalPProductAssemblyStoreB, AssemblyStoreC with
the same prefix, and Uniform2752FinalPTopPoint36StoreLP.
They use the aligned scalar cell and its three bounds. Take
the caller edits too, since changes include qualified references.
The 2450 B supplier depends on the existing scalar proof.
Check that the fourth old importer TopPoint36Store stays out
of the final closure. In S neither Store nor Rows numbered
modules survive. This is conditional on the scalar memory
repair and proof connection.

At 315d20a4c the high sheets use ChainCompactHighQ30, Q34 and
Q44 with suffix Packed2752. They generate stages by buildFast
from terminal and preceding outputs. The corresponding DataPacked
readers project those words. Count the generators and verification
path as well as the 290 PairedHighQ files. Check peak memory
and all stage equalities in the integrated graph. The other
2889059 B are classified below.

## Replay

Run scripts/PrivateReach2752.py with python3 -I -B and a directory
containing the frozen graph.tsv and sizes.tsv of WholeEntries2752.
Supply closure_full_xsrc.txt as xsrc, stats_dead_src.tsv as sd,
stats_dead_xsrc.tsv as xd and dead3.json as dead3-0618.json.
The script pins the first six inputs. Use the final indentation column
for layout and the second field of each sizes row for S. This
is a comparison of two dependency graphs. It does not apply
the historical public discount to private replacements again.

## Crosswalk of the remaining 85 private modules

For this part add dead3_imports.tsv as di and the S redirect
ledger redirects.tsv. The script pins both. The table groups
every remaining private name by the first identifiable change.
All listed replacement targets occur on the S path from
SecurityBands2752.

| Correspondence | Old modules | Layout B | Target names | Target source B |
|---|---:|---:|---:|---:|
| Identical module key | 11 | 122455 | 11 | 152404 |
| Direct redirect in ledger | 67 | 2407520 | 67 | 369170 |
| Pool42 and Pool52 front and back | 4 | 71750 | 2 | 2378 |
| PairedLowQ6M3 | 1 | 180531 | 2 | 2090 |
| ChainDetailedMean and ChainDetailedData | 2 | 106803 | 0 | 0 |

For the four pool halves the immediate importers switch to
Quad42 and Quad52. The two Q6M3 importers Half and M6 switch
to S3 and S6. S6 is already a direct redirect. The two detailed
inputs have only MeanMatch and Match as respective importers in
the old snapshot. Neither is in S. Keep these omissions
conditional on the scalar and other caller edits. The 67 direct
redirects include SmallPlane to SmallBuilt, SmallQ to SmallV,
SmallBase to SmallSeed and the generated high paths.

The union of corresponding names in the five rows is 81 modules
and 525529 B, counting S6 once. This is **not** a net cut.
The separate S origin ledger still has 56 recovered sources
totaling 653116 B. Only ten of those keys overlap the old live
private names, for 149776 planned B. The other 46 contribute
503340 B on the planned side. A source-only comparison restricted
to the old private names would miss those. This resolves the
inventory correspondence, leaving the actual builds and
declaration checks open.
