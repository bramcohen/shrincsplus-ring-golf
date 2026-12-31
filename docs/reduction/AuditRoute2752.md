# Declaration audit of the legacy load proofs

At main 339386afd172a8757d2d44c12a1465f0d8a734ff I confirm the
separation in the corrected ReaderLoadCut2752 (080ae0e8d) for the projected S
sources. The two-consumer assertion requires that restriction.
This is a source audit. The final selected modules and suppliers
still need a queued build and axiom check.

## Live spine

In SecurityBands2752, images2752_security_of_bands computes the low
bill and calls images2752_security_of_bills. That proof passes the
reader, low and high bounds and KeygenFloor.hkg to Strong2754P.Narrow
security_images2752_rankStep (Uniform2752FinalPProductRootCostV5N).
The rank instance supplies rootCostV_chosen. Then
security_images2752_rootCostV uses tbounds_of_rootCostV and calls
security_images2752. The latter handles the small range by the keygen
floor and the large range by security_of_leaf and security_2752_targets
with the fields of Reader2752. Targets supplies the three columns to
security_2752_threeLane, which builds columnsD3 for security_2752.
That proof calls witnessed_point2752_36cStoreUAV with the mask law,
the scaled repairRate bill and the coreHeavy bound. Preserve the
generic Load namespace, e.g. unitCap in Columns.meanCol, feeCol.

## Reverse check

For reproducibility search all Lean text with
`git grep -nE 'route21|funded21|fundedOccurrence21' 339386afd -- '*.lean'`.
Exclude comments, longer identifiers and axiom prints. Below file
stems omit Uniform2754Final unless indicated.

| Used declaration | Consumer in S | Other uses outside S |
|---|---|---|
| Policy.route21 (Uniform2754ReplayVerified21:29) | Joined21:46 funded21, Direct21:69 JointServices.fundedOccurrence21 | FitRoute21:70 fit_route21, Flexible21:63 fundedFlexible21, Global21:85 fundedGlobal21, Installed21:96 fundedInstalled21, Kept21:123 JointServices.KeptNet.fundedOccurrence21, Run21:82 fundedRun21, Run21Actual:79 fundedRun21Actual, Uniform2754ReplayVerified14:30 route14 |
| Strong2754.funded21 | Slips21:48 fundedSlips21 | none |
| JointServices.fundedOccurrence21 | Rows21:84 fundedRows21 | Receipts21:100 refers to the distinct KeptNet declaration defined in Kept21:96 |

Following each caller by name in S, fundedRows21 ends there.
fundedSlips21 reaches fundedCalibrated21, fundedNet21,
fundedDispatch21 (then fundedProgram21), fundedPhysicalNet21
(then fundedReviewed21). No further proof uses. Keep shared
declarations such as outside_bound in Rows21.

The remaining entry points matter. Checked sizes and values for
15,16,19,20,21 feed route16 and route19 (terminal) or route20 →
route15 → route21. For 17 and 18, checkedMixed and checkedPrices
feed Ledger.joint and forecast, with flexible also using the
checked constants directly. Their direct descendants half, fallback,
forecastRoom and PairedLowSix.directLedger stop there. protectedHalf
also terminates.

**Correction.** The first audit missed unqualified applications
of flexible. At RaisedLedger:34 and Remaining:36, screenedFits
uses it directly. In particular FinalBudget:39 two_loads uses
ClosedHigh.screenedFits, so the earlier proposed selection fails.
Use the full 124-module and 20-mixed-file selection at 080ae0e8d,
including FinalBudget lines 36–54. The screened paths feed
combinedScreened and its totals, and replayFits and the pooled
proofs in ChainBins and ClosedHigh. The latter lead to pooledMemo
and fundedDetailed, the latter used in Joined21. The Route.funded
case split also uses screenedFits. Rechecking the added theorem
names in S leaves the distinct PairedHighPrice.replayFits and
OrdinaryGapLimits.forecast26 intact. Outside S, ScreenedWide:14
also applies flexible and ReplayWide uses screenedFitsWide.
The table of route21 callers above is unchanged.

The other branch threeOK feeds fourOK then fiveOK
and route20, threePooled then threeThreshold, three_loads, and
Route.funded (also from fourOK). Searching method notation
`route.funded` gives funded_execution, fundedAverage and
postedFundedGame, the last feeding forestBound. All these paths end
inside the proposed cut. Retain Route and the parameterized policy
facts. This reverse argument covers explicit proof references,
subject to the selected sources, including no new supplier using
these results. It gives a conditional zero-price cut. It cannot
exclude implicit elaboration dependencies or certify build time.

## Additional source credit for wrappers

LC at 080ae0e8d counts only the 106 Load modules. Its corrected
selection also removes 18 complete wrappers and ranges in 20 other
files. Run `python3 -I -B docs/reduction/scripts/LoadWrapper2752.py sizes.tsv ReaderLoadCut2752.md SRCcae`
using the selection note at 080ae0e8d. The script expands the two selection lists
and applies the corrected FinalBudget range at cae8a714ff. It skips
Limited, RaisedLedger, Remaining, RetainedLedger and TightLedger for
sizing because the lengths differ from S. They still require the
corresponding edits when assembling the proof. Length agreement on
the other 33 is a proxy. Compare exact declarations after redirects.

The selected lines in these 33 total 60879 B. Excluding blank lines,
comments, import and scope commands, options and axiom reports leaves
45886 B. Sorted module and body digest
139e4ac9b7921015ed0ac569366fc6731a2a1c5dca003d6c91927cd746d93d5b.
Withhold all 543 B from PairedLowSix (row 8). All other modules
lie outside the twenty families and the restricted spacing and
command selections. With another 5343 B reserved for adaptation,
price this at 40000 B saved, 0 μG, 0 s credited, medium integration
risk. This credit is conditional on full LC. Restore it in full
if retaining 17 and 18, or if the selection fails. It may never
be added to a fresh manifest that already excludes these wrappers.

SRCcae is the src directory at cae8a714ff.
