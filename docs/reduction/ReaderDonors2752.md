# What unassigned Product donors can add to profile coverage

W21.86 uses WholeSpan2752 at 3c1ff281c and WholeBatch2752 at
1ff9d29b20. This is a ceiling on new assignments under the
W21.85 model. It assigns no new profile and earns no credit.

## Partition

Use retained ProductTimes rows. Contract and Guard have taken
every numbered Step and CellDefs charge under their transfer
assumptions. The model assigns 1974.12 seconds across the
numbered residual rows in proportion to their original CPU.
The remaining 33 CellData rows have weight

    1974.12 · 327.72 / 1914.59 = 337.909739 to six places.

Exclude the already assigned six FullLowShape donors and keep
the failed E placeholder separate. C has no successful charge.
The shared allocation exactly reproduces its original times.
The other successful Product weights are

| Class | Members | CPU s |
|---|---:|---:|
| ScalarCells A,B,D | 3 | 4596.26 |
| GBankQ | 59 | 662.39 |
| FullLowDefs | 1 | 96.28 |
| Remaining shared | 6 | 71.38 |

The last six are ScalarV2, RouteV2, RootV2, EBank, FullLowBuild
and FullLowV2. The recorded maximum process peaks for A,B,D
are 15502065664, 15498100736 and 16982622208 bytes. All exceed
the 10 GB screen on their own. Do not assume these figures
transfer to their split replacements or give a replacement
an automatic share of its parent's weight.

## Consequences for the optional half target

Even allowing all non-scalar residual Product assignments,
the new weight is at most 1167.959739 seconds. This is just
22.940816 over the W21.85 wide requirement of 1145.018923
and 52.059184 short of the wide-plus-shift requirement of
1220.018923. If FullLowDefs is excluded because of the new
generator or the split, even the former misses by 73.339184.
Keeping only GBankQ and CellData gives 1000.299739. These
bounds follow by summing all remaining nonnegative weights,
so they also hold for subsets selected using different peak
screens. They count even the GBankQ7 and Q8 donors pending
reconciliation with the retained 33-cell route.

For the two widest cases prioritize a new group with its own
evidence outside these small Product classes if pursuing half
coverage. Examples are a priced implementation under an
unassigned section-six term or a measured scalar replacement.
The original timing of A alone exceeds either threshold, but
selecting A directly fails the stated screen. More profiles
of the four classes already covered can refine the fitted
ratios without solving this weight constraint.

Run python3 -I -B docs/reduction/scripts/ReaderDonors2752.py
with ProductTimes.tsv and the frozen PEAK of WholePressure2752
as positional arguments. The script checks both input digests.
Output SHA-256 with LF
8a3a311cad5438debdcc93db92b0237b8a59bb24519a837feddf47d194749043.
