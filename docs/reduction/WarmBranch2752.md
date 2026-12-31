# Remove the older grouped warm proof from the natural deck route

**CW** proposes a single import edit in Uniform2752LocalFourNatural.
Replace the first line with these two lines, preserving the
LocalFourRetained and LocalFourJoint imports and every declaration.

```lean
import Uniform2754ChainRadiusProofJointShiftDeck
import Uniform2754ChainBandsPosted
```

## Why the bound survives

Keep the W4 route in LeanRemaining2752 at 9b5586cc3. Its
retainOfCommonBudget uses retain_natural, hence actualFour_total.
Removing the entire LocalFourNatural branch would lose this proof.

In the first three bands, posted_le_adjusted_four applies
directPriceFour (LocalFourDirect) to FourDirect (LocalFourRetained).
In all later bands it uses localFour_bill_le (LocalFourMono),
splitLoss (ChainRimLedger) and lossBill (ChainRimLoss). The sum
uses collectBill in OrdinaryHistoryProbePickBandsFinal through
ChainBandsPosted. At the guide, LocalFourJoint.fourCheck_joint
(here LocalFourJoint denotes the file) with sharedReady from
ChainRimWarmMasks supplies the first premise. The second is
naturalChecked from ChainRadiusProofJointShiftDeck. Apply combinedPrice
from ChainRimWarmSweep to the very same table and deck. Thus
four_at_natural_four works without Current or grouped caps.
Monotonicity in the two supplied bounds and localFour26
(LocalFourLedger) retain the exact 123/1000 allowance.
The mentions of posted_le_adjusted and four_at_natural in the
opening comment compare proofs. Neither is invoked. WarmShared
is already imported by LocalFourJoint.

## Accounting and replay

Use the S graph and sizes pinned by SourceStructure2752.py.
Traverse imports from SecurityBands2752 and SecurityClose2752
with and without the edit. The old closure minus the new one
has 61 names, SHA256 of sorted module names each followed by LF
`26a3bb13df54ca4c612b46e686a6bf102cd1abe9f3ee6950d1d9fb7baff77183`.
These are Uniform2752ChainWarmFour and Uniform2754ChainWarmProof
with suffix empty, Invoice, Menu, Rows, Bulk* or Q3* in that
difference. Keep the trace helpers reachable through ShiftDeck.

Sum sizes for 113124 B gross. In SourceStructure2752.py sum
`sum(c.values())` at grouped[family(m)].update(c) over those
names for 104420 B at the 43731904 baseline. Omitting all setup
leaves 52673 B including two recovered blobs. Allow **40000 B**
incremental, reserving 12673 for spacing, names, edges and
other overlap. Reprice on the actual packed text. Zero μG.
No table or numerical hypothesis changes.

On rest8847.tsv from LaunchBundles2752, 59 timed rows save
651.21 CPU s summing max(0,cpu−5.76) plus 2r for the untimed
Bulk and Q3Data. The LaunchBundles candidate loses 44 whole
bundles and one member each of two mixed bundles. Only under
that schedule and without repacking add 253.44 CPU s. Avoid
double counting when replacing the launch model. No measured
build credit yet.

Risk is medium. Text screening against cae8a714ff and S blobs
covers 59 of the removed sources and 11 downstream files.
Generic hits include the History2754.Witness namespace, ledger
charge, b.bound, Keygen.Local and local tail and total. Two
recovered sources and implicit Lean dependencies need the queue
probe. Check the edited file and downstream suppliers including
RetainAssembly. Recheck closure if selecting the separate
WarmDirect2752 or ChainRadiusProofJointShiftLightBulk routes,
which import Rows or Bulk pieces independently. Keep the older
files available outside the selected submission.

## CW2 for the actual terminal supplier

Correction at main 339386afd. The S count above is valid for
the two roots alone. WalkTerminalCaps2752 uses paidThree at q=3.
RetainWalkInputs2752 therefore needs ShiftLightBulk, whose
threeGroupLe uses upperCellBound, frontMenu and backMenu from the
three imports BulkCell, BulkFronts and BulkRears under
Uniform2754ChainWarmProof. Restore the closure of those imports
before counting. This returns 38 modules. In particular the 33
F and G leaf certificates remain necessary on that route.

Use the same LocalFourNatural edit. Drop only Uniform2752ChainWarmFour
and Uniform2754ChainWarmProof with suffix empty, BulkTail, Invoice,
Rows or Q3*. Q3Data was already absent on main. This drops 23 S
names, 22 tracked sources and lake entries, 59019 raw bytes,
54914 modeled and 35601 excluding setup. Credit **25000 B**,
0 μG and 176.69 residual CPU seconds plus r for Q3Data. Under
unchanged LB packing only, add 12 whole bundles or 69.12 seconds.
This replaces CW in the integrated model. Check RetainWalkInputs2752
in addition to the S and Retain roots. The independent WarmDirect2752
alternative still needs Rows. Keep outside the selected closure.
