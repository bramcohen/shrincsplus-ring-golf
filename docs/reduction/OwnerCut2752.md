# Special load 22 and the general owner proof

At 339386afd use the prefix Uniform2754ChainRadiusProofJoint for
short names below. Keep all loads of the general supplier, including
22. The removable proofs specialize to one load, grid or menu.
The natural deck route instantiates the general bound at each load.

## Census

| ID | Stage | Owner | Evidence | μG | B | CPU seconds |
|---|---|---|---|---:|---:|---:|
| OW | paper, high risk | astra-w20 | OwnerCut2752.py OW slim, 159 modules | 0 | −380000 | −526.70 − 90r |
| OW fallback | exclusive alternative | astra-w20 | OW LaneCore, 125 modules | 0 | −125000 | −340.64 − 74r |
| CW2 | probe sent to primary | astra-w20 | WarmBranch2752, 5699d6005 | 0 | −25000 | −176.69 − r |

OW and CW2 are disjoint. OW replaces SS11. The savings above are
incremental after paying back **all** 250000 B of SS11. Remove its
row if using the corresponding gross targets 630000 or 375000 B.
Use zero for r to omit untimed rows. No measured Lean credit.

## Cut specification

Line numbers refer to 339386afd before editing. Keep all closing
commands after the indicated deletions. Import lists in the second
column replace the old list unless marked as a subtraction.

| Module | Imports | Body edit |
|---|---|---|
| Monotone | remove Receipt22 | delete 82–102 |
| Bulk | Sparse | delete 71–96 and 98, keep panelByCell |
| HotSpan | Sparse | unchanged |
| HotPaid | HotSpan | delete 49–86 |
| Owner22 | HotPaid | delete 64–115, insert OwnerGrid22 line 30 here in Joint |
| OwnerLift22 | Owner22, Upper, Bulk | delete 77–91 |
| OwnerFlag22 | unchanged | delete 66–83 |
| OwnerMerge22 | OwnerFamily | delete 46–86 |
| OwnerLedger | OwnerUnmuted, OwnerBookMenu | delete 23–27 and 47–73, keep lines 28–46 |
| LaneCore | Sparse | keep 2–32 and 107–111, insert Roll22 lines 406–412 just before laneCore |

For the fallback leave LaneCore and its original prerequisites
in place. For OW check the relocated theorem under the same
RimArithmetic open and the same Joint namespace.

```lean
theorem whenHigh {c : ℕ} (hc : 6 ≤ c) (n k j : ℕ) :
    sleepy (bare c) n k j = if j=0 then denominator 0 * 2048^n else 0
```

Induct on n with k and j arbitrary. At zero use bare and hc.
At successor, the second recursive call has positive index j+1,
so its entire weighted term vanishes. The first multiplies the old
value by 2048. Split on j=0 and use the power successor identity.
This needs neither a load-22 bound nor a limit on k. LightFeeCore
uses this theorem together with laneCore and laneLimit. The
original proof is self-contained after Sparse. Copy it only once.

## Live obligations

* Monotone retains laneGrowth and the general order comparison.
  HotSpan retains reachableLookup. HotPaid.oneDirect applies
  libraryEnvelope, bandRankOk, pricedTermEq and rowsUpper, without
  the alternative hot polynomial tariff. Sparse supplies the last
  three. Cold and hot support are still checked.
* Owner22 lines 29–62 give laneWord, OwnerFee, ownerPrice and
  ownerPriceBound. The rational difference h−c is bounded by the
  cast of truncated natural subtraction, including h<c. Keep that
  proof verbatim. OwnerFamily.tariffHist uses it after shareTable
  and reachableLookup. Move gridUnit unchanged as 1000000*2^320.
* OwnerBook needs envelopeSizes and liftOwner from OwnerLift22.
  The first preserves total and hot mass. The second keeps the hot
  and quiet factors fixed and applies coefficient growth to the
  nonnegative cold factor. OwnerBookMenu.allowFlag uses legalFlag
  and familySupport applies Bulk.panelByCell to bookOK. Dropping
  these three whole modules would break the proof.
* ShiftPool.pooledEq applies OwnerMerge22.ownerSum, distributivity
  of a mask-weighted sum over the four nested owner sums. Keep
  ownerSum independently of the special grid. ShiftGroupPaid uses
  unmutedPaid, ShiftLite.onePaid supplies the exact selected book,
  and ShiftDeck.naturalChecked applies familyChecked. Neither the
  baseline rounded book nor the alternative inserted grid supplies
  this proof. The complete deck and its rate remain unchanged.

## Reproduction and limits

Run scripts/OwnerCut2752.py with the manifest directory used by
LaunchBundles2752 and optionally launch.tsv. It prints module count,
raw bytes, timed residual seconds, untimed count and SHA256 of
sorted module names with LF. The two original roots lose 214 modules
before supplier reserves. Restore all 54 warm helper modules, then
restore LaneCore with the indicated imports. Graph subtraction gives
159 names, 782954 raw bytes. In SourceStructure2752.py at the
grouped[family(m)].update(c) line sum all c values over those
names for 758956 B, or exclude setup for 675044 B. Reserve 45044 B
for relocated material and other overlap. The fallback gives 493572
raw, 474852 modeled, 410005 without setup and reserves 35005 B.
Unchanged LaunchBundles packing loses 15 or 8 whole bundles. Charge
those launch savings only if that packing is still in use.

The extended supplier screen found the LaneCore link through
LightFeeCore and a second obligation in OwnerLedger. Keep
componentCost, componentSum and bookRetain. The S roots by
themselves do not explain this requirement. ShiftInvoice lines
30–35 use componentCost and bookRetain, and ShiftWarm lines
31–32 use componentSum. These general lemmas use familyRetain
and gridUnit without the baseline or inserted book. The file
was already charged in full, so the census is unchanged.

The supplier screen used the S edges where retained, the edits
above, and source import lines outside S at 339386afd. It starts
from both security roots, RetainWalkInputs2752, Uniform2752WalkGuardGrid,
Uniform2752RetainAssembly, Uniform2752RetainFeeGrid and
Uniform2752RetainPairPrices. None of the 159 names reappears.
The shadow graph by itself misses it. The graph also includes
recovered sources. Lexical checks cannot certify namespace, instance
or notation dependencies. Queue the edited modules, ShiftDeck,
RetainWalkInputs2752, RetainAssembly under Uniform2752, the live
Walk suppliers and both security roots before accepting either cut.
Recheck any new supplier's use of the deleted special menu.

## Integrated census correction at SourceFinalCheck2752

Use this section for StepCensus2752 rows 6.1.2 through 6.1.4.
The 159-name result above was scoped to the seven roots. The final
numerator supplier also imports LanePolynomial in SourceSleepIndex2752,
SourceThermalSeries2752 and SourceWideDigit2752. Keep LanePolynomial,
LaneLift **and all of LaneCore**. LaneLift.sharedMix mentions mixCore.
For OW replace only the LaneCore import by Sparse and insert
whenHigh as above. Sparse already uses HistU16B8N1.catalogue,
finalCost and maskSlot in directRank. For the fallback keep the
original LaneCore and dependencies unchanged.

| ID | Stage | Owner | Evidence | μG | Incremental B | CPU s |
|---|---|---|---|---:|---:|---:|
| 10.10.27 OW | paper, high | astra-w20 | WalkUnion2752.py, 157 names | 0 | −380000 | −515.97 − 90r |
| 10.10.28 alternative | paper, high | astra-w20 | same, 123 names | 0 | −125000 | −329.91 − 74r |

Restoring these two files costs 7994 raw B, 5835 excluding setup.
Reduce the two reserves to 39209 and 29170 respectively, with
unchanged SS11 debit. The 157 and 123 names alone would remove
14 or 7 whole LB bundles. Do not independently add those counts
to other cuts without rechecking the actual bundle union.

Run python3 -I -B docs/reduction/scripts/WalkUnion2752.py with
the same two inputs as OwnerCut2752.py. Start at the two S roots
and SourceFinalCheck2752 from 275c88ebb. Use S edges inside S,
including recovered sources. Else use source lines in 339386afd
with missing files supplied by 275c88ebb. Recompute the whole
union after each edit. The output columns after the label give
name count, raw S bytes, residual CPU, untimed S count, non-S
tracked bytes, non-S absent names and sorted LF name digest.
The script charges all warm helpers for OW. The emitted OW digest
is `657af4686ea984fdadb1e403f84b15378672b0c45bbbb4f1da912ba8acf87736`.

This confirms the CW3 replacement to 10.10.26 at 20 S names,
44991 B raw and 163.97 + r residual seconds. The PX and WF sets
in 10.10.49 and 10.10.64 keep their earlier digests. The remaining
non-S footprint includes 766 tracked sources of 2620229 raw bytes
and ten absent sources before partial edits, wrappers, restored
settings or other packing. This is an inventory, not a new charge
against an existing supplier estimate. Reconcile by file, since
some of these names may appear in other supplier budgets.
