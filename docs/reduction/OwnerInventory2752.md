# Which owner modules are still charged?

**239 of the 332 are in the plan, at 618,613 B in Programs.**
Do not subtract 1,182,990 from the gap. The 1,698,526 B gap at
72370ae4d uses the frozen RoleComparison inventory with explicit
substitutions. That inventory has its own roots, including planned
clients outside main. The later loss, timing and Walk substitutions
do not remove any of these 239 modules.

The landing at d92a4a6c3 adds 1,015 Lean modules. Count imports
from every Lean header in that tree. Both sets of eight roots below
include SecurityBands2752 and Uniform2752SecurityInputs in addition.
The 332 result uses the **union of 18 roots**.

| Roots | Local reach | Outside among additions | Outside raw B | Still charged | Allocation B before import edits |
|---|---:|---:|---:|---:|---:|
| Landing only plus security | 9,571 | 873 | 3,144,106 | 765 | 1,939,321 |
| Preview only plus security | 10,176 | 383 | 1,376,930 | 287 | 746,391 |
| Both plus security | 10,401 | 332 | 1,182,990 | 239 | 618,613 |
| Of those, no importer anywhere on main | | 56 | 210,668 | 16 | 83,111 |

Of the 332, 88 are absent from the initial allocation (289,497 raw).
Five more (12,139 raw, 8,471 allocated) were removed under
[interior signer imports](SignerInterior2752.md). These are
SignLogCapRetain2752, SignLogHeapRootMatchCost2752,
SignLogOwnerTableStep2752, SignLogRingPaidSearch2752 and
SignLogRingSearch2752. The 239 charged rows have 881,354 raw B.
The two import edits add two bytes in SignLogCapRowBoot2752 and
save two in SignLogRingTwinSearch2752. Only the former belongs
to the no-importer subset, bringing its charge to **83,113 B**.

## Why an unimported file can carry a charge

Here are all 16, eliding SignLog and the final 2752 except in the
last witness. The right column gives a direct edge on a shortest
path from a frozen root. Two are themselves roots.

| Charged name | Planned importer or root |
|---|---|
| CanonCalls | A5OwnerCuts |
| CapLocalWitness | Root |
| CapLowerSupply | Root |
| CapRefusalPrefix | RetryZero |
| CapRowBoot | UpperCoords |
| FailureCounts | A5Visit |
| HeapRuleChildMiss | HeapTraverse |
| HeapRuleChildRun | HeapTraverse |
| HeapSchedule | HeapStepFrame |
| MatchedReturns | A5Projected |
| OwnerLocal | A5Offers |
| OwnerSaltFixed | SelectedWitness |
| OwnerSavedPair | A5HelperStore |
| OwnerScanTables | A5HeadRoom |
| PacketClass | A5Stamp |
| TargetTape | Uniform2752NonceReturnShot |

Thirteen witnesses are absent on main. RetryZero is present but
imports RetryRoute directly. CapRefusalPrefix has become an 89-byte
compatibility file. Substituting only the 1,015 new headers into
the planned graph, with all its roots fixed, drops CapRefusalPrefix
from the 332 and brings back CapRetain and RingSearch. This would
leave 240 in that set. Across the complete graph the substitution
drops three previously planned modules and reintroduces 15 landing
modules including some displaced by the planned edits. It does not
represent the intended integration. No new saving is booked.

See [owner completeness](OwnerCompletenessAudit2752.md) for the separate
17-name intersection with the earlier integration branch.

## Replay

Run `python3 -I -B docs/reduction/scripts/OwnerInventory2752.py DIR ROLES`
using the WalkMeasured2752 inputs, d92a4a6c3 and the two signer
branches of SignerInterior2752. Use the unchanged tools/build.py
header reader. No Lean execution is involved. Lines 10–341 list
all 332 names, status, raw bytes, importer flag, original allocation,
import delta and witness. The 363 lines have SHA256
`c59c63b80862a944f8750167efdd7250e3c44bd79357de440bb06b298c7cf963`.

Breadth-first traversal starts from each designated root. Every
discovered name has its recorded witness or is a root. Conversely,
induct on path length. Once the predecessor is visited, the next
vertex is already marked or gets queued. Thus subtracting the
visited set from the additions gives precisely the outside list
for that graph. Intersect with the separately traversed planned
graph before summing charges. Neither traversal proves the eventual
linked import closure.
