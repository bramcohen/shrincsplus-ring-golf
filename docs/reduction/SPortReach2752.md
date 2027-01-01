# Which S ports have live predecessors?

**Keep Fusion and the Chain histogram suppliers for the retained proof.**
[RetainReach2752](RetainReach2752.md) finds both beyond the assumptions
of the security roots below. This supersedes the initial deferral.
At 1c37db3f2 the December 31 06:18 declaration pass drops all
old keys in those batches. This finding concerns only the fixed
security roots, before adding signer and other proof suppliers.
Keep the original full graph as a check on packaging. Do not
book savings against the discounted [forecast](FullScope2752.md).

## File ownership and reach

Each target belongs to one batch. Group all [S port](SPorts2752.md)
rows for that target, including edits of imports from another batch.
Within a batch take the union of target stems and old import stems.
Live means present after layout, empty means recorded in the declaration
pass as having no survivors, and absent means neither. Absent keys
include new supplier names. Different batches can count the same
import stem. Only the 1686 target files partition the work.

| Batch | Targets | Live keys | Empty keys | Absent keys | TSV SHA256 prefix |
|---|---:|---:|---:|---:|---|
| profile | 22 | 18 | 0 | 18 | e95bd9a25f |
| width | 230 | 26 | 4 | 232 | 35728107d9 |
| high | 343 | 37 | 2 | 308 | f906c9204c |
| product | 99 | 8 | 5 | 86 | c910f607d0 |
| small | 52 | 50 | 0 | 37 | 2a72147988 |
| q6 | 4 | 5 | 0 | 2 | 168d4ec4e6 |
| fusion | 620 | 0 | 13 | 619 | ba85ba592a |
| rim | 108 | 5 | 106 | 53 | aa65312f7a |
| alias | 75 | 52 | 20 | 58 | 602252f874 |
| chain | 72 | 0 | 71 | 41 | 32883c1280 |
| outside | 28 | 5 | 22 | 10 | 18852ebda1 |
| review | 33 | 8 | 24 | 1 | f05e7c92e8 |

The pre-pruning S path through ChainRimPanel, ChainRimAccepted
and ShrinkTrimComplete2752 would require 529 edits to consume
Rim suppliers. Panel, Accepted, Bridge and the original
RimArithmeticFusionCompleted34 are all empty at the snapshot.
In Rim, HighSourceOrbitArchive and HighSourceRollingShortEnd
remain. RollingBook and RollingSparseBook cost 17390 and 17454
layout B, with DefReducedAtoms another 620. Prefer checking those
originals before paying for EncodedArchive, EncodedBook and
EncodedSparseBook (51010, 58640 and 58642 raw B). These are
different processing stages, so the comparison is a triage test.

Outside still supplies ShrinkFieldTags2752 to SmallSeed. Review
includes the private PairedLowRaisedPrice used by Width. Never drop
a whole replacement batch solely because its old callers were
pruned. Check new callers and shared declarations first.

## Rewritten edges

The post-pruning main import file has two direct RunDone clients.
PairedLowComplete imports 7 through 28 and RetainedLedger imports
7 through 21 and 28. The same 38 edges were distributed among six
callers before pruning. The high schedule clients after pruning
are HeavyBillParts and RetainedLedger. Under S before pruning
Remaining owns the latter import, in the width batch. Use the
correct list for the graph being edited. Edge contraction can
create a different direct consumer.

Run [SPortReach2752.py](scripts/SPortReach2752.py) under python3 -I -B
with the [PrivateReach](PrivateReach2752.md) directory containing
sd, xd, di, dead3-0618.json and the SPorts output as provenance/tasks.tsv.
Append a batch label to emit just its TSV. The snapshot includes
three security declarations and 10149 of 10195 modules with exact
reference information. Recheck after inserting replacement code.
