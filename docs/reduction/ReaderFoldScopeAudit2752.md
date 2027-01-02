# RA-70 second source audit

The two folds preserve the ordered bodies and the lexical context checked below.
The description “one parent” needs a qualification. Six forwarding modules had
two direct importers each before folding. In every case both importers moved
into the same host, and both occur after the module they use.

## Measurements

Run [ReaderFoldScopeAudit2752.py](scripts/ReaderFoldScopeAudit2752.py) with
`python3 -I -B docs/reduction/scripts/ReaderFoldScopeAudit2752.py` in a checkout
containing the two full revisions pinned in the script and their parents.
The following counts are measured by that command. Each row compares the
revision with its own first parent.

| Revision | Parent | Changed paths | Hosts | Internal import edges | Body lines |
| --- | --- | ---: | ---: | ---: | ---: |
| 7e8b574a24 | 71cd7fbe3b | 458 | 160 | 302 | 26,015 |
| 9bcac41550 | 1aac672a7d | 274 | 69 | 207 | 12,126 |

For each one-line forwarding file the import names its destination. At each
host the check consumes the old files as contiguous blocks, requiring a unique
match at each step, exhaustion of every block, and the host's own block last.
Each internal import must point backward in this order. The set of remaining
imports must equal the union of the original external imports. A separate
`git grep` over each parent checks column-zero imports from outside the group
for every forwarding module. It found none.

The exceptions measured by that importer scan are listed with the common
`Uniform2754` prefix omitted.

| Former module | Host | Original importers |
| --- | --- | --- |
| ChainRepairBills | ChainRepairReceipt | ChainRepairScore, ChainRepairShift |
| ChainRepairScript | ChainRepairReceipt | ChainRepairFormat, ChainRepairScore |
| OrdinaryHistoryPoint | OrdinaryHistoryPermanent | OrdinaryHistoryCalendar, OrdinaryHistoryJointPoint |
| OrdinaryHistoryOmitJoint | OrdinaryHistoryOmitRoll | OrdinaryHistoryOmitMask, OrdinaryHistoryOmitStep |
| HighSourceJointPhysical | HighSourceJointFuture | HighSourceJointCharge, HighSourceJointStart |
| HighSourceOrbitFirstRoleAll | HighSourceOrbitFirstRoleBatch | HighSourceOrbitFirstRoleExtract, HighSourceOrbitFirstRoleTerminal |

The body count excludes comments, blanks, imports and recognized scope commands.
For each remaining line the check records namespace, ordered opens and variable
commands, local attributes, notation and instances, noncomputability and other
options. It joins indented binder continuations to their headers. Limits are
compared separately. A command ending in `in` stays in the ordered body.

| Revision | Changed heartbeat settings | Changed recursion settings | Of those, newly explicit recursion settings |
| --- | ---: | ---: | ---: |
| 7e8b574a24 | 3,047 | 1,475 | 319 |
| 9bcac41550 | 5,427 | 3,583 | 280 |

These measurements count affected body lines. Every changed explicit limit
increased. No previously implicit heartbeat setting became explicit. The
check makes no assumption about the effective default recursion depth.

## Integration checks and gaps

In `src/Uniform2754ChainRepairGapPackage.lean`, inspecting `git show` with
line numbering gives the same complete `variable {w : Path} {S T : Finset X}`
command at line 13 of 71cd7fbe3b and line 69 of 7e8b574a24. At line 13 of
470df77d7b the binders remain without the keyword. As a negative control the
script removes that keyword in memory and verifies that the trace changes.

For `Uniform2754HighSourceOrbitFirstSlots`, `git diff 9bcac41550^ 9bcac41550
-- src/Uniform2754HighSourceOrbitFirstSlots.lean` is empty. The parent already
uses `firstU` and imports only `Uniform2754HighSourceOrbitFirstWindow`.
The extra import of `Uniform2754HighSourceOrbitFirstAll` in 92db72492b addresses
a separate integration problem.

This audit covers the source forms in these revisions. The line scanner cannot
establish Lean name resolution, generated declarations, instance selection or
private-name visibility after a move. A combined kernel build and measurements
of memory, time and packed size remain open. No security hypothesis is discharged
by this audit.
