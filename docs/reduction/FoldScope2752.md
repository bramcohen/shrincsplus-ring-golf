# RA-70 — scope and import checks for two source folds

The two changes preserve the source bodies and the checked
scope information. The description “strict one-parent” needs
a qualification. Six moved files have two direct importers in
the original graph. In every case both importers moved into
the same host, or one importer is the host itself.

## Method

Run `python3 -IB tools/replay_notes.py fold_scope_2752`.
The script `docs/reduction/scripts/fold_scope_2752.py` reads
each commit and its immediate parent. The first parent is the
RS-83 repair at 71cd7fbe3b. The second is bundle E at
1aac672a7d. All counts and byte figures below are measured
from those Git objects.

Group each one-line import stub with its destination. The
host must import exactly the union of external direct imports
of its group. The replay searches import lines across the
parent tree for incoming edges to the moved files. It checks
that every importer belongs to the same group, and that no
host reaches itself or a stub in the resulting graph.

For each source file, find a unique contiguous copy of its
nonblank body lines in the host. Compare each line with
indentation intact, tracking namespaces, opens, noncomputable
sections, variables, local commands, include and omit commands,
attributes and non-resource options. A local option ending
in `in` stays with its following text. The copies must
partition the host body, with imported bodies preceding their
consumers. This checks multiplicity and order even for repeated
proof lines. Explicit heartbeat and recursion limits may rise
but must stay positive and cannot decrease. Private theorem
names must gain no whole-word matches in sibling text.

| Measurement | 7e8b574a24 | 9bcac41550 |
|---|---:|---:|
| Changed Lean files | 458 | 274 |
| Hosts | 160 | 69 |
| Stubs with one importer | 294 | 203 |
| Stubs with two importers | 4 | 2 |
| Internal import edges | 302 | 207 |
| Body lines | 27,592 | 12,554 |
| Lines with changed resource settings | 3,519 | 7,012 |
| Private names checked | 14 | 9 |
| Original bytes | 1,685,524 | 716,427 |
| Final bytes including stubs | 1,554,366 | 654,636 |
| Stub bytes | 13,731 | 8,422 |
| Savings including stubs | 131,158 | 61,791 |
| Savings excluding stubs | 144,889 | 70,213 |

The six exceptions are ChainRepairBills, ChainRepairScript,
OrdinaryHistoryOmitJoint, OrdinaryHistoryPoint,
HighSourceJointPhysical and HighSourceOrbitFirstRoleAll,
all with the Uniform2754 prefix. The two savings rows explain
why a direct Git byte count differs from a count that drops
the forwarding modules. Neither row measures the packed entry.

This is a source audit for the command forms used in these
diffs. It does not establish identical elaboration. Combining
imports can expose additional instances and earlier declarations
to a proof. Kernel checking, timings, memory use and the final
venue gates remain open.

Separately, I extracted all changed Lean files at each pin
and ran the shared build service's `tools/leanscan.py` and
the forbidden-token pattern from `vmq/buildq_vm.py`. Measured
flags were zero on both scans for both revisions. These
service-side checks are outside the Git replay.
