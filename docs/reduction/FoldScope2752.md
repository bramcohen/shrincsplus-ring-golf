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

# RA-72 — second independent review of four additional folds

All four revisions preserve the checked declaration text and
scope. The second revision changes the heartbeat settings for
the rank checks described below. The source check cannot
establish that they finish under the new limit.

The same replay measures these figures against the bundle E
parent of each revision. It strips module documentation,
column-zero line comments and `#print axioms` reports before
comparing bodies. It joins indented continuations of opens and
variables and compares variable, attribute and local notation
headers through their effect on the recorded scope. This
allows a shared header to appear once. It checks the order and
multiplicity of the other nonblank body lines within each file.

| Revision | Files | Hosts | Stubs | Body lines | Raw bytes saved including stubs | Axiom reports before / after |
|---|---:|---:|---:|---:|---:|---:|
| ffd41a34ce | 57 | 24 | 33 | 2,068 | 27,956 | 122 / 0 |
| 494f90257f | 217 | 92 | 125 | 8,884 | 101,477 | 422 / 23 |
| 0c73d5a209 | 72 | 29 | 43 | 2,396 | 21,057 | 111 / 0 |
| 0b8a146fbf | 179 | 80 | 99 | 10,593 | 67,165 | 442 / 4 |

Every moved module has one direct importer within the same
group. The replay found no missing external direct import,
back edge into a host, or changed occurrence count for the
private names checked. Removed axiom reports reduce the
available diagnostic output. This review supplies no new
axiom reports. The separate leanscan and VM token checks
measured zero flags across the 525 changed paths.

## Build risk in 494f90257f

The explicit unlimited heartbeat setting disappears from
Uniform2752FinalPProductRankCertKCorners and its Check
counterpart for indices 0, 1, 2, 4 and 5. The five hosts now
inherit the default for 44 measured `decide +kernel` calls.
The replay checks the exact exception set and keeps the
positive-limit checks for the other changes. A timeout has
not been established. The shared build probe targets the five
KCorners hosts at this pin.

## RS-87 v2 — stream and late modules

The fold at `0dd7c9474a26c58fdd0add68316785377bf3d171` preserves
the checked body lines, but its parent already has missing
stream exports. The integration verdict is conditional on the
caller repairs and a successful build.

Measured by the same replay, 445 files become 98 hosts and
347 stubs. Of the stubs, 340 have one direct importer, six
have two and one has three. All importers are internal to
the corresponding group. The replay found 355 internal
imports in dependency order, 12,492 preserved body lines,
2,001 lines under changed resource limits and 718 private
name checks. The axiom print count falls from 390 to 238.

For this revision the original files can close scopes at
end of file. Every new host must close them explicitly.
The private-name count excludes string contents because
the encoded data can contain names such as `k2`. The body
comparison still checks the strings verbatim.

The original light sweep and replay callers refer to
`fineAt0` through `fineAt5` and private `h0` proofs.
The alternative stream repair on this layout is
`dcd6ce24707c7e3dc0bff35bec4e4b369d4d752c`.
The fold comparison here concerns its parent only.
