# Pack the intermediate Trim tree nodes

Use the 70 trees at c62a59a2c and the 455 leaf certificates,
including the RimTrimFold option at 980760c06. Flag **TR** is
neutral at 0 μG and targets 67932 B after bundling, only 2836 B
additional over the conservative SS2 allocation. Medium to high
risk. Credit 0 seconds. The potential value is making that part
of the earlier source estimate concrete.

## Node invariant

Fix n,w,A,T,D as in Fusion.Direct. Define a structure indexed
by these parameters with fields

    jobs : Adaptive.Support
    val : Values
    ok : Chain n w A T D jobs val

Package any leaf by box with the jobs and val implicit in its
chain proof. For two nodes a,b let cat a b have jobs a.jobs ++
b.jobs and value fun c h => a.val c h + b.val c h. Its third
field is Direct.append a.ok b.ok. This needs identical indices
on both nodes, especially D. Do not join early and late.

Induct on the dependency tree. A boxed leaf projects to the
given support and answer by reduction. At an internal node
left-fold cat over the nonempty child list in the original
order. By induction on the remaining children each projection
has precisely the old association, with no initial empty
support or addition of zero. The chain proof depends on both
subtrees and needs no new arithmetic comparisons. Keep the
intermediate values as shared definitions, never expand their
text at every call.

Within each root retain support, answer, certified, ready and
transfer with the old statements including the reports. Project
the first three from the packed node. The support equality in
ready still checks the entire concatenation. Reuse all panel
checks on the projected answer. The intermediate segment facts
are unnecessary for these proofs. In the S metadata the only
external users of these trees are the Trim panels and interface
at the roots. Confirm no other integrated consumer needs the
intermediate segment facts before deleting them. Check the
nine new roots including the original support equality, with
the original demand and new leaf producer if selected.

## Size

Run python3 -I -B docs/reduction/scripts/TrimTree2752.py.
The script verifies 516 child positions including index order,
contiguous intervals, common route and agreement of the three
reference sequences. The nine root body templates total 30686 B
with SHA256 7ec96d1f8db29e521786f9d7940ef60bae580bc4e6c1079218c3941296804760.
These templates measure source only. They require the new
structure, helpers and module wiring.

Sum the 70 TrimTree entries of table in SourceStructure after
adding the 13-byte wrappers. This gives 110186 B out of the
2273928 B Fusion family. Deduct 30686, 6000 B for the helpers
and auxiliary reports, and 12·464 B allowing even a fresh
short local edge per leaf and root. Reserve ceil(0.4·162738)
= 65096 B for SS2 on the gross files. Thus the incremental
amount is small. If imports or checker overhead exceed these
allowances, charge the difference. No TrimBlock or ShrinkTrimB
bytes enter this count. In a plan retaining the original 70
files do not use the quoted saving.
