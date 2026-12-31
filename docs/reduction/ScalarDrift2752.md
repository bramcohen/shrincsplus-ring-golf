# Batch 1 scalar overlap and main drift

Run `python3 -I -B docs/reduction/scripts/ScalarDrift2752.py INPUT OUTPUT`
with the six private TSVs in INPUT and a fresh private directory for
OUTPUT. Keep the full rows and output files private. The script prints
the input hashes. The reference revisions are main
1c37db3f2295bb15074ce1b23556db22157264b1 and scalar
d51e45837454d5d0b2b9a90693dc3c226fb98209.

Map each target to src followed by the target name with extension
.lean. For each dated source take the merge base with main and
enumerate first-parent path changes to main including merge deltas
and both sides of renames. Keep touches even if later reverted.
Report any scalar edit, main edit after the source timestamp or
mainBlob mismatch. Separately report earlier main edits since the
fork to guard against clock skew and parallel development. Check
all rows against the pinned main tree including absent files.

The six files have 4143 rows on 1686 distinct targets. Only
Uniform2752FinalPProductScalarCellsC and Uniform2752FinalPProductScalarCellsE
overlap the scalar trial, both changed at
ef4b2500eb4d308cf51a2b24e04eb9c177b181bf. Each occurs twice.
Do not overwrite those importers without reconciling their proofs.
No dated target shows a main change since its merge base and no
row disagrees with its mainBlob. All 71 undated recovered rows
target files absent on main. No date-specific inference is possible
for those rows. As a second check, none of the 1686 targets occurs
among the 307 source paths touched on main after the earliest
dated fork 21705341fcbf01836fe62b06ce98472055cd8780.

The four-row conflicts.tsv has SHA256
7e744f66b4e35c5b3e1b6b675cd051620281c23c7901fd11d9f548350e4e83a5.
The header-only fork-only.tsv has SHA256
979cbc5dff153619371786207b688f649b0a7d07c3f8613270dc5ba47fe41f30.
This is a target-path check. It gives no guarantee of semantic
compatibility of different modules.
