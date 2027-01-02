# Combined S2 measurement on the reduced certificate

## Approach

Measure the nine source changes listed under RL-47 plus RS-08,
then compare packers on the same input and apply RS-18 followed
by RS-17. The original S2 measured 54,093,672 B on this machine
as recorded in SizeNames2752. A sum of individual raw savings is
an unreliable estimate because shaking and literal encoding precede
the final source check.

## Constructing the source tree

Run `python3 -IB docs/reduction/scripts/size_combined_2752.py`
in a checkout with the manifest revisions and their parents available.
The temporary index starts from
`561069c34debdb36deebb6ee699de37850895de3`. Apply only src changes.
Require each original blob to match its recorded parent, including
absence for a new file. Reject a second edit to the same target.

There is one path translation. In the older tree the bin 5 rows
and proofs occupy a single file. Verify that the complete prefix
preceding the final namespace close in the newer parent is identical
to the corresponding prefix in the older file. Replace only this
prefix with the regenerated rows. The older proof suffix stays
byte-identical.

Measured by the script, the 174 distinct paths give Git tree
`d51bc9e062e5247b0eddd42c40a648f7b418961f`. An independent
application using git apply --cached --3way with the same prefix
translation produced the same tree. Only the temporary index and
Git object database are used. No checkout of the tree is needed.

## Reproduction

Use the S2 command in SizeShakeAudit2752, replacing the src-dir
argument by --git-ref and the tree above. Use separate output and
summary paths at packer revisions
`17953096b66545ace60eec520c5f2be8699db627` and
`59a9719bcfaa79f0fb8065fbc8f1f5cc2ca62c5d`.
For each run apply the adjacent-open and name passes described
in SizeNames2752. Check the three resulting trees separately with
the pinned venue checker. Full elaboration and the comparator
remain separate obligations.
