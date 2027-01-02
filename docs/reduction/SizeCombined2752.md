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

## Measured results

All figures below are UTF-8 bytes. R4 through R1 are reported by
the packer. The adjacent-open row comes from pack_adjacent_opens.py.
The other venue rows use the pinned check_submission.py.

| Stage | v4 | v5 including RS-16 |
|---|---:|---:|
| R4 | 59,568,499 | 59,442,634 |
| R3 | 59,000,797 | 58,586,073 |
| R1 | 51,014,621 | 50,616,871 |
| R2 venue | 48,460,718 | 48,069,666 |
| After adjacent opens | 48,396,153 | 48,011,251 |
| After additional names | 47,982,646 | 47,630,721 |
| After escaping comment markers | 47,985,214 | 47,633,289 |
| Over 33,554,432 B | 14,430,782 | 14,078,857 |

Before escaping, both checkers reported ten unclosed block comments
in addition to size. The raw scanner interprets comment markers in
strings. The source changes at ad49831ea5, 3322c5540a and ef9054dce4
contain literal block openings. This input excludes RS-19.
Run the same size_combined_2752.py with `--escape OLD NEW` on the
venue directory after the name pass. This optional mode handles the
plain ASCII data strings found here. It encodes slashes next to hyphens
and hyphens followed by another hyphen as Lean hexadecimal escapes,
checking that reversing the substitutions recovers the entire string.
It is a staging experiment for these pins, not a general Lean lexer.
In both runs 503 strings in 31 files grew by 2,568 B in total.
The checker then reported only size, with 664 and 655 entries.

The final v5 result saves 6,460,383 B against the local original
54,093,672 B. No earlier isolated savings should be added again.
The measured matched v4 to v5 difference in final size is 351,925 B.
Within each run the 827-byte root statement matched byte for byte
across R2, the two passes together and the escaped result.
Its SHA-256 prefix is a27247c1cc04 on v4 and 22240396a947 on v5.
The different R1 name maps preclude comparing statement text across
versions. Solution.lean and claim.json matched within each run.
These are source measurements only. Neither package meets the size
limit. Full elaboration and comparator checks are open.
