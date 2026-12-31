# Drop the two unused Fusion expected lists

Restrict to the direct Trim route on S. In each of
Uniform2754RimArithmeticFusionEarly34DataClosed2752 and
Uniform2754RimArithmeticFusionLate34DataClosed2752 remove
only the final definition named expected. Keep the theorem
rows_eq, its axiom report, the shelf, grid and Q definitions,
all Trim checks and the panel comparisons.

The late table is trim n. The early table is Cap.lookup on
grid. Neither operand reads expected. Direct.pass and
Direct.single read the job, table and offset. Pairing and
appending these proofs only combine supports and answer
functions. The actual final comparisons are against lookup
and out34 in the direct panels, with no use of a stored
expected list. The declarations preceding the two lists
are unchanged by deletion, since each list is last and
neither is an instance or rewrite rule. No equality or
hash collision assumption replaces any comparison.

Run `python3 -I -B docs/reduction/scripts/RimUnusedExpected2752.py`
on the two historical source trees. In the RimArithmetic,
ShrinkTrim and ShrinkGrid files the only whole-word occurrences
are the two declarations. This lexical check cannot certify
an assembled submission with other consumers. Repeat the check
on the final closure and run the queue before taking credit.
Output SHA256
`036fbd1b7cafc6ec639f619715f1e9cb7eea4815a6dcf57840e5e72c7b9365c2`.

| Module | Whole B | Deleted B | B after S1–11 | Incremental B |
|---|---:|---:|---:|---:|
| Early | 1281639 | 74077 | 45960 | 27576 |
| Late | 147041 | 144615 | 144615 | 86769 |

For Early count only 45960 payload bytes out of 45962
under the SizeTrades two-byte magnitude length and base85
codec. Allow for the final partial group and keep the entire
reader allowance. For Late there is no such cut. Debit 40%
of both removals for SourceStructure row 2, retaining its
projection on surviving text only. Disjoint from the Trim
block files and from the normalized grid itself. G9.3
neutral 0 μG, −190575 B after S1–11 or −114345 B incremental,
0 s, low proof risk. Leave time credit at zero even though
the checker no longer has to read those two constants.
