# Historical controls for the sixteen low splits

W21.210, 31 December at 20:28 UTC. Keep low16 (d80a687bb5) for the
memory test. The retained manifests supply **zero** successful
same-computation import substitutions that support removing a split.
Credit zero bytes. There are eight candidates for experiments with a
smaller provider in low16. Their peaks are unknown. The observed
unsplit peaks remain the planning evidence, including lower bounds
for aborted processes. A failed attempt cannot bound a successful run
from above.

## Why Q6Prefix is a different experiment

The 560-byte d567274d44 file and the minctl2 (8b728652e4) file agree
after line one, including all three inequalities. In the latter run the
three reports for p16, p32 and p64 each list only propext. Its peak
was 9299574784 B. The former aborted in int3m at 16780525568 B before
the first report. The observed maximum over failing attempts was
16781295616 B.

Expand entry6 through restart to edge, defined by lookup cols base.
The two providers put the same names in namespace Q6M6 but give
different reduction paths.

* Q6S6 computes cols by MaskColumns.offers Q6M3.commonMask base.
  Its base uses Q6M3.edge, whose cols in Q6S3 is computed the same way.
* The minctl2 Q6M6 and Q6M3 each define cols by a literal case table.
  They occupy 179057 and 181013 B and neither source is present at
  d567274d44. They also omit the checked proofs in the S files.
  Equality of the names or the text of the inequalities does not prove
  equality of the imported values.

Even replacing both S providers and undoing both Q6 splits would add
360070 − (1577 + 513 + 1291 + 16828) = 339861 raw bytes for these
files before restoring missing checks or addressing other consumers.
The historical experiment cannot forecast Q6Prefix over Q6S6Data2752,
which still computes cols. Q6S6 in turn needs the common mask and
edge supplied together by Q6S3. Q6M3 has no commonMask declaration.

## Per-target audit

Take all retained build queue MANIFEST.tsv rows by exact module name
and group by source SHA256. Q6Prefix has two hashes over 90 rows.
Q6S6 has one over 12, WidthRun26B8 one over 10, and each other width
one over nine. The sole alternative hash is the table experiment above.
Check the logged sources against their manifests. Use the same peak
snapshot as ReaderLowPacking2752. Names omit Uniform2754PairedLow and
the width suffix Closed2752.

The candidate column names a smaller provider for **one change at a
time**. In a width row it means the next block of the same run, suffix
Wide2752. The only qualified reference to that block is result. Its
definition is already in Wide, before the row checks. For the seven
remaining widths the next block defines result in Closed with its
checks. Q6S6Data2752 similarly defines edge before checked. This is
source inspection only. Reconnecting proofs for downstream users
would still be necessary, since DoneClosed can rely on transitive
availability of part and digits proofs. For example WidthRun10DoneClosed
takes the B2 Closed module and builds a schedule across blocks.

| Target | Candidate | Unsplit peak B | Outcome | Raw B | Payload B |
|---|---|---:|---|---:|---:|
| Q6Prefix | Q6S6Data2752 | 16781295616 | abort | 1291 | 1000 |
| Q6S6 | none | 16182886400 | success | 16828 | 13271 |
| 10B4 | B5 Wide | 16793534464 | abort | 13110 | 10198 |
| 10B5 | B6 Wide | 15232794624 | success | 18798 | 14614 |
| 10B6 | none | 13242220544 | success | 13124 | 10213 |
| 11B5 | B6 Wide | 16780771328 | abort | 18798 | 14614 |
| 11B6 | none | 14536605696 | success | 13110 | 10198 |
| 12B5 | B6 Wide | 16799956992 | abort | 18784 | 14599 |
| 12B6 | B7 Wide | 16196648960 | success | 13110 | 10198 |
| 12B7 | none | 13426950144 | success | 13124 | 10213 |
| 13B6 | B7 Wide | 16787734528 | abort | 13110 | 10198 |
| 13B7 | none | 13362429952 | success | 13110 | 10198 |
| 14B6 | B7 Wide | 16800006144 | abort | 13096 | 10183 |
| 14B7 | none | 13856849920 | success | 13110 | 10198 |
| 15B7 | none | 14226276352 | success | 13110 | 10198 |
| 26B8 | none | 15511322624 | success | 13096 | 10183 |

Raw and payload columns are the gross costs that reverting each split
to d567 would remove, before any provider edit or repack. Count files
by whole target prefix, respecting the block number boundary. Payload
uses syntax23 with import lines removed. It sums to 170276 B. Reverting
all sixteen would remove 177523 B after Pack41 but would restore the
known failures. A single Wide replacement shortens Closed by two bytes
in the import name. Replacing Q6S6 with Q6S6Data2752 adds eight bytes.
Neither lexical change estimates repacked savings. Adjacent candidates
cannot be counted independently if one needs a Wide file that the
other removes. In int3m, 10B4 already reported wideFits, broadOK,
fits0 and part0 before the memory exception. Merely changing scope
has no measured effect on the subsequent reduction.
