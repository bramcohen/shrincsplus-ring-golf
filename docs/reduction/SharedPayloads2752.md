# RA-71 — shared bank and profile payloads

I found no difference in the selected bank lists or the
arguments supplied to the profile decoder. This is a source
comparison. Elaboration, memory use and packed size are open.

Run `python3 -IB tools/replay_notes.py shared_payloads_2752`.
The replay `docs/reduction/scripts/shared_payloads_2752.py`
reads each revision and its parent. All counts and raw UTF-8
byte lengths in the table are measured from those Git blobs.
The last columns count literal occurrences of `eval%`.

| Source | Before B | After B | Before | After |
|---|---:|---:|---:|---:|
| LateProductBanks | 36,861 | 14,804 | 132 | 38 |
| Profile17B7 | 41,980 | 38,939 | 151 | 106 |
| Profile17B9 | 42,086 | 5,650 | 158 | 17 |
| Profile28B7 | 151,098 | 143,057 | 264 | 160 |
| Profile28B9 | 151,338 | 9,794 | 264 | 31 |

## Bank selection

At dd59349ef4b655f73d1dc12736acd291f0cee5bd the replay expands
each branch alias into its original evaluation expression.
Removing the new definitions and their separator restores the
entire original file byte for byte. This checks all 132 branches
using 38 distinct expressions, including the order of selection
and the unchanged fallback.

## Profile selection

At 7ef50ea66b5ac3973b73333dbfe71e46e1a0d645 each B9 file
imports the matching B7 file and opens its Z namespace.
The replay checks this wiring and reconstructs the factor and
payload references. The pinned `b91Nat` uses radix 90 with
character offsets 35, 36 and 37 and shifts the resulting
integer by the specified number of bits. The replay checks
the decoder source and applies that rule independently to
each literal, including split literal concatenations.

For each ordered key `(k,d,i)`, write `n = k+d`. The new
helper sets the first two arguments of `restore` to
`20*n+365` and `3*n+3`. The false mask has `3*n+1` low bits
set. The true mask is four times the integer quotient of
`2^(3*n)-1` by seven. With these arguments and the expanded
factor, width and payload, the replay compares all six
integers with the original call. It checks the match fallback
and the dispatch to the smaller profiles as well.

All 444 measured rows agree. B9 uses 90 shared payload
references at size 17 and 129 at size 28. Three of the
132 size-28 rows per file keep inline payloads. Total
measured raw savings are 22,057 B for the bank and
189,062 B for the profiles. The separate service-side
`leanscan.py` and VM forbidden-token scans reported zero
flags across the five changed files.

## RA-73 — compressed tables and scan binders

The source at `7c4894aebc` has an integration gap.
`HeavyFinalDate2752` uses `finalWQ_eq`, which disappeared from
`HeavyFinalWeights2752`. The bundle E repair
`113d845855c30c702c7f605cd970c442e157c397` restores the original
proof and axiom print. Both modules still require a clean build.

Run `python3 -IB tools/replay_notes.py table_roundtrip_2752`.
The script `docs/reduction/scripts/table_roundtrip_2752.py`
measures the following counts and UTF-8 byte differences against
each pinned parent, before the repair. Savings are raw source bytes.

| Revision | Files | Bytes saved | Result |
| --- | ---: | ---: | --- |
| 8da6eb1616 | 18 | 43,270 | All 1,075 slot triples and 14,688 cells matched in branch order after run expansion. |
| c4f446779b | 18 | 14,129 | All 748 rows matched after expanding repetitions and truncated natural subtraction in both encodings. |
| b7b9bf3b82 | 7 | 16,422 | Substituting the binder name `memw` for the repeated tactic text reproduces each new file exactly. |
| 7c4894aebc | 4 | 19,341 | All 51 numerator and denominator pairs, 18 direct rows, 18 exit rows and 324 keyed pairs matched. |

For each of the seven guard tables, the expression after
`eval%` is the left side of the same kernel decision theorem
in both versions. This checks the mask and theorem association
only. The replay does not recompute guard values or check Lean
proofs. It compares top-level declaration names at the start
of lines as a limited check for deletions. Packed size, runtime,
memory and the axiom reports remain open.
