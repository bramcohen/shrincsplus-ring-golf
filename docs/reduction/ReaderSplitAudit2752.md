# Scalar C and E audit against ScalarSplit2752

W21.113 checks the counts published at 16c189109 against the
original modules at 1c37db3f2. Run

~~~sh
python3 -I -B tools/replay_notes.py ReaderSplitAudit2752
~~~

ReaderSplitAudit2752.py reads the two scalar files, compares all
sixteen cell identifiers and enumerates the loop counts from the
note. The step rows, dot terms, selector candidate pairs, radius
checks and radius dot terms respectively are

~~~
C 1584 5390550 15254283 11088 138138
C last 297 2058210 6571719 2277 36102
E 1672 6402308 18657023 11880 153186
E last 308 2375912 7822199 2376 38874
~~~

All four rows agree with ScalarSplit2752. At N = 27 the counts
are 113680 candidate pairs and 11368 diagonal tests. The script
compares ordered summand indices directly for all N from 0 to 27
and w,m from 0 to N+1. This finite test includes saturating
subtraction for w > N. It does not prove the unrestricted lemma.

## Report inventory

Each original cell has fourteen closed decisions as specified,
including exactly eleven block checks. The two original files have
143 and 144 theorem declarations. They print only 23 and 24 names
respectively. The printed names are cellScalar_ok and fullRadius
for every cell, plus scalarRootBound except for q = 8.

The remaining 120 names per file are the fourteen decision
theorems and blk_all_ok in each of eight cells. Preserving the
original report commands by itself does not provide individual
reports on these names. This count concerns original source
commands, not separate queue probes. It does not establish
anything about axiom dependencies, memory or build success.
There is no price change.
