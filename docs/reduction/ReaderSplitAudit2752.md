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

## W21.113 matched historical module logs

Run scripts/ReaderScalarLogs2752.py with python3 -I -B and the
queue builds directory. It checks six C and seven E build logs,
the original blobs from ScalarScreen2752, the source digests
in each manifest and the respective build trace keys. SHA-256
over the concatenated binary SHA-256 log digests in script order
is 99e168eda91a8dd27b5ec5e07226017466881e327bb8a3309de0b6b66725dcd4.

All seven E attempts and two C attempts report interpreter
memory exceptions with no source error position and no olean.
The other four C records provide more detail.

| C job | Peak RSS B | Result |
|---|---:|---|
| readerkf1-r | 16791519232 | Block 1 through 10 kernel memory errors |
| h1menu15 | 16794157056 | Block 1 through 8 kernel memory errors |
| capsplit3 | 16823975936 | Block 1 through 4 kernel memory errors |
| lcbase1 | 16700047360 | Module built above release gate |

In each located failure, the first error is at line 6108 in
blk1_ok_26_16. Each subsequent error is three lines later, in
the next block. The diagnostic says the elaborator reduces the
Decidable instance and the kernel exceeds memory. Each failed
log also prints 23 axiom reports, with sorryAx in the last
cell's three reports and no olean. These are failed attempts.
No conclusion follows about a particular block in isolation
or the location of the interpreter failures.

The lcbase1 build has trace e7874b4dcc90d22b8ec92a6dba54d0cd,
a 2809864 B olean and 1899.88 real, 1636.52 user and 93.71
system seconds. Its eight cellScalar_ok reports contain
propext and Quot.sound. The other fifteen fullRadius and
scalarRootBound reports also contain Classical.choice. The
module success does not imply success for the parent job.
No observed attempt passes the 8000000000 B gate.
