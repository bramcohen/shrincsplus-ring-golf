# One capsplit3 success flag contradicts the process log

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WST | 2 high | astra-w20 | WholeStatus2752.py | 0 | 0 | 0 credit |

GateVerdict2752 at 7804c3cce counts 589 retained Product
successes and 83832.01 CPU seconds. One counterexample is
Uniform2752FinalPProductScalarCellsE. Its report row has
rc_ok True but its log begins with a Lean memory exception
in the interpreter and then reports abnormal termination.
No olean exists there. This is the only True row failing
the log and artifact check among all 845 True rows out of 846.

Use WholeStatus2752.py with the lead build directory as in
GateVerdict2752.py and ProductTimes.tsv as in NonceTimeRank2752.
Read only the historical capsplit3 job. The 651 Product
observations separate into 588 retained with artifacts, 61
pruned with artifacts, C explicitly failed and E incorrectly
flagged. The last two cost respectively 1870.90 and 1325.22
CPU s **to failure**, with peaks 16823975936 and 16777691136 B.
Both need replacement evidence. Keep the E charge as a
placeholder in earlier scenarios. Deducting it as savings
would give a free proof. WPR properly omitted unsuccessful
jobs from the observation set but its memory projection for E
is unusable. WPT670 grouped E in B554. Repartition before use.

| Retained successful subset | Count | CPU s | Sum of elapsed s | CPU / elapsed |
|---|---:|---:|---:|---:|
| All | 588 | 82506.79 | 110820.60 | 0.7445 |
| Above 10 GiB | 5 | 5819.41 | 6199.27 | 0.9387 |
| Above 13 GiB | 3 | 4596.26 | 4883.29 | 0.9412 |

No individual ratio exceeds 0.980. These records cannot
calibrate speedup from two threads. The queue driver inspected
during this audit invokes Lean with -j1. The repository driver
tools/build.py separately uses UNIFORM_LEAN_THREADS. Earlier
WPI, WPL and WPE time exclusions assume one CPU per process.
They do not apply unchanged to a single process using both CPUs.

The script hashes sorted space-separated rows, LF after each,
with name, retention, report flag, olean present, abnormal
termination, memory exception, peak bytes and elapsed, user,
system in centiseconds. SHA256
f23b12554cb1edbf7ab58b61fdb62c59e3c184134cea4524a5b03f8730c713b7.
