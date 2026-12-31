# Where the G8.3 verifier time goes

ResourceLedger2752 at e70536932 budgets 400 seconds for G8.3.
The first pilot should remove the dependency on the signer bitmap
in VerifierCopyHigh. The second should batch the 81 observed files
into nine compilations. Measure them separately and together.
All savings below are planning scenarios. Credit zero measured
gate seconds until a clean verifier run includes export and replay.

## Matched observations

Run [the generator](scripts/NonceVerifierTime2752.py) with Python
in isolated mode and bytecode writing disabled. The arguments in
order are the frozen H standard error report from ResourceHistory2752
with --cpu, the archived queue builds directory and the Mathlib
package root including its compiled artifacts. The script checks
the report digest from the ledger, identifies the four jobs by
timestamp and logged module, reads files only and prints a report.
Its stdout SHA256 here is
`8aab44e31cfc7abcd64beffca037c43ccdefad44bce8861218c781edefb4d051`.

| Selection | Sum real s | User s | System s | CPU s | Real less CPU s | Median RSS B |
|---|---:|---:|---:|---:|---:|---:|
| H, 78 plus 3 | 19436.65 | 482.44 | 1458.17 | 1940.61 | 17496.04 | 6383845376 |
| C, later single job | 3518.88 | 322.35 | 486.44 | 808.79 | 2710.09 | 6369837056 |
| D, later single job | 3883.04 | 317.92 | 480.44 | 798.36 | 3084.68 | 6393397248 |

All 81 sources and all 81 output oleans are byte-identical across
the three selections. C and D match all 81 dependency traces.
H and C match none. Two changed local sources in the common H
closure are Images2752 and SignHistoryBitmap. The latter imports
LegacyImages2752 in C. Use the H graph for the static estimates.
The 366809 source bytes here are only a subset of the ledger's
1074267 projected bytes. The observations are sums of per-process
measurements and can overlap in real time.

The H CPU fraction is 9.98 percent. Its 17496.04 s difference
contains off-CPU time that cannot be assigned to a proof. System
time is OS work. Lean kernel reduction runs in user space.
Even the user column includes startup, imports, elaboration,
serialization and other work. These logs give no separate kernel
or final replay measurement. The 15553.61 s real difference from
H to D is therefore **excluded** from the trade table.

In C and D the queue measures an initial slot-held interval ending
at exit, CPU or RSS threshold, or timeout. Its implementation
defaults to 12 CPU seconds, 4 GiB and 240 s. Capping each rounded
held interval at its own real time gives 91.25 and 92.99 percent
of the respective real sums. Some jobs finish before a poll.
The additional waits to acquire slots total 9589 and 6725 s
outside the timed invocations. Neither interval measures imports
alone. C and D have similar system totals and about 38.2 million
page reclaims each. Involuntary switches correlate with real
seconds at 0.962 and 0.913 within these runs. H has correlation
0.036. These observations support testing repeated loading and
contention first. They do not identify one cause of every delay.

## The common dependency

Traverse local import lines once per module, deduplicating ancestors
within a process. The H union has 711 local modules. All 81 share
443 ancestors totaling 199761648 olean bytes. Summing local ancestors
over invocations gives 20241167912 B, versus 28808928 B of output
oleans. This measures repeated reachability, not disk reads.
The one common direct import of the Mathlib umbrella is in
Alias29PortProb. The installed umbrella names 8311 Mathlib modules
with 1820116224 B of public oleans, 3569890552 B of private sidecars
and 102346608 B of server sidecars. These are inventories. A
process may share pages, map only part, omit sidecars or retain
many of these imports through other packages.

All 81 descend from VerifierCopyHigh. Its imports are
VerifierImage2752 and SignHistoryBitmapUpdate. Its only explicit
Signer reference is Signer.Scan.Bitmap.byte_store. Extract the
private replaced lemma and byte_store at lines 14–57 of the latter
module to the existing Alias29Rv boundary, keeping the qualified
name and removing the originals. The argument splits on aligned
word equality. At equal alignment, equality of byte offsets is
equivalent to equality of addresses by quotient and remainder.
For one word, replaceByte affects only the selected eight bits.
The mask and shift proof works for every other offset by splitting
the two strict orders. The unaligned-word case uses the distinct
memory read rule. This proof uses no bitmap or signing theorem.

Drop the bitmap import from CopyHigh. Alias29Rv is already under
VerifierImage2752. This cuts 90 old ancestors at CopyHigh, 30551184 B,
and 2294924848 B of repeated local reach across H. No remaining
local ancestor in this model directly imports the umbrella. Check
for implicit dependencies on notation, tactics and transitive
declarations before accepting the cut. Reintroduce specific imports
only as needed. Confirm external imports independently. The static
graph alone cannot show that the edited files elaborate.

## Trade flags for the ledger

All rows preserve the theorem and price, so each costs 0 μG.
Values are CPU seconds on the 81-file sample. Use no source
credit. No change is installed by this analysis.

| Pilot | CPU s saved | Basis |
|---|---:|---|
| Narrow CopyHigh, unbatched | 120.11 | Eliminate one quarter of D's 480.44 system seconds |
| Batch 81 into 27 | 311.04 | 54 fewer launches |
| Batch 81 into 9 | 414.72 | 72 fewer launches |
| Batch 81 into 3 | 449.28 | 78 fewer launches |
| Batch 81 into 1 | 460.80 | 80 fewer launches, highest memory risk |
| Closed form for Forward.unpack_row | 3.61 | Half of D's 9.32 user seconds above a 2.10 s allowance |
| Uniform bound on path tail | 0 | Reject, exceeds the local cycle limit |

The one-quarter import assumption is a sensitivity test. At 10 and
40 percent the values are 48.04 and 192.18. For batching model
7.2 CPU seconds of fixed cost with 80 percent recoverable per
removed process. This is below the fastest C and D invocations
at 8.01 and 7.45 CPU seconds. Those minima include actual work
and do not establish a lower bound on fixed cost. At 4, 5.76
and 7 recoverable seconds the nine-batch estimates are 288,
414.72 and 504. The middle case leaves 383.64 CPU seconds from
D for this subset. It requires 5.533 recurring seconds saved
per removed invocation to reach 400. It leaves no demonstrated
margin for the unsampled work or replay. Do not add the four
batch rows or stack the full import saving on top. With nine
batches, scaling the import assumption to nine launches adds
only 13.35 s under the same linear model.

Order by increasing local ancestor count, breaking ties by module
name. Every dependency has fewer ancestors than its consumer.
No outside ancestor of this sample depends on a sampled module,
so contracting consecutive groups cannot form a cycle. Count
all members and dependencies of each earlier imported group.
The nine-batch repeated local total is 2388649264 B using old
olean sizes. The largest group is 49387 source bytes before
rewriting. Preserve namespaces and scoped settings, rename private
collisions and check instance visibility and external consumers.
The maximum observed individual RSS across C and D is 7466713088 B.
It does not certify a merged process under the 10 GiB target.
Going from nine batches to one earns only another 46.08 modeled
seconds and eliminates independent scheduling inside this group.

For the closed form, index the bit position by the intervals
[0,16), [16,32), [32,40), [40,48), [48,56), [56,64). The writes
replace exactly these first five fields in sequence and preserve
the sixth from old. Prove the general extraction formula once
by masking at the offset and shifting. Specialize to six field
equalities instead of expanding every bit with interval_cases.
The 2.10 s allowance and half recovery are hypotheses. This pilot
is lower priority than removing imports.

For the coarser bound in VerifierPathLoopDigits the tail is
36 except when 16648 + 104i is divisible by 64. Modulo eight
after division by eight the condition is 1 + 5i = 0, giving
i = 3,11,19,27,35 below 36. Each saves eight cycles. Hence
the sum is 1256 and the total bound is 36·773 + 1256 = 29084.
Charging 36 everywhere would yield 29124 and break the existing
segment budget after adding 11 and 4. Keep the exact calculation.
A residue proof would replace only a short kernel decision and
earns no timing credit without a measurement.
