# Physical reader resource estimates

These estimates feed 10.7.3.1, 11.5.3.1 and 12.5.3.1 once.
Use W23's ResourceLedger2752, StepCensus2752 and
scripts/ResourceSamples2752.py at 7ed99fe4aeb623dbe016b1cd783ab0db030498a4.
I reproduced group 3.1 with its three named queue jobs and source
e7a71f21ac6fc301420e3bf771ce35645f1c60d5. The sample has a strong
selection effect. **Every timed module belongs to SignMenu.**
No ReaderPhysical, ReaderOwner or ReaderMenu module was timed by R.

## Source

Count unique files in src at that revision using group 3.1's prefix
test. Attribute each file to its first matching prefix. The four
prefixes here are disjoint.

| Prefix | Files | Bytes | Largest file in bytes | Timed |
|---|---:|---:|---:|---:|
| ReaderPhysical | 28 | 125172 | 8507 | 0 |
| ReaderOwner | 17 | 65717 | 7702 | 0 |
| ReaderMenu | 8 | 23617 | 4245 | 0 |
| SignMenu | 37 | 256035 | 31538 | 20 |
| Total | 90 | 470541 | 31538 | 20 |

The inventory leaves 53747 bytes of the planned 512 KiB, using
90 entries under one file per entry. The largest is SignMenuMiss2752.
All are individually below 8 MiB. This calculation alone says
nothing about the number of entries left to other families.
The three Reader prefixes alone account for 53 files and 214506
bytes. Their consumed A5, payment and nonce dependencies must be
assigned once globally. Count any final shared file by its packaged
path, even when several proof roots reach it. Audit the SignMenu
group against the final roots before treating its bytes as marginal.
Some files implement different stages of the signer. Prefix alone
cannot establish that any one of them may be dropped.

## Serial work and scheduling

For replication, instrument the script after its per-file loop
to print name, times[name], peaks[name] and files[name][1] for
sorted(times) in group 3.1. This gives 145480 bytes with timings,
325061 without. The 20 modules consume 771.87 s using the script's
minimum successful times. Mean 38.5935 s per sampled file. The
planned serial budget of 490 s would allow only 5.44 s per file
on average if all 90 survived, even with no replay charge.
Keeping the sampled times would exceed that allocation by 281.87 s
before adding the other 70 files. For example, the five slowest
samples (Parameters2752, WalkFrame, Payload2752, RoutePaid and
RouteSeek under SignMenu) sum to 269.02 s. Even eliminating all
five would leave 502.85 s. The distribution does not justify
extrapolating that mean to the Reader files.

As a separate diagnostic consider just the sampled tasks with fixed
observed durations and unlimited availability of omitted inputs.
Half their work is 385.935 s. The following direct source dependency
path alone takes 388.35 s, in order, with prefix SignMenu suppressed.

    Run2752 15.99 → Digits2752 35.83 → Parameters2752 61.52
    → Payload2752 51.50 → Route2752 30.78 → RouteFrame 42.60
    → RoutePath 48.83 → RoutePaid 51.08 → RouteSeek 50.22

Thus 388.35 s is a lower bound on makespan in that model. This
does not change the ledger's serial allocation. For the complete
model charge a task only once across roots, take the maximum of
predecessor finish times and worker availability for each start,
and include export and replay with their actual precedence and
resource constraints. A clean verifier run remains necessary.

## Memory

Maximum observed RSS is SignMenuDigits2752 at 6438633472 bytes.
Two processes at that maximum plus the ledger's 4 GiB reserve
would consume 17172234240 bytes, below 24 GiB. The observed peak
is also below the 10 GiB single-process planning target. This is
a scenario calculation only. The sample lacks all 53 Reader
modules, and process RSS cannot certify aggregate no-swap usage.
On a failed module distinguish baseline memory from the increase
during elaboration. A split only helps if reducing the increase
outweighs the new baseline and duplicated work. Recompute the
source, time and concurrent memory totals after each accepted
change and retain actual process-group measurements for the gate.

All three estimates are provisional. The final package, dependency
closure and clean run are open checks.
