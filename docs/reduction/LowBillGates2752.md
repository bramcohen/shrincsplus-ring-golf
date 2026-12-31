# Applying the three resource gates to the low bills

Use ResourceLedger2752 and AllocationProof2752 at e70536932.
This argument supplies a conditional accounting rule for §6.8.
The estimates in [LowBillCensus](LowBillCensus2752.md) fail the
source and serial time tests. No claim of fit follows from a
local example or from an allocation identity.

## Inputs and ownership

Freeze the materialized package and the complete clean verifier
run at one revision with one toolchain. Identify a source occurrence
by its packaged path. Two paths with identical content count twice.
Assign every occurrence exactly once under the global order of the
allocation proof, before restricting to G4, G5 and G6. Keep the
digest and byte length. A removed dependency saves nothing if it is
still shipped. A shared path imported by two bills is one occurrence
when shipped once.

Partition the actual run by job occurrence, phase and worker. Count
export and replay separately. Divide a shared interval into disjoint
charges or give it one owner. Retain all setup, idle and residual
time needed to cover the verifier wall interval, assigning uncovered
time once. Include repeated executions, even with equal input digests.
Use exact time units and round a subtotal upward only after adding.
Each numerical obligation needs an entry in a coverage relation to
its successful check. Several obligations can use a single job and
one obligation can use several jobs. Sum the jobs, never the edges
of this relation.

Use the following projections in each resource dimension.

| Bill | Terminal groups in order | Source B | Serial seconds |
|---|---|---:|---:|
| G4 retained | Direct, Walk | 262144 + 786432 | 300 + 1100 |
| G5 interior | First, ordinary, history | 786432 + 786432 + 524288 | 900 + 1200 + 600 |
| G6 late | Direct, incomplete, grid and totals | 524288 + 786432 + 262144 | 600 + 1200 + 300 |

G4 covers all 26 direct and 69 width comparisons plus their bridges.
A packed width job can cover three widths by
[LowBillPointwise](LowBillPointwise2752.md). G5 covers the same
kernel in all 75 cells, the 9704 cases, matrix and local checks,
guard table, trace payment and aggregation. With the partition of
[LowBillDimensions](LowBillDimensions2752.md), the first 100 cases
of (0,21) are one of 138 shards. Include that shard once. G6 includes
the twelve small direct cases, larger loads, series checks and final
aggregation. Apply ownership to the shared grid before summing.
If the implementation changes the partition, verify the new coverage
relation and recompute all charges.

## Implication to the global gates

Write b and t for the eight nonnegative source and time charges.
If each fits its displayed component then summing within each bill
gives (1048576,1400), (2097152,2700) and (1572864,2100) as upper
bounds. Summing these three inequalities gives 4718592 bytes and
6200 seconds. No parent subtotal is charged again. If the rest of
the package fits 23801856 bytes and 24400 serial seconds, the
totals are at most 28520448 bytes and 30600 seconds. Thus even
5033983 further whole bytes fit below 33554432 strictly. The time
bound follows by integrating the number of charged intervals at
each instant, at least one throughout the verifier run. This leaves
5400 seconds to 36000. The package path and entry caps are separate.

For each bill take the maximum over active instants and workers of
the charge to one worker, including subprocesses. At any instant
count each shared page once under the global charge rule. If each
of the three maxima is at most 10 GiB, and the same holds for other
workers, at most two simultaneous slots contribute at most 20 GiB.
All further group charges, including retained mappings after job
exit, must fit 4 GiB at that instant. This proves a 24 GiB group
bound. Absence of swap is an additional observation. Maxima of
individual RSS reports give neither the residual nor the group
peak. In particular a 7.2 GiB scenario cannot certify the slot test.

## Applying the tests to the estimates

| Bill | Estimated B | Excess B | Estimated s | Excess s |
|---|---:|---:|---:|---:|
| G4 | 1818374 | 769798 | 65767 | 64367 |
| G5 | 22533051 | 20435899 | 3920 | 1220 |
| G6 | 16177836 | 14604972 | 6000 | 3900 |
| Total | 40529261 | 35810669 | 75687 | 69487 |

Even with the entire source limit available to this scenario,
6974830 bytes must go to meet the strict inequality. If the
estimated times were actual worker intervals on two lanes, with
each lane busy on at most one such interval at a time, their
union would require at least 37843.5 seconds. These are stress
calculations on the census scenarios. The inputs include proxies
and samples from different scopes. They are not lower bounds on
a redesigned package or measured charges of the final build.

Keep the materialized source checks in 10.5–6, the complete build
and replay test in 11.4, and the module and process group checks
in 12.3–4 open until their actual evidence is supplied. Allocation
and coverage accounting alone cannot discharge them.
