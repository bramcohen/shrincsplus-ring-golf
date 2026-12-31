# Allocation identities and their limits

This proves the accounting in 10.7, 11.5 and 12.5 of the
[step census](StepCensus2752.md). The proposed source, time
and peak limits are hypotheses when applying the calculation
to a build. The measured and verdict columns are separate.
In particular a serious deficit stays serious.

## Integer certificate

Run `python3 -I -B docs/reduction/AllocationCheck2752.py` from
the repository root. The [checker](AllocationCheck2752.py)
reads the census and the [register](ResourceLedger2752.md)
as data. It verifies each target in its own units, the common
suffix and the parent, including the three cases of G0. The
two subrows under G3.1 in each view are charged jointly.
They do not introduce two additional capacities.

| Parent | Children | KiB | Serial seconds |
|---|---:|---:|---:|
| G0 | 9 | 27852 | 30600 |
| G1 | 7 | 7168 | 6500 |
| G1.1 | 40 | 3840 | 4000 |
| G1.2 | 40 | 320 | 400 |
| G1.3 | 21 | 252 | 420 |
| G2 | 4 | 4608 | 6900 |
| G3 | 5 | 2560 | 2400 |
| G4 | 2 | 1024 | 1400 |
| G5 | 3 | 2048 | 2700 |
| G6 | 3 | 1536 | 2100 |
| G7 | 3 | 2048 | 1400 |
| G8 | 3 | 1024 | 900 |
| G9 | 8 | 5836 | 6300 |
| G9.1 | 44 | 88 | 88 |

The child counts sum to 192. Removing the last suffix component
or passing from a top group to G0 strictly decreases depth. The
parent is unique, so every nonroot has exactly one path to G0.
There are 193 groups, of which 179 have no allocated children.
Three views of these 193 groups plus six shared detail rows give
585 entries. Each of the fourteen parent equalities above is
checked separately against the sum of direct children. Induct
on height to replace direct children by terminal descendants.
The base case is one term. Distinct child subtrees are disjoint
by uniqueness of the parent. This proves the total at every
group and avoids charging any subtotal again.

## Conditions for use

For a fixed package, charge each path to exactly one terminal
group. For a path shared by several producers, use the least
incident group in a fixed order, placing remaining files in a
designated residual part. Count even files not reached by imports.
For checking, assign each required job once with its revision,
toolchain and phase. Include export and replay and assign each
interval of otherwise uncharged overhead once. A changed bundle
must be counted with its new path, digest and job list. If every
terminal charge fits its target, the preceding induction gives
at most 28520448 bytes and 30600 serial seconds. The byte reserve
is 5033984 bytes, or 4916 KiB. With a strict limit at 33554432
bytes at most 5033983 further whole bytes fit. Neither a file
size cap nor the entry cap follows from this sum.

For any schedule the integral of the number of running jobs
equals the sum of the lengths of their intervals, by finite
additivity of the integral. On the busy portion of the schedule
the integrand is at least one. Wall time is therefore bounded by
the serial sum plus the duration of gaps. If gaps were already
charged, do not add them again. The difference from 36000 s
is 5400 s. Strict comparison requires strict slack. The argument
requires complete job coverage and successful exits.

For memory fix an instant. Assign every charged page once to a
slot using it or to the residual group. If at most two slots
are active and each is within 10 GiB, their sum is at most
20 GiB. Assuming the residual is at most 4 GiB gives at most
24 GiB at this instant and hence at the maximum. This argument
uses the same slot bound at all nodes. The two G3.1 details do
not create extra slots. The residual includes other processes,
unassigned mappings and attributable kernel charges. Individual
RSS observations alone do not verify that bound or absence of
swap.

## Remaining checks

The source scenario of 52504112 bytes exceeds the strict limit
by 18949680 bytes before extra files. It needs a reduction of
at least 18949681 bytes. The two-worker scenario of 62838.5 s
exceeds 36000 s by 26838.5 s even before replay. Two separate
peaks of 15.8 GB need not coincide or have disjoint mappings,
so their sum is a stress scenario only. The actual tests remain
at 10.5–6, 11.4 and 12.3–4. No comparison here substitutes for a
package manifest, complete verifier log or group memory trace.
