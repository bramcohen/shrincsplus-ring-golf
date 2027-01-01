# Linux memory screens for the packed build and replay

Use the exact GNU time log counts from the successful M40000 pilot,
with archived provenance in
[ReaderPackLinuxPeaks2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/160383ee746326b218eb5252f6915f9727bf960d/docs/reduction/ReaderPackLinuxPeaks2752.md).
The host and guest pilot objects and 448 axiom reports agreed.
Against int3m/n the checked source or imports differ for five of
the eight names below and the dependency trace differs for all
eight. The table therefore transfers historical stress evidence
to the corresponding entries by name. The cause of the RSS
difference remains unverified. The guest skip-true arm is pending.

| Module | Guest RSS bytes | Guest RSS GiB | Original Pack41 | Low21 with boundaries |
|---|---:|---:|---|---|
| Uniform2754PairedHighStep9 | 40776929280 | 37.976 | P684 | E725 |
| Uniform2754PairedHighStepU64 | 28045475840 | 26.119 | P684 | E725 |
| Alias29Check28B | 25059438592 | 23.338 | P205 | E205 |
| Alias29Check28C | 22279733248 | 20.750 | P229 | E229 |
| Alias29Check28D | 17837064192 | 16.612 | P229 | E229 |
| Alias29Check28E | 17609244672 | 16.400 | P229 | E229 |
| Alias29Check10B | 17818062848 | 16.594 | P205 | E205 |
| Alias29Check15B | 17504382976 | 16.302 | P205 | E205 |

Low28 with boundaries has the same entry IDs. Without boundaries,
E693 and E696 contain the High pair in Low21 and Low28 respectively.
E205 and E229 hold the same Check names.

Under the full-check member-plus-allowance screen the peak member
of E725 exceeds the full 24 GiB limit on its own. E205 leaves at
most 0.662 GiB under that limit and E229 at most 3.250 GiB.
The provisional 4 GiB increment brings their screens to at least
41.976, 27.338 and 24.750 GiB respectively, before the shared
scheduling reserve. Actual merged peak depends on scope, sharing
and combinations of members. The reported Step9 kernel fails at
Lean memory settings 16,000 and 24,000 and passes at 40,000.
Those settings and process RSS are different counters from
aggregate cgroup memory. The remaining inventory still has
incomplete Linux coverage.

## Comparator replay

The comparator builds and exports, then adds the solution export's
declarations to a fresh checked environment. It runs sequentially
and can hold the export and previously installed declarations live
while checking a single term. Source file boundaries do not force
a release of that state. In particular, putting the same theorem
into its own file preserves its potentially large kernel reduction.
Determine whether the checked theorem is included in the actual
export using dependency reachability. For each retained declaration
measure the live memory at its addition and the high-water mark
during the addition. Capture group memory, which includes the export
data and shared mappings, from outside the unit.

If a declaration alone requires a 37.976 GiB or 26.119 GiB working set
in replay, that check cannot fit. These values are whole-file pilot
peaks, so they do not identify any such declaration. Peak may come
from a single term or from retained state across many terms.
Do not subtract the skip-true peak from the full-check peak to claim
the replay working set. Peaks may occur at different times with
different live state. Once the skip arms land, repeat using an export
of each test theorem with its real dependencies. A passing single
export establishes a useful control. The definitive test remains the
complete export with its accumulated live environment.

## Small changes to test

### Keep existing theorem statements and split their checked ranges

At `d567274d44`, both High files already have 24 independent
`runHit` theorems. Indices have lengths 6, 6, 6, 6, 9, 9, 14 and 18
at each of three columns. Let a window of length n mean that all n
boolean tests `g f (lo+i) = read z f (lo+i)` succeed in order.

For all g, z, lo, a, b and f, the window of length a+b starting at lo
equals the conjunction of the window of length a at lo and that of
length b at lo+a. The index list 0 through a+b−1 is the concatenation
of 0 through a−1 and the list 0 through b−1 shifted by a. Apply list
`all` to the concatenation. In the second list use
lo+(a+i)=(lo+a)+i. This also covers empty windows by the empty list
identity. The index identity follows by induction on b, appending
the final index at each step.

The intended helper takes two true-window proofs and concludes
`runHit g z lo (a+b) f = true`. Prove that helper once from the
boolean identity. Replace the old proof body with the application
to two new opaque subproofs. Each subproof checks only its own
window. The parent never asks the kernel to reduce the full boolean
again. Use explicit natural parameters if inference through numerals
requires them.

Begin with one pair from the last interval of Step9 and record a
full check and a comparator replay separately. If the half-window
still takes too much memory, bisect further. A one-cell failure
would instead implicate the computation inside a cell, such as
`sharedBroad` or the packed word read. A smaller certificate then
needs intermediate equalities for that computation so that each
opaque proof checks a bounded reduction. Reuse the original endpoint
and keep the exact same arithmetic expression in the parent.

| Option for both High files | Incremental source bytes | Entry delta | Decision calls |
|---|---:|---:|---:|
| Four files per parent, retaining the original as the fourth | 1,530 | +6 | 48 |
| Bisect lengths 9 and above | 6,578 plus shared lemma | 0 | 72 |
| Bisect all ranges | 13,094 plus shared lemma | 0 | 96 |
| One cell per check | 62,894 plus shared lemma | 0 | 444 |

Byte counts are from repeated headers and imports or a deterministic
text sketch with axiom reports for new declarations. They exclude
proof refinements and final minification. File splitting costs
56.4 modeled launch CPU seconds if all six extra entries remain
separate at 9.4 s each. It tests accumulation across theorem checks.
The other plans keep the total of 444 cell tests and add 24, 48 or
396 compiler invocations of the decision tactic inside the existing
files. For per-invocation overhead h and per-parent combination cost
j, price the bisect-long option as +24h+24j CPU seconds plus the
change in evaluator work. The baseline checks all cells successfully
so there is no early-exit saving assumed. The shared helper is
proved once. No numerical Linux CPU delta is available. Run one
matched proof before assigning h, j or a memory saving.

### Use the existing Check replacement before changing its mathematics

S10 at `7c11bf2cf` replaces each of Check10B, Check15B and Check28B
with 799 B instead of 6,873 B and changes 33 decision sites to one
in each client. The compact follow-up `8bc46fc024` removes another
40 B per client and one terminal join per edited case across 110
files. These counts exclude shared replacement helpers. See
[the writing plan](WritingPlan2752.md) S10 and T10 for shared costs.
Measure the isolated replacement Check28B with its full dependencies
and then E205. If peak persists, trace which shared certificate or
client term consumes it. Splitting that reduction at a validated
intermediate equality can benefit replay as well as compilation.
The before/after time and peak on Linux remain unknown.

W17.PK9 · stage 2 · astra-w17 · partial Linux screen · 0 μG,
0 production B and 0 measured seconds saved.
