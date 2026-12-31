# Probe handoff for T07 and T12

Compare 2ca184d20404541dbc1b9926113e1ff26138d334 with
de28e19f037afa7a74a2da914ba4007308f7ef8f. Use the seven
Uniform2754LoadNNSizes roots with NN from 15 through 21.
Both sides include the earlier source swaps, including the
checked stage records. Compare the same dependency closure for
timings, including Alias29Check and the two new helper bodies.
The standalone arithmetic checks do not validate this assembly.

## Source and decision accounting

| Set | Files | Raw Lean byte delta | Original tests | New tests |
|---|---:|---:|---:|---:|
| T07, loads 15,16,19,20,21 | 51 | −10270 | 2560 | 775 |
| T12, loads 17,18 | 18 | −3940 | 1024 | 308 |
| LoadPrefix and LoadComplement | 2 | +6132 | 0 | 0 |
| All | 71 | −8078 | 3584 | 1083 |

Count the helpers once. The 41-root closure retains every earlier
module and adds these two. Byte counts exclude lakefile and notes.
For each changed file, qualify theorem names by the namespace stack
and compare whitespace-normalized headers through the first assignment.
For each old declaration follow imports from its former module to
its new location. All 754 headers remain reachable, including 98
moved declarations. The new total is 766. This is a source audit.

Count phase tests in q proofs and firstHalf on dates 1 through 8,
multiplying each terminal decision by two per preceding apply Tree.join
and four per apply four on its tactic line. This gives 18,25,32
and five times 16 per T07 load. T12 starts with 17. The broad
certificates w are unchanged in count and excluded on both sides.

The T10 compact variant 8bc46fc0240b276c4108008f7e3fbe626254f260
shares base 7c11bf2cf and touches disjoint Lean paths. With its
reported −4360 bytes and 1711 tests, the conditional combined
change is −12438 bytes and 6808 to 2794 tests. Check the combined
assembly separately before taking credit.

## CPU and memory

Apply the LoadPrefix2752 clipped body model with 2926,1716,1001
shared keys at dates one through three. The total exposure of
these reads becomes 2182.68 and 864.27 CPU seconds. Under the
half-cost assumption plus the LoadComplement2752 ten-percent
scenario the gross savings are 1729.56 and 675.55 CPU seconds.
Subtract additional import, replay and routing work. No measured
time savings follow from these counts.

Watch the unsplit cached half in Load17 and Load18, the early
mixed blocks of up to 156 keys and the later blocks of up to 311
keys. For a memory fallback, an extra binary split in only the
affected tactic doubles the corresponding test count. It leaves
the transport lemmas and original declarations unchanged.

A separate comparison of 2e7891382a604a81bbbe5004d7554422465786c7
against de28e19f0 tests LoadWindow2752 on Load15Stage4 and
Load17Stage4. This variant adds 1115 bytes and one theorem.
Retain de28e19f0 unless the probe justifies the additional cost.
