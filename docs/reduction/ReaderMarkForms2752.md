# Generate the marked evaluation declarations

W19.37 is a size alternative for the 81 MEval modules at
315d20a4c. Use the signed corners of W19.36 to generate the
candidate numerals at elaboration. Keep each existing kernel
comparison. This option is separate from W21.51, which leaves
the marked queries alone.

## Key order and preservation

Number the pairs (b,s) as (1,3), (1,2), (1,1), (2,0), (8,0),
starting at one. Use d from 1 through 3 and include 4 exactly
when s=0. For d below 4 enumerate triples in lexicographic
order with k≥1, a+c≥1 and k+a+c≤6, imposing a=0 when s≥2.
For d=4 instead take k=0, a≥1, a+c≤6. All indices are natural.

The first six groups of queries with s≥2 have 15 triples
each by summing 6−k for k from 1 through 5. The nine other
groups with d below 4 have 50 triples each by summing
(7−k)(8−k)/2−1. Each d=4 group has 21 triples by summing
7−a for a from 1 through 6. Hence the total is
6·15+9·50+2·21=582. Split each list into consecutive blocks
of eight, keeping the shorter final block. This produces
6·2+9·7+2·3=81 modules.

Form the suffix from the pair number, d and the zero-based
block number in two decimal digits. Emit the original named
theorem with the block's equalities in order and the original
decide +kernel proof. Every left side is determined by the
key. For the right side use the signed sum in ReaderMarkSparse2752
at the original base. The signed corner argument there proves
the value, and the independent kernel check remains in place.
Keep all original diagnostic lines and compilation boundaries.

## Pilot and price

Run scripts/ReaderMarkForms2752.py from the repository root.
It uses the arithmetic results of scripts/ReaderMarkSparse2752.py
and independently enumerates the keys. All 81 theorem bodies
agree byte for byte, including the final LF before the first
diagnostic. Their ordered SHA256 is
8c693c6f2ccdd10aac8f3ef536191dcdf9956eacf999dc318b37e58233a1cf2a.

Count only the 54050 B of theorem bodies. Allow 22050 B for
the shared generator, imports, per-module calls and overlap
with naming and spacing. Model 32000 B saved at 0 μG. The
1022232 sparse coefficient visits at 20 μs per visit would
cost 20.45 CPU s. Budget 45 CPU s total including setup and
emission, subject to actual timing, especially if the common
counter tables are rebuilt for each module. No comparison
time credit. Reprice if taking W19.35 or W19.36 as kernel
proof replacements since those change the emitted proofs.
