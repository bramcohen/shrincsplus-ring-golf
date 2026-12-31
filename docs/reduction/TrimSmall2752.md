# Small Trim panels with short proofs

**TS** is an alternative to RimTrimRow at c33a216dd. Use this
if widening the kernel decisions to whole rows fails. At zero
μG spend **17509 B** relative to that cut to preserve the old
four-cell limit. The saving against the original proof lines
is 220649 B. Credit no seconds. This preserves the arithmetic
work of 1250 small decisions while eliminating most of the names.
It may help peak memory or avoid kernel timeouts, but a row
still elaborates as one declaration. Medium to high risk.

## Nine arguments

Fix x,y : Values and N ≤ 34. For a given c let

    L = List.range (N+1−c)
    C j = Direct.cells x y c ((L.drop (4*j)).take 4) = true.

The reusable theorem has c explicit after the fixed parameters
and bound. Its statement for that c is

    C 0 → C 1 → C 2 → C 3 → C 4 → C 5 → C 6 → C 7 → C 8 →
      Direct.row x y c (N+1−c) = true.

For j from 8 down through 0 prove cells on L.drop (4*j)
by cells_split with k=4. The first premise is C j. The
second is exactly the next suffix by List.drop_drop and
4*j+4=4*(j+1). At j=9 dropping 36 entries leaves the empty
list since L has length at most 35. At zero drop nothing.
This argument also covers c>N. No positivity of the row length
is needed.

For each panel code i bind Vᵢ c to the conclusion and Jᵢ to
the theorem partially applied to the two original functions,
N and its bound. Use a transparent definition with the remaining
function type inferred. Retain the projected Values on both
sides, including out34 for 900. In the 286 row statements
provide nine independent proof arguments. For a nonempty
chunk use a separate parenthesized by decide +kernel at the
expected proposition. Use rfl for the clipped empty tails,
including all nine arguments if c>N. Keep one axiom report
per row and all new generic theorem reports. The panel proofs
continue to consume exactly r0 through the last row. No panel
domain or arithmetic check changes. If a proof still exceeds
resources, split into named pieces before using this estimate.

## Count

Run python3 -I -B docs/reduction/scripts/TrimSmall2752.py.
At c62a59a2c the script checks the original two functions, row
lengths, each exact offset and the ordered flattening of 4590
cells in 74 files. The row text templates hash with SHA256
4ffa2364849c9fc601232b49e726332e67ceed98598eac36a30e423ad68f1aa6.
Use RimTrimRow's smaller 281667 B starting count, excluding
the 212 extra blank-line bytes also found by this scan. Allow
44538 B for the row templates, 720 per code for shared names
and wiring and 10000 B for the theorem and packaging. These
sum to 61018 B. Do not stack this with RimTrimRow or count any
saving from removing profiler commands.
