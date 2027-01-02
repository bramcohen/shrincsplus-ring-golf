# Width run masks and slice certificates

## Approach

Keep the partition of expensive kernel checks. Share mask chunks across
runs and turn each sequence of adjacent slice results into one certificate
for the existing layer theorem.

## Estimate

At b10fe5fe9e the 364 WidthRun sources total 856,908 bytes by file length.
A declaration scan measured 198 distinct masks and 654 slice proofs. All
198 encoded masks appear verbatim in the pinned 941a447096 S2 output,
measured by matching the R3 payloads (128,615 ASCII bytes). In a sweep
over chunk lengths and index sizes, 54-bit chunks with nine-bit indices
estimated 46,129 bytes including an allowance for dictionary literals.
Estimate about 80 KB of mask savings before decoder and proof changes.

## Worked argument

Read the low 54 bits first. The 511 most frequent chunks receive codes
0 through 510. Code 511 precedes a literal 54-bit chunk. Append a single
high sentinel bit to delimit the last code, even if the last index is zero.
The radix-85 text represents this integer. Each iteration strips nine bits
and, on escape, another 54. Place the chunk at offset 54 times its ordinal.
After k steps the low 54k bits agree with the original by construction.
The sentinel leaves value one. The resulting numeral enters the unchanged
kernel checks. No proof depends on the dictionary being optimal.

For a slice of length n followed by one of length m, a range index j below
n+m belongs to the first if j<n. Otherwise the second index is j-n<m and
(lo+n)+(j-n)=lo+j. Joining from the right therefore proves the full slice
from zero through eight. Restrict this to each singleton using fits_at.
The same singleton supplies coherent_of_fits and slice_of_fits, with the
latter bound following from membership in Fin 9. The separate wide check
is unchanged. The existing layer bound and replay statements follow with
the same parameters.

## Replay

Run `python3 tools/replay_notes.py width_run_packing` to execute
`docs/reduction/scripts/width_run_packing.py`. Measured by reading the
packed literals and hashing the original filename and hexadecimal token
in filename order, the baseline and replay SHA-256 agree at
`5178e343a7ca6ce05c490b12b3474011f7553b07b5ae6ccede30119a4978cadc`.

Measured replay output

```
198 masks, 37955 payload bytes, 4599 dictionary bytes
```

Including ShrinkMaskCut2752, the file lengths decrease from 857,457 to
551,909 bytes, a measured saving of 305,548 raw bytes. The isolated Lean
probe compared all 198 decoded numerals with the originals by reflexivity.
Generate those checks against the built module with the script's
`--lean` flag. All 20 distinct partitions elaborated in an isolated test
using the original slice definition and the two existing bridge lemmas as
parameters. This leaves project elaboration and resource limits open.

The bundle merge at fd9c27ff7 uses a colon in place of the hyphen in
the dictionary, payloads and radix alphabet. That substitution preserves
each digit index. The repeated replay and isolated kernel check measured
the same digest and all 198 equalities again.
