# Transpose the 22 replay loads before compression

Use the WidthRun definitions at 027fe2d842. At each b=2..10 take
the 4,374 positions in increasing bit order. For one position read
the 22 choices at q=7..28, with q=7 in the low bit. Of these 39,366
columns, 39,306 are suffixes, including 25,631 empty and 3,947 full.
The other 60 all have b=3. Exactly 38 occur at q=7 alone, 16 at q=8
alone and 6 at q=9 alone. This refutes an unconditional monotonicity
claim for the old masks. A single switch index cannot represent them.

## Code

Number the nonempty suffixes by their starting offset 0..21, the empty
column by 22 and the singletons by 23..25. In the following statement
i is the offset q−7. Use namespace Alias29.PairLite.Tape.P1.

```lean
def enabled (j i : Nat) : Bool :=
  if j < 22 then decide (j ≤ i) else decide (23 ≤ j ∧ i = j-23)

theorem enabled_suffix (i j : Nat) (h : j < 22) :
    enabled j i = true ↔ j ≤ i

theorem enabled_empty (i : Nat) : enabled 22 i = false

theorem enabled_single (i j : Nat) (h : 23 ≤ j) :
    enabled j i = true ↔ i = j-23
```

Split the conditional. In the suffix case the comparison is precisely
the first branch. At 22 both guards are false. Above 22 the first guard
is false and the lower bound in the second branch holds, leaving equality.

Write three little-endian words independently padded to whole bytes.

| Word | Count | Bits each | Bytes |
|---|---:|---:|---:|
| Column differs from 22 | 39,366 | 1 | 4,921 |
| Among those, differs from 0 | 13,735 | 1 | 1,717 |
| Remaining codes | 9,788 | 5 | 6,118 |

Scan from b=2 and position zero. Before each column the second cursor
counts nonempty columns already processed, and the third counts those
that also differ from the full suffix. This is true initially. A zero
first flag returns 22 without moving either cursor. A one consumes the
next second flag, returning 0 if it is zero and otherwise consuming the
next five-bit code. Each case preserves both counts and recovers the
original code. The offsets are distinct because the three words were
padded separately. Reconstruct the bit at position i of stage b by
applying enabled to that column and q−7. Summing selected powers of two
recovers the mask since all positions are distinct and below 4,374.

## Finite check

Run `python3 -I -B generators/replay_masks_2752.py`. On the reference
source it checks the stage dimensions, classification, cursors and all
198 reconstructed mask values, containing 202,493 set bits. The shared
image stream encoder uses 13,913 ASCII bytes with SHA256
dcc38288c4bf23da10ac8887b53ec7e7039464cca70e6e5473c7fba808eee6d1.
This saves 20,221 B against compressing the two raw mask halves in
34,134 B. Reserve 2,500 B for the transpose and extraction helpers,
leaving 17,721 B conditional additional saving. The stored masks
only select the program. All the numerical opening checks still apply.
