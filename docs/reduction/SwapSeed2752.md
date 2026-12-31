# Small seed and six image fields

## Exclude the isolated TreeMul proposal

The d567274d44 caller Alias29TreePoly uses mulmod_spec, which is
absent from the 2870-byte replacement at 0204acfda. The missing
proof is in Alias29TreeMulRun (16618 bytes). The combined 19488
bytes exceed the old 18986 by 502 before repairing imports.
Keep the existing module. Do not credit the nominal 16116 cut.

## Small series

For Uniform2754SmallSeed at 7377c550e the stage interface stays

```lean
theorem split {z : ℕ → ℕ → ℕ} {n u b : ℕ}
    (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11)
    (l : checks n (lookup z) 16 0 5 = true)
    (m : checks n (lookup z) 32 0 5 = true)
    (r : checks n (lookup z) 64 0 5 = true)
    (t : checks n (lookup z) 16 5 6 = true) :
    test low n (lookup z) u b = true
```

Below five specialize the indicated check at b by cases on u.
Otherwise use t at b-5. Both lookup calls use 16 at b and b+1.
Unfold skip at b to remove width dependence. Then shape agrees,
so hist and denominator agree pointwise. Substitute in test.

The source table starts with a histogram of four digits plus one.
Along an axis of stride e traverse indices in increasing order.
Adding the previous cell when the digit is positive implements
a prefix sum by induction on that digit. After four axes each
cell counts the lower box. The forward difference pass subtracts
the next cell, still unmodified for this axis, with zero beyond
the upper boundary. At each resulting signed weight w the nested
loops accumulate w*x^k*y^m by induction on k and m. Extract the
256-bit lanes and place them at offsets 192*(9*m+i). This
describes the proposal computation. An independent replay matched
all 54 old decoded rows, including the three reused terminal
words. Recheck the original direct consumers against these rows.

## Image fields

Install Alias29Images at d94caa134 with ImageStreamFields2752
matching the installed fe02e3c46 codec. Decoding and re-encoding
the six little-endian fields matched 32120 bytes at d567274d44,
SHA-256 7dfa27a3bc69d80a6985e17bd01273a89a79b729fda4de3686e37577726d2928.
Keep all six public theorem statements, including

```lean
theorem sizes : (candidate.image .keygen).byteSize + (candidate.image .sign).byteSize +
    (candidate.image .verify).byteSize = 84200
```

List.ofFn gives the indicated unpack lengths for any field value.
The three component size facts give 6196 + 54248 + 23756 = 84200.
Rebuild Alias29Sections too because it packs these same code words.

## Isolated S18 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the Alias29Images group.
The reference change is 7d98e573f. Keep unrelated suppliers at
the parent revision. Probe the 10 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.

This isolated branch needs ImageStreamCodec2752 from e9a856d60.
Charge its 2640 bytes here. Share that charge once on a combined
branch. The decoder is unchanged and the generator can check the
selected stream separately. Retain the original caller statements.
