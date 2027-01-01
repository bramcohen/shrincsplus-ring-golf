# Sparse path rows for the 37-site probes

In the Repair namespace of Uniform2754OutsideTripleDepleteWholeProbe,
use the following unchanged contract for the missing InteriorPacked
module. Keep the existing definitions relevantAt, childrenAt,
pathRadix, packedPaths and packedOK.

```lean
def packedLookup (p b : ℕ) : ℕ
theorem interiorPacked : ∀ b : Fin 62, packedOK b.val = true
```

For each probe a from 61 down to zero, prepend row p = a+1. Generate
the tokens (i,x) for i below ten and x from 0 through 2^i. Write
l = (2x−1)2^(9−i) in signed integers and z = ceil((2x+1)2^(9−i)/16).
The relevant list R(a) keeps tokens satisfying l < 16a+37 and a < z.
The row stores each distinct z of R(a) below 62 as a key b.
The value at b is

    2^174 times the sum over (l,t) in R(b) with 16a+37 ≤ l
    of the lookup in row b+1 at t.

Count repeated tokens in the sum. Only keys of the outer row are
deduplicated. Lookups at t ≥ 62 always return one. An absent smaller
key returns zero. The empty tail suffices for a = 61.

Proof by descending induction on a. Since b > a the tail starting
at row a+2 contains row b+1 at offset b−a−1. Every summand has
a valid tail lookup by construction of the keys for R(b), or takes
the terminal branch. As t > b > a, the condition that the token
misses a is exactly 16a+37 ≤ l. Thus the sum runs over childrenAt
b (a+1). The multiplier is 64^29. This proves the packedPaths
recurrence on each required key. Terminal keys agree by definition.
The maximum length of R is 46 by enumeration. Check both obligations
again with decide +kernel on packedOK. The proposed data are only
inputs to this test.

Run scripts/OutsidePaths2752.py on the frozen
Uniform2754OutsideStoredInteriorPacked.lean. It decodes all field
tags including reused words. The 424 stored keys and all values
agree. SHA256 of sorted lines p, b and lowercase hex value separated
by single spaces with final newlines is
`a27812f95e5facd73747016bfe1cc3eec5ded7ebe30f5e657c9700756a56d04c`.
Only charge against the stored allocation if it is displaced in the
linked route. The InteriorFuture variant has a separate namespace.
