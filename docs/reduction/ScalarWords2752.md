# Packed continuations and local range proofs

Use [ScalarSuffix](ScalarSuffix2752.md) at 6263f64d0. Keep the
33 retained cells and the original range boundaries. This replaces
the complete SourceStructure row 7 and suffix **source estimates**.
It preserves the mathematical sharing in the suffix argument.
G1, price 0 μG, an additional 90000 B saved beyond both estimates.
Allow +100 worker seconds for a pilot. High resource risk.

## Representation

For each retained row choose w equal to the largest bit length,
with minimum one. Store N = ∑ i < q+1, T(i) 2^(wi) as one hex
natural and read by shifting right wi bits then masking to w bits.
Use one match on b returning the row's lookup, with default zero.
Width 32 at b ≥ 5 delegates to the same q at width 16. Each word
in the replay fits 7000 bits. Do not regenerate words inside the
selector or within each query.

A sufficient extraction lemma in the Product namespace is

```lean
theorem scalarRead (f : ℕ → ℕ) (n w i : ℕ)
    (bound : ∀ j < n, f j < 2^w) (hi : i < n) :
    ((∑ j ∈ Finset.range n, f j * (2^w)^j) / (2^w)^i) % (2^w) = f i
```

Set R=2^w. Write the length n+1 encoding as f 0 + R times
the encoding of j ↦ f (j+1) of length n by sum_range_succ'.
The head is below R, so the remainder gives it, while the
quotient by R is precisely the tail. For i+1 combine that
division with division by R^i and apply induction on n to the
tail. The empty case has no valid i. By the same induction
the word is less than R^n, hence queries beyond the range give
zero. Nat.shiftRight_eq_div_pow and pow_mul identify the quotient,
and masking by 2^w−1 gives the remainder. Equivalently use the
existing ChainCompact.read_field and Radix.encode transport in
ReaderStride2752. No equality to the development table needs to
be assumed. Check the seed, all backward steps, roots and radii
on the packed functions. Sharing at b ≥ 5 is still by definition.

## Keeping the same five cuts

For the large cells keep the part predicate p and the sorted
cut list [2,5,9,15,q+1]. In the existing application of
CellCommon.checkRange_of_cuts, replace each of the five private
proof references by a local `by decide +kernel` in that position.
The expected types are the five original checkRange propositions
by unfolding CutsOK. Its last field is True. The joining theorem
returns the check over [0,q+1), and ProductCuts2752.scalarAllOfRange
converts that to the same List.all result. Remove only private
theorems thereby eliminated and their reports. Keep every block
theorem and its report. Use the suffix transport for repeated
blocks if desired, with no extra size credit. Do not remove a
private declaration with another consumer. The check count and
interval lengths are unchanged. Combining decisions in a single
declaration can increase peak memory or exhaust heartbeats even
if each individual decision succeeds.

## Reproduction and reserve

Run `python3 -I -B docs/reduction/scripts/ScalarWords2752.py SIZES SRC626`
with the frozen S sizes.tsv. The 73 selected files match their S
sizes and total 1440662 B. The script checks all 5697 retained
entries, the first out-of-range lookup of each row and all shared
suffix equalities. Digest of the 298 packed row records
e6447ad48cbec1ad303d3ca41ff55cdc9406e519c614d30a760a502abfaa9d00.

| Change | Old B | Replacement allowance | Saving B |
|---|---:|---:|---:|
| 33 valT trees | 1080528 | 279182 hex + 60 per row + 200 per cell | 776866 |
| 990 private checks and reports | 98982 + 28998 | 24 per local proof | 104220 |

No credit for removed references, imports, narrative or namespaces.
Of 881086 B reserve 39086 B for the shared reader, suffix wiring,
reports and escapes. This leaves 842000 B in place of 607000 and
145000. The extra 90000 B depends on both changes. If the lookup
or local proofs are slow retain the earlier suffix model. Even
one extra second for each ten private checks would exhaust almost
all the pilot allowance. Time the kernel and replay together.

SRC626 is the src directory at 6263f64d0.
