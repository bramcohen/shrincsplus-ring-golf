# Mixed differences for the dated prices

In Uniform2752RetainedDated on 54f42f48c keep the nine endpoints
in their original order. For each take 72 words in increasing j,
false before true, including all four unsupported true cases.
The words contain 46 fields of width 16. Restricting to 44 fields
would lose the last two. For instance endpoint one, j zero, false
ends with 1611 and 1619.

For each word a and corresponding previous endpoint word b, let
d(i) be the integer difference a(i) minus b(i) at field i. Initially
b is zero. Encode v(i) = d(i) minus d(i−1), with d(−1) zero.
Work from the low end. Zero uses a zero bit. Otherwise emit a one,
a two-bit width index for widths 1,3,6,12, then the unsigned code
2(|v|−1) plus the sign bit (one for negative) in that width.
The smallest fitting width is selected independently at every step.

Use the Recorded namespace. The decoder has types

```lean
private def readDate : Nat → Nat → Nat → Nat → Nat
private def decodeDate (z base : Nat) : Nat := readDate 46 z base 0

def datedRow1 (j : Nat) (b : Bool) : Nat := prices1.getD (2*j+b.toNat) 0
```

After i fields the remaining code starts at field i, the base has
shifted by 16i and the accumulator equals d(i−1) modulo 65536.
For a nonzero field, divide the payload by two and add one to
recover the magnitude. Negation uses 65536 minus that magnitude.
It fits since the largest magnitude is 2048. Add to the accumulator
and reduce. This gives d(i) modulo 65536 also for the zero code.
Adding the current base and reducing now gives a(i) exactly by its
field bound. Recurse with the next code and shifted base, multiply
the resulting tail by 65536 and add the recovered field. Induction
on endpoints and then fields reconstructs all 648 words exactly.
Indices beyond 35 select zero by getD. Keep the existing endpoint
fallback, dated, window and dated_le.

The generator generators/DatedDifference2752.py checks 29,808
fields by reconstructing whole words and checking code exhaustion.
It emits nine pairs of declarations using eval% on List.zipWith
decodeDate over 72 codes and the previous prices, initially 72 zeros.
The 23,457 emitted bytes have SHA256
`9a2623bd573f7c6ae54953be6241cc026e70d445169f1b4b08b30233a7c83e7d`.
This only changes proposals. Keep all arithmetic and price checks.
