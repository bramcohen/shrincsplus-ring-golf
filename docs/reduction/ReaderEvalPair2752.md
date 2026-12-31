# Evaluate multi in two neighboring fields

W19.42 applies to FastRows.multi in the unmarked Alias29
checks at 315d20a4c. The formula is an integer specialization
of the two adjacent tent weights. It needs neither a list of
twelve bins nor a large power per bin.

## Transcription target in Alias29.FastRows

```lean
def pairValue (r f : ℕ) : ℕ :=
  if f = 0 then 0 else
    let t := Nat.log2 (r / f)
    let x := 2048*f
    let y := (2048*r) >>> t
    ((2*x-y) + ((y-x) <<< 136)) <<< (136*t)

theorem pairValue_eq (b f : ℕ) :
    pairValue (radix b) f = multi b f
```

This statement is unrestricted in f, so the checker needs no
extra count guard or table invariant.
Only replace the transform before quickDiff. Keep the original
zero extension of amountAt and the complete signed arithmetic.

## Proof

Write r=radix b, so 1≤r≤2025. If f=0 each bin is zero by
its first truncated difference. If f>r then r/f=0 in ℕ and
Nat.log2 0=0. The high difference 2048r−2048f truncates to
zero, and every bin at i≥1 has second difference zero because
4096r/2^i≤2048r. The low term is exactly bin zero.

For the remaining case 1≤f≤r, t=floor(log₂(r/f))
on the integer quotient satisfies

    2^t f ≤ r < 2^(t+1) f,     0 ≤ t ≤ 10.

Indeed apply the two bounding powers for the positive quotient
and multiply out by f, using the division remainder below f for
the strict upper bound. The cap follows since 2^11>2025.
Write x=2048f and D_i=2048r/2^i for i≤11. These divisions are
exact since 2048=2^11. Then y=D_t and x ≤ y < 2x.

* For i<t, D_i≥2y≥2x. The first truncated difference is zero,
  including the special definition at i=0.
* At i=t the first difference is 2x−y. For t>0 the other is
  2y−x, at least as large since y≥x. At t=0 only the first
  difference is used.
* At i=t+1 the second difference is y−x and the first is
  2x−y/2. The second is no larger since y≤2x and y is even.
* At i>t+1 the second truncated difference vanishes because
  2D_i≤y/2≤x.

Thus only the fields at t and t+1 remain. Convert acc to the
range sum by induction and factor 2^(136t) from the two
summands. This is pairValue. The two digits sum to x and each
is below 2^22, so the placement involves no carry. The case
f=r gives y=x and only the low field. The digit bound is needed
only in the grid range, not for the unrestricted equality.

## Pilot and cost

Run scripts/ReaderEvalPair2752.py. It compares whole integers
at every f from zero through r for r=255,1445,2025. The 3728
answers have transcript SHA256
6a339aa47bbb992153093d0c9eda5b6daea5df51a8744a6299ebdecb947ac899.
It also checks all 27218 grid cells in the four actual tables.
Of these, 13788 have positive count and 13784 have two nonzero
fields. On one traversal the original definition requests
326616 bin evaluations. The replacement needs 13788 nonzero
pair constructions plus the zero branches. Kernel sharing can
make the actual difference smaller.

Allow +4500 B for the helper, proof and use at the transform,
0 μG and zero CPU credit pending a queued pilot. Risk is medium
because normalization of log2 must be measured. This can be
used in the W19.38 or W19.39 table setup. Do not also count a
second setup saving if the same transformation is already
replaced. W21.51 candidate generation is a separate traversal.
