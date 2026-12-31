# Rebuild all four high profiles from 42 shared envelopes

W21.53 replaces SS8 after the correction in W21.52.
Save **550000 B** on S at zero μG, with 30 CPU s extra in the
planning model. Risk is high until checked in Lean. Against a
ledger still crediting SS8 the incremental saving is 259000 B.
Keep the actual low and wide definitions untouched.

## 1. Take the maximum before multiplying

Use the 315d20a4c snapshot of Alias29ContactsPairBare,
Alias29ContactsPairStride and the four Closed2752 profiles.
In both widths starts 16 b is zero. For d from 8 to 28 and
each Boolean i, compute one array V indexed by 3j+t, with
0 ≤ j ≤ d and 0 ≤ t < 3. Put Y = 2^384. Define

    C(e,t) = Bare.claim 0 d e false Y i t,
    V[3j+t] = max over 0 ≤ e ≤ d of ((C(e,t) >>> (384j)) mod Y).

Retain each C once for the d+1 projections. For each requested
k,b let s = 365+20(k+d), X = 2^s, r = (FastRows.radix b)^(k+d+1).
Return the pair

    A = 2 r 16^k ∑ h V[h],
    P = r (1+X) (15+X^6)^k ∑ h V[h] X^(2h).

Here each sum is over indices of V. As a Lean interface inside
Alias29.PairLite with the existing FastRows open, use

```lean
def highFromBase (b k d : Nat) (v : List Nat) : Nat × Nat :=
  let x := 2 ^ stride k d
  let r := (FastRows.radix b) ^ (k+d+1)
  (2*r*16^k*v.sum,
   r*(1+x)*(15+x^6)^k*v.foldr (fun a z => a+x^2*z) 0)
```

Use one materialized array per d,i with Mathlib eval% for
candidate data, and highFromBase with that array at each
supported k,b. Keep the original zero defaults. For 17 this
means k < 6, 8 ≤ d and k+d ≤ 17. For the new 28 rows use
k < 6, 8 ≤ d and 17 < k+d ≤ 28. Keep the 17 dispatcher in
the 28 data. The predicate above is for the explicit high
entries, before dispatch.

It would be wrong to assert that the witness equals the
componentwise maximum of fullEntry after multiplication.
For k=1,d=8,i=false at h=3, divide out r and take one of the
equal adjacent fields. The old witness is 240930359570628608.
Maximizing after multiplication gives 235843164048588800.
The maximizing e may differ between adjacent powers. Keeping
the order in the displayed formulas preserves the entire old
witness, including its slack.

## 2. Bounds and domination

Treat Y as an indeterminate. Let m be the number of active
Boolean slots in charge. The two falling factorials have total
order 2m, so a nonzero term has free degree at most d−2m.
The seats have degree at most m. The no-active tag-one
subtraction is coefficientwise nonnegative because changing v
from true to false increases only constant terms and the seats
there are constant. All claim coefficients are thus nonnegative,
of degree at most d. To bound their sum evaluate at 1. Each
U,V ≤ 128, each seat ≤ 2^14, the factorial product ≤ 28^8,
and there are at most 16 terms including the two choices of v.
For tag zero or one the multiplier is at most eight on a single
choice of the remaining slots. In every case the result is
less than 2^(100+7d). This is less than Y, so the digit
extractions are exact.

For a given e, interleaving the three polynomials with powers
1, X², X⁴ and substituting X⁶ for Y gives a coefficientwise
minorant of the interleaved maxima. Multiply by (15+X⁶)^k,
then by r and (1+X). These operations preserve the inequality.
Each occupied field is less than

    2^(100+7d+4k+11(k+d+1)),

since the sum of the multiplying coefficients is 16^k before
radix scaling and adjacent duplication uses disjoint positions.
The exponent is strictly below s−1, so there are no carries.
There are at most 6(k+d+1) fields. Their sum is A by evaluation
at one. The resulting packed polynomial dominates each e,
as required by coversMatrix. Keep coversMatrix and all downstream
checks regardless of this argument.

## 3. Exact replay and resources

Run `python3 -I -B docs/reduction/scripts/ReaderHighGenerate2752.py`.
The script implements the eight choices of the remaining three
slots, both v values, falling factorials, free powers and tag
weights. It independently decodes each old restore call. It
checks the full key set and both integers of all 444 pairs,
including all 26868 half-row fields by uniqueness of base-X
expansion. Result SHA256 of the comparison lines is
`12a13ba60c2a0628810ad88cece0e35f28ffce8738ff83e227ca2a911aee350b`.
The 42 bases have 2394 entries, maximum width 221 bits.

The restore lines alone cost 584489 B. Reserve 34489 B for
the helper, materialization, dispatch and overlap with other
cuts. Keep the existing check statements and compare the
original pairs in a separate migration audit. Do not charge
or credit another substitution of capital and slab.

The CPU sensitivity allows 5 ms for each of 2394 claims,
0.1 ms for each of 50106 projections and 25 ms for each of
444 expansions, totaling 28.0806 s before rounding up to 30.
This assumes one computation of each item. Repeated reduction
in the downstream runs could dominate. A variant materializes
the 444 pairs themselves as candidate data to avoid repeated
folds. The binary P payload is 4993831 B before object overhead.
That variant has no extra source or CPU credit and needs
separate peak and artifact accounting. Pilot 28B7 high checks
and a complete downstream Run. These timings are unmeasured.
