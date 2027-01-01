# Factoring the fine mask sum before the center powers

W21.61 targets LateDirectPrefix1 through LateDirectPrefix5 at
b8ee8499f. Scope excludes Prefix0 and every pooled check, including
W17.GM, W22.T5 and W21.60. Keep LateDirectBankRows.column and the
original rate table. Call the proposed Boolean implementation
fineTest, in Uniform2754.LateProduct.Fast.Bank.

~~~lean
theorem fine_sound (table : Table) (f e l : Nat) (i : Bool)
    (lo : 1 ≤ f) (hi : f ≤ 5) (small : e+l ≤ 10)
    (ok : fineTest table f e l i = true) :
    column table f e l i = true
~~~

## Separating the two mask sums

Let S = starts (width f) (block f), R = 2^224, B = R^11,
K = 10−(e+l). Use the support points of FastEnd.fastMass with
multiplicity as in ReaderMoment2752. For one point write p and h
for the low and high sums of eligible offers at v = false, with
indices below S excluded. Use p′, h′ at v = true. The last two
offers depend only on z,w, so zeroing the other coordinates in
Ten.gather makes no change. Write C for PairLite.center at R.

For a flag b set σ(b,x) = signAxis b (decide (x ≤ cap)).
For j = 0,1,2,3 let rⱼ(b) be reserve b (decide (j < S)) at the
false offer. Write

    D = r₀(i)
    A(a) = σ(a,x) r₁(a)
    G(c) = σ(c,y) r₂(c)
    H(r) = σ(r,z) r₃(r)
    V(x,n,j) = fall n j * x^(n−j).

If j > n the falling product contains zero, so V vanishes even
at x = 0. Exponents use natural subtraction throughout. Put
t = 2*i.toNat and use 0 and 1 for false and true. Form the integers

    P = D [A(0) V(p,e,t) + A(1) V(p,e,t+2)]
    Q = G(0) H(0) V(h,l,0)
        + [G(1) H(0) + G(0) H(1)] V(h,l,2)
        + G(1) H(1) V(h,l,4)
    J = if i then 0 else 2 A(0) G(0) H(0)
    X = J p^e h^l
    Y = J p′^e h′^l.

The three tag numerators before the final axis, multiplicity and
geometric factor are exactly

    4Y,    2(X−Y),    P Q−X.

Indeed Box.side is a sum with sign σ by splitting the ten
indices at cap+1. Distribute the four nested sums. For each fixed
point the falling factors and reserves in Ten.gather separate
into the bit a and the bits c,r. Expanding P Q therefore gives
all eight false-offer terms. The unique empty mask occurs only
when i is false, and each unmarked reserve is 2 regardless of
the offer. Its false contribution is X and its true contribution
is Y. Ten.quote keeps only the empty mask for tags zero and one
and exactly the other terms for tag two. This proves the three
expressions, including zero powers and the early exits at zero
mass, zero fall or zero reserve.

## Extracting digits

For each tag multiply by the point multiplicity. Maintain two
signed lists of length K+1 according to w ≤ cap. Add successive
products by C, starting at exponent zero and skipping a zero tail.
For output true take the inside list. For false subtract the
inside list from the outside list. This is exactly σ(o,w).
The component at k is the signed sum of the coefficients times
C^k, by induction on points.

Ten.geom C (10−e) is the sum of (BC)^k through 10−e. For C = 0
the constant survives. Otherwise BC > 1 and multiplication by
BC−1 telescopes the sum to the numerator of the exact quotient.
Since K ≤ 10−e, all terms beyond K vanish modulo B^(K+1), even
for signed contributions. Check each final component z satisfies
0 ≤ z < B before extraction. The sum of B^k z for k from zero
through K lies in [0,B^(K+1)), by induction separating the first
cell and bounding the tail. Thus it is exactly Ten.eval after
the signed remainder and conversion to Nat. A negative intermediate
component must never be clamped.

Shift by 224s within the selected component and mask the low 224
bits. This equals Bank.digit since 2464 = 11·224. Use the tag
zero digit for the first comparison. Add the tag one and tag two
digits only after their separate extractions for the second.
Induct on s for Bank.check and then k for every. This proves
fine_sound. Apply it under the old every over l, with the original
e and i fixed, to retain all the row statements.

## Independent check and sensitivity

Run `python3 -I -B docs/reduction/scripts/ReaderFine2752.py`.
It imports only Python helpers from ReaderMoment2752 in addition
to standard libraries. It checks the thresholds of the existing
detailTable, including the offset for the 29 opening rows. At
every 97th point that reaches the factor computation it also
checks the numerator identity by direct enumeration of all masks.

| Family | Nonzero center advances | Checked tag fields | Rate inequalities |
|---|---|---|---|
| 1 | 89728 | 3432 | 19448 |
| 2 | 101563 | 3432 | 19448 |
| 3 | 426364 | 3432 | 19448 |
| 4 | 1100909 | 3432 | 19448 |
| 5 | 938981 | 3432 | 19448 |

All 17160 field bounds and 97240 inequalities passed in Python.
The 660 input columns use 2657545 center multiplications.
No Lean result or memory measurement is available.

Reserve 27000 B for the factorization, field check and soundness
proof at zero μG. LateDirectRateCache reports 491.69 elapsed
seconds total for these five modules. Under the same hypothetical
two-pass proxy as W17.GM, displacing one quarter gives 245.845
seconds. Charge 95.845 seconds for the replacement including
53.151 seconds at 20 μs per center advance and 42.694 seconds
for the other changes. Net sensitivity −150 CPU seconds, with a
loss of 95.845 seconds if no old work disappears. Test family 4
with kernel replay before assigning savings. Preserve the power
bounds and check peak memory. No launch savings or credit for
the opening or pooled families.
