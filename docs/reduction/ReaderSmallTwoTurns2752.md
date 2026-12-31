# A sign certificate for the last 160 SmallV rows

W19.32 is incremental to W19.30 and W19.31. Keep the notation
from ReaderSmallTurn2752 and take N=n+1. Work with integer
sequences. Assume 0 < p ≤ 4q and q > 0. The guard for the
remaining rows is that no three input differences s in strictly
increasing positions have signs negative, positive, negative.
Zeros are ignored.

## Statement for transcription

Inside Uniform2754.Small.Packed, with slope from W19.31:

```lean
def noValleyTriple (m : ℕ) (v : ℕ → ℤ) : Prop :=
  ∀ i j k, i < j → j < k → k < m →
    v i < 0 → 0 < v j → 0 ≤ v k

theorem slope_triple (p q n : ℕ) (f : ℕ → ℕ)
    (hp : 0 < p) (hb : p ≤ 4*q)
    (hs : noValleyTriple (n+1) (fun i =>
      (↑(100*q*mix 4 1 f i) : ℤ) - (↑(111*mix p q f i) : ℤ))) :
    noValleyTriple (n+1) (slope p q (n+1) f)
```

## Proof by two triangular transformations

A simultaneous update replacing each entry in a suffix by a
nonnegative linear combination of itself and its predecessor
preserves the guard. For a strictly signed output at i choose
an input with that same strict sign at i or i−1, using i on
the unchanged prefix. Witnesses for three increasing outputs
are weakly ordered, and opposite signs on consecutive witnesses
force strict order. Thus a forbidden output would give a
forbidden input. Reversal also preserves the guard because
the forbidden signs are symmetric. So does multiplying each
entry by its own nonnegative scalar.

First compute h_j=(A^j s)(0) for 0≤j≤n. Start with s and
for r from 1 to n simultaneously update all i≥r by

    v_i ← v_{i−1} + 4 v_i.

After step r each i≥r contains (A^r s)(i−r), by induction
using A=I+4E with E the forward shift. The entry at r is
now h_r and stays fixed. The zeroth entry remains h_0.

Set c=4q−p and start the second transformation with
z_i=c^i h_{n−i}. For r from 1 to n simultaneously update
all i≥r by

    v_i ← p v_{i−1} + v_i.

After r steps each i≥r contains
∑_{k=0}^r binom(r,k) p^(r−k) z_{i−r+k}, by Pascal's identity
including the two edge terms. The completed entry j is

    ∑_{k=0}^j binom(j,k) p^(j−k) c^k h_{n−k}
      = ((pA+cI)^j A^(n−j) s)(0)
      = 4^j Δ_{n−j}.

Here pA+cI=4Q and Δ_w=(Q^(n−w) A^w s)(0). The first equality
uses the binomial theorem for commuting operators, or induction
by the same Pascal recurrence. Reversing and cancelling the
positive factors preserves strict signs. This proves slope_triple.
The proof also shows that h_j≥0 for all j implies Δ_w≥0 for
all w, even without the input sign guard.

## Small checks

The transformations are proof devices. A checker need not
compute the second transformation. Use the following hints
and check every indicated condition, falling back to the
original comparisons if a hint fails.

* For 0<r<N with Δ_{r−1}>0 and Δ_r<0, every earlier slope is
  nonnegative by the forbidden triple. After r no positive
  slope can be followed by a negative slope, using Δ_r as
  first witness. Thus the maximum is at r or N. Check both
  prices and both slopes using indices r−1,r,r+1,N.
* If Δ_0<0 the entire row decreases and then increases in
  the weak sense. Compare both endpoints and check that
  slope using indices 0,1,N.
* If all heads h_j are nonnegative the maximum is at N.
  Check the heads by the first transformation and compare
  just that endpoint. This branch adds small arithmetic
  updates and avoids large selection products.

All slope tests use unrounded costs. As in W19.31 the exact
maximum suffices after ceiling, and all original growth and
field checks remain. A test of the signs of the two endpoint
slopes alone would not justify the last branch, since the
guard permits a negative interval between positive slopes.

## Price and evidence

The extended scripts/ReaderSmallDiagonal2752.py uses the
315d20a4c inputs and checks every transformed entry against
the direct slope multiplied by its stated power of four.
All 160 remaining rows passed a certificate.

| Case | Rows | Further selection expressions saved |
|---|---:|---:|
| Strict local peak | 77 | 1752 |
| Negative first slope | 13 | 283 |
| Nonnegative heads | 70 | 1669 |

The saving of 3704 expressions leaves 9199 of 80892 positive
date expressions after W19.30–32. The counts describe checking
with supplied hints, not the cost of finding them. Budget
+15000 B incremental for the common proof, checking and hints,
0 μG and zero CPU credit before measurement. Risk is high
because proving the transformation and evaluating the heads
may outweigh the benefit. Exclude any overlapping diagonal
sweep credit.
