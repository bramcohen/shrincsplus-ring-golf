# W19.64 Enclose the final HeaderTickets power by repeated squaring

Use W19.61's checked residue table with P = 2^208 and R = 2^40.
In the final branch of price let b be the value of B q u (32−2h−e) t.
The direct numerator still uses b^n, which can be large even when
the answer is small. Compute a pair of natural numbers by the
following recursion, with one recursive call per level.

    power b 0 = (P,P)
    power b 1 = (b·2^168,b·2^168)
    power b n =
      let (a,c) = power b (n/2)
      let (v,d) = if n is odd then (b,P·R) else (1,P)
      (floor(a²v/d), ceil(c²v/d))

Combine the optional odd multiplication with the squaring before
rounding. All denominators are powers of two. In Alias29.Header.Price
the exact invariant for the implementation is

    theorem power_bounds (b n : ℕ) :
        (power b n).1 * R^n ≤ P * b^n ∧
        P * b^n ≤ (power b n).2 * R^n

The bases follow by P = R·2^168. Write n = 2j+e with e zero or one.
In the induction step square the two nonnegative bounds at j, then
multiply by b^e. After division by P·R^e the bounds enclose
P·b^n/R^n when expressed as a ratio, since the old denominator
R^j is squared. Equivalently, for the lower integer L use

    L·P·R^e·R^(2j) ≤ a²·b^e·R^(2j) ≤ P²·b^n.

Cancel P > 0. Reverse both inequalities for the upper integer H
using c and the ceiling property. No lower bound on b is needed.

## Price check

Write r = s % 256, Q = s / 256 and use K from W19.61. Put J = K+1
for r positive and set K = J = P at r = 0. The exact real quantity
before rounding up is

    (b/R)^n · (R/lo)^r · 2^200 / 2^Q.

The invariant and the residue bounds give lower and upper endpoints
L·K / 2^(216+Q) and H·J / 2^(216+Q), since 2·208−200 = 216.
Return the common ceiling if the endpoints have equal ceilings.
Otherwise fall back to the exact original price. Ceiling monotonicity
proves equality in the accepted branch. In particular a straddled
integer cannot silently round in the wrong direction. Keep the large
power and divisions confined to the fallback. The public price_eq
statement and all ticket checks remain as in W19.61.

Run python3 -I -B docs/reduction/scripts/ReaderHeaderInterval2752.py.
The pilot checks both inequalities and the rounded endpoints against
each of the 3087 direct final-branch prices at 315d20a4c. Holding
the reciprocal precision at 208 bits, the power precisions 192,
200, 208, 216 and 224 require respectively 495, 153, 0, 0 and 0
fallbacks. At 208 bits the largest upper endpoint numerator H
before multiplying by J has 941 bits. This is an input observation,
not a bound used by the proof.

Reserve +6000 B incremental on W19.61 for the recursion, proof and
test. Model 0 μG and no CPU credit. Extra recursive kernel reduction
could cost more than the saved big integer operations. Compare the
same ticket checks including generation, memory and axiom prints
before adoption.
