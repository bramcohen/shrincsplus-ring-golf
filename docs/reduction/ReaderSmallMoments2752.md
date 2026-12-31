# A quadratic table for the wide SmallV dots

W19.25 targets the 28 SmallV modules at 315d20a4c. The input
is the next word t decoded into n+1 natural numbers. Put
X = 12321, Y = 10000. Work in Uniform2754.Small.Packed.

## Statements for transcription

The following use the existing dot and wide. The first describes
a pure row step and the second the step between two mixed rows.

```lean
theorem pure_step (t : ℕ → ℕ) (k : ℕ) (hk : k+1 ≤ 28) :
    dot (wide 0 0 (k+1) 0) t (k+1) =
      dot (wide 0 0 k 0)
        (fun i => 15*12321*t i + 10000*t (i+1)) k

theorem mixed_step (t : ℕ → ℕ) (a b k m : ℕ)
    (hab : a+b ≤ 96) (hn : k+m+1 ≤ 28) :
    dot (wide a b k (m+1)) t (k+m+1) +
        15*b*12321 * dot (wide a b k m) t (k+m) =
      b * dot (wide a b (k+1) m) t (k+1+m) +
        a*12321 * dot (wide a b k m) t (k+m)
```

## Proof

For a polynomial P over the naturals of degree at most d let
L_d(P,t) be the sum of coeff(P,i) t(i) X^(d−i) Y^i over i ≤ d.
This function is additive and respects scaling in P by a natural.
By wide_eq and totalNeq the wide dot at k,m equals
L_{k+m}((15+Z)^k (a+bZ)^m,t), with Z the indeterminate.

For the pure step take P=(15+Z)^k. Expand (15+Z)P.
The 15P part has its last summand zero since coeff(P,k+1)=0.
For ZP discard index zero and shift each index i+1 back to i.
Both sums now run from zero through k. The first contributes
15 X times the old summand and the second contributes Y times
the old summand with t(i+1) in place of t(i). This is pure_step.
The same last-coefficient argument gives
L_{d+1}(P,t)=X L_d(P,t) for any P of degree at most d.

For the mixed step set P=(15+Z)^k (a+bZ)^m and d=k+m.
The polynomial identity

    (a+bZ)P + 15b P = b(15+Z)P + a P

holds over the naturals by distributivity. Apply L_{d+1},
using the preceding degree bound on the two terms containing
only P. Reassociate k+1+m and k+(m+1) to the same degree.
This proves mixed_step, including a=b=0. In particular the
right side dominates the correction term. Truncated subtraction
after forming the whole right side is exact.

## Table invariant and use

Skip the table when n ≤ 8. Otherwise iterate the pure step on
the vector t, each time shrinking the length by one and recording
its first element. Start by recording t(0). After k steps element
i is the pure dot of order k against the shifted vector t(i+·)
for i+k ≤ n. Induct by applying pure_step repeatedly to that
shifted vector, since the shift commutes with the vector update.
This constructs D(k,0) for all k ≤ n. From the vector for m form
the shorter vector for m+1 by

    D(k,m+1) = b D(k+1,m) + a X D(k,m) − 15b X D(k,m).

Induct on m using mixed_step to get the wide dot at every
k+m ≤ n. Here a = 24(4−skip)−b and b = 16−2^skip. The five
pairs in skip order are (81,15),(58,14),(36,12),(16,8),(0,0).
All have sum at most 96 and 15b ≥ a, so the pilot combines
the last two terms as one subtraction. It is essential to
compute the wide table **also at degree eight and below**.
The boundary values used by mixed_step need not be the
low-table masses.

Use a strict table of rows once per block in generation and
in an alternative check. Select D only for k+m > 8. Otherwise
retain the original low dot. Apply exactly the old ceilDiv and
denominator after that choice. The values equal raw pointwise
for m ≤ n−k, so every field comparison and every term in word
agrees, by totalNeq and n−k−j ≤ n−k. Thus rowCheck agrees for
each k ≤ n, hence block agrees by List.all_eq_true. Transport
the alternative checks to test before Series.split. This retains
the original price and mass theorems unchanged.

## Pilot and price

Run scripts/ReaderSmallMoments2752.py. It reads the tagged low
table and all 28 terminal words and follows the actual 588 calls
of deriveWord. It compared 72030 wide dots exactly and checked
the row field and growth bounds. The resulting LF-delimited
word digest is 83d32ad8189b1f37c327111c24b038369f40c3e78ef1c3d0fd32331521e95db1.
The direct formula visits 1278900 summands. The alternative
uses 82740 pure and 82740 mixed updates, including the entire
low triangle. Counts are for one traversal and say nothing
about kernel sharing. Keep the table outside individual field
calls and measure reduction, memory and total checking time.
Budget +14000 source bytes for construction, proofs and calls,
0 μG, and zero CPU credit pending a queued pilot. Risk is high
if reduction repeatedly rebuilds the table. Do not combine with
a proposal replacing the same wide traversal.
