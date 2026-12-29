# Direct reversed front word for the tariff correlation

## Approach and estimate

Products.corr needs the reversed front polynomial, not its individual
coefficients. Products.front obtains each coefficient through the
branching liftPoly recurrence. Evaluate the reversed polynomial at
the chosen radix in closed form. The test in
scripts/RetainReverseFront2752.py matches 870 evaluations at one and
at large powers of two on synthetic rows for every D+a ≤ 28.

## Proof

Write M = D+a. At fixed mask v and fresh count i, the input has
coefficients B(v,i,y) through degree D+i. Its contribution to the
front is multiplied by the falling factorial a descending i and
by (2048+8X)^(a−i). Reversing through degree M turns the last
factor into (2048X+8)^(a−i). This works even when the leading
coefficient vanishes. Explicitly, at R the required integer is

    ∑_{i=0}^a (a descending i) (2048R+8)^(a−i)
        ∑_{y=0}^{D+i} B(v,i,y) R^(D+i−y).

For the Lean proof take g(y) = R^(M−y) and shift zero in front_dot.
For n+y ≤ M the recurrence for sleepy at (n,n,y) gives
R^(M−n−y) (2048R+8)^n. At the successor the first child has one
additional power of R and the second has the same power as the
parent. This proves the formula by induction. Substitute n = a−i.
The support bound makes M−n−y = D+i−y throughout the sum.
Pull the common factor through the inner sum.

At R = 1 the expression is the sum needed by stride. At R = 2^b
it is the packed reversed front word, by reflecting the finite
sum and using the power product law. Use these two equalities in
the definitions of product and corr. They leave the rear word,
radix, product and every digit read unchanged, before any ceiling.

Consequently substituting this correlation inside column, tariffNum
and the guarded branch of factored preserves the entire score. The
other branch retains priceTables. This substitution requires no
additional conditions on the ticket or rank inputs.

## Kernel cost

There are (a+1)(D+1)+a(a+1)/2 ticket reads per evaluation, at most
435 for M ≤ 28. Use the same tickets at both evaluation points.
A single inner sum uses Horner evaluation or directly shifts the
ticket by the corresponding bit offset. No intermediate corrected
front coefficient is evaluated. The proof uses a single induction
on the shift depth and a single finite reindexing, with no numerical
price reduction. At a depth of 28 the original recurrence at degree
28 would branch into 2^28 leaves without sharing.
