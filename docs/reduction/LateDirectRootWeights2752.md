# RP-2. Interior maxima for the installed LateDirect root weights

The shaped page comparison and the root comparison
are separate. This note gives an exact upper
envelope for the degree-dependent binomial part
of the existing root comparison.

## Normalize the installed expression

Fix a width u in {16,32,64} and let n = i.val+1
with 7 ≤ n ≤ 28. Let Xₙ(r) be the proposed natural
page-zero tick for origin r. Give page values the
existing factor Mₙ = 2^(38n−151). The root numerator
is

    Mₙ · Σ_{r=0..n} choose(n,r) · (u−1)^(n−r) · Xₙ(r).

In directFee the denominator of that numerator is

    u^n · 4096^n · 4 · 32400^(n+1) · 2^72 · 2048^n.

Set beta = 32768/(32400u) and p = beta·(u−1).
Cancel the powers common to these expressions.
The contribution to directFee becomes

    scale(k,i) · Load.unitCap(k) / (4 · 32400 · 2^223)
      · Σ_{r=0..n} beta^r · choose(n,r) · p^(n−r) · Xₙ(r).

In particular, the separate nonnegative
scale(k,i) factor is preserved. It uses the
existing per-degree load data and is not
assumed to be geometric.

## Exact maxima of each weight

For 0 < p < 1 and a fixed r, put
F(n) = choose(n,r)·p^(n−r) for n ≥ r and zero
below r. Consecutive positive terms satisfy

    F(n+1)/F(n) = p·(n+1)/(n+1−r).

This is at least one precisely when
(1−p)(n+1) ≤ r. It follows that F increases
weakly through m = floor(r/(1−p)) and
decreases after m. At an integral crossing
the adjacent equal terms cause no ambiguity.
For an interval [a,b], the maximum is
attained at m clamped to [a,b]. This also
works if b < r, since every term is zero.

For the installed widths the p values are
128/135, 1984/2025 and 224/225. Hence within
the supported range 7 through 28:

- Origin zero attains its maximum at the
  lower endpoint for every width.
- At width 16, origin one may attain its
  maximum inside the interval, at degree 19.
- Every other positive origin attains a
  maximum at the upper endpoint. For width
  16 this follows from m ≥ 38 for r ≥ 2.
  The first positive-origin maxima for
  widths 32 and 64 are at 49 and 225.

For any group interval, keep the exact
scale(k,i) per degree or separately verify
its whole-interval maximum. If the page
certificate supplies Xₙ(r) ≤ X(r), replace
each F(n) by its proved maximum and use
X(r) in the sum. All remaining multipliers
are nonnegative, so this gives a valid
common normalized root bound. One check of
the root bound per interval is sufficient
when the scale bound and the consumer
budget are valid on the whole interval.

This proves a part of the common-degree
comparison without an assumption about
the interior binomial weights. The maxima
may occur at different degrees, so summing
them can raise the proposed upper bound.
Whether it passes the original allocation
is a separate numerical check. The proof
also needs the shaped page comparison and
the invoice bound for all interior degrees.
No extra size or margin credit is assigned
to the root calculation alone.
