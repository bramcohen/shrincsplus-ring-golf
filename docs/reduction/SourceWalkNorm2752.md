# A row bound of 5/4 and a backward absolute grid for the Walk

Here is a load-independent majorant for blocks 1 through 6.
It bounds the infinity norm on continuations after dividing by
the stage unit. It covers both the original Walk and the absorbing
class in [AgeTail](SourceAgeTail2752.md). It does not use the
last tariff as a bounded function. As an application we get a
uniform backward precision with a budget estimate against all 69
published width prices.

## Row mass

Write R for the book radix, D for the stage denominator, and
normalize by D^q 8 (16R)^(q+1). For n=e+l the normalized admission
sum is bounded by

    a_n = [X^n] product_{w in W} (1+wX/2048).

Here W has length 28. For an ordinary state use (8,5,4,3) followed
by twos, since the two y badges have weights at most 8,4 and the
two z badges at most 5,3 after setting E=H=X. Ordinary positions
have weight at most 2. Unused positions may be inserted. For
the absorbing class use (8,8,4,4) followed by twos instead.

Read the survivor polynomial at 1 after isolating its coefficients.
For each fixed reservation mask, the two h values in a narrow
row use disjoint exact projections (the fourth output coordinate
differs). Their sum is bounded by the unrestricted projection,
separately for the full and thin versions. This is the positive
decomposition of natTotal, before applying the gate, which may
only discard terms. For n>5 both h may use the open value and
we pay twice. Use the four open offers of PairLite. At 1 each
is ≤64R in the full version and ≤32R in the thin version. For
either version the center is 16R. A free low or high entrant
thus costs at most 8 or 4 respectively after dividing by 16R.
A reserved pair replacing an unset slot costs at most

    128R (16R+64R) / (2 (16R)²) = 20,

or 12 for thin. This includes the loss of the unset factor 2.
The four unset factors and the leading R account for the extra
16R in the stage unit. The remaining factor 8 divides the tag
bill. For full and thin amounts P,T, the sum of empty-mask tags
is 4(P+T), and the sum of nonempty tags is P+T. This uses the
original nonnegative difference P−T. Do not drop T from the sum
or charge the empty-mask factor on other masks.

Define i=0 for a start or ordinary incoming zero and i=1 otherwise.
Let B_i(n,e) be the sum of

    [i=0] (8^n+4^n)/2

and the following terms. For a=i,i+1 and b=0,1,2 take r=a+b>0
with 2a≤e and 2b≤n−e. Add

    choose(2,b) (e falling 2a) (n−e falling 2b)
       (8^(n−2r) 20^r + 4^(n−2r) 12^r) / 8.

Indeed the first low slot is fixed to i and the other may be
either value. Disabled slots only remove terms. Keep the two
falling factorials separate. In particular the larger bound
(n falling 2r) would not give the same high-degree estimate.

For each mode the row sum is bounded by

    sum_{n=0}^{28} (1+[n>5]) a_n max_{e≤n} B_i(n,e).

The following strict upper bounds round the rational sums upward.

| W | i=0 | i=1 | n≥6 either mode |
|---|---:|---:|---:|
| ordinary | 1.232215 | 0.005205 | 0.000003928 |
| absorbing | 1.247995 | 0.005878 | 0.000005241 |

Thus use 5/4 in general, 1/170 for incoming one, and 1/180000
for the broad part. For example an independently proved upper
bound M on only the broad destinations allows replacing the
entire broad continuation by M/180000. This replacement may be
too loose if M is a global peak. No numerical claim about that
replacement is made here.

## Fixed precision, including a lower truncation option

Compute backwards starting with the original terminal prices
divided by their full deck unit. Keep the special direct start
at seven separate and unchanged. Normalize each earlier ordinary
or fresh step by its stage unit as above. After each complete
normalized row including the ordinary terminal, round up to the
next multiple of 2^(−p), keeping exact multiples. Use the fresh
row for a start and ordinary rows for its suffix. For a start
at block b the overestimate is at most

    2^(−p) sum_{j=0}^{7−b} (5/4)^j

per input state. Indeed each row introduces at most one unit and
the next error is multiplied by at most 5/4 by positivity. The
same proof with both inequalities reversed permits rounding down
to the grid if the error bound is added to the final comparison.
In that case sub-grid rows may vanish. A table may also give any
upper or lower dyadic satisfying the same local one-unit test.

There are at most 8 choose(q+4,4) marked states in each fresh
prescription by stars and bars. Every starting weight in blocks
one through six, divided by 2^192, is at most one after the
192-bit source sample. Equivalently use the original input check
on the marked starts. The direct start at seven is not rounded.
For width weight w in micro-units a sufficient error allowance is

    Δ(q,w,p) = 2^(−p) w · 8 choose(q+4,4)
                 · sum_{j=0}^6 (7−j)(5/4)^j.

This counts one unused rounding at the last direct start.
In contrast to forward mass rounding it needs no bound on any
unscaled tariff or on a table size at intermediate steps.
An upper-grid evaluator only needs to compare its own final
bill to the cap. Δ then predicts the cost without adding it again.

## Audit and budget

[SourceWalkNorm2752.py](scripts/SourceWalkNorm2752.py) computes
the two rational sums, checks the three uniform constants, and
checks Δ at p=184 against the positive gaps between the 69
published dyadic upper prices and their individual width ceilings.
The sum of all these allowances is less than 3.782·10^−11 µG.
The largest fraction of one gap consumed is below 0.710 at load
14, width 32. Thus **if** the published prices bound the exact
sums, the 184-bit upward grid still meets every individual ceiling.
The script never treats those prices as a proof. An actual grid
comparison must be done from the source reads. In a coarsened
model, Δ measures the additional rounding cost only.

SHA-256 of the exact rational audit stream is
`ef67b42345a4c35e383a6e3050326b8441ef7a4a8fcd34daa98738a13c025d16`.

The numerical row proof needs 435 entrant splits and two incoming
modes with at most six terms each, plus two 29-cell products.
Even 1 ms per term would give roughly five seconds before the
symbolic inequalities. Estimate 25–55 kB of source for row bounds,
projection and grid error induction. The 184 bits are fractional
precision, not a bound on total bit length. This removes repeated
denominator growth but does not solve the support size problem.
