# Packing the rank recurrence

## Approach

The inputs are the finite four-digit alphabet with multiplicities,
a set of supported positions, the optional compulsory position, the
number c of old runs and the number m of other arrivals. Fix an
inclusive miss mask D. Keep the same target digit word for every run.
Group helpers and targets by their entire digit word before evaluating
the recurrence in [RetainedRows §3](RetainedRows2752.md). This step
only adds multiplicities. Neither the order of the four digits nor
their correlations are lost.

## Size estimate

The four alphabets have sizes 255, 255, 1445 and 2025 with 134, 180,
375 and 315 distinct words respectively. For each old run the sum of
branch weights per helper is 16, as it is for a run beginning at any
of positions 1 through 4. Thus for alphabet weight n the total
inclusive count at any mask is at most

    n (16n)^(c + f) (64n)^m

where f is the number of compulsory positions. Even at c = 33,
m = 14 and f = 1, this is under 2^800. A single integer evaluating
the carry polynomial can hold every output count in separate digits.
The proof below chooses a sufficient base from the polynomial itself
so that its correctness is independent of the size estimate.

## Proof

For a start position r and target t let a and b be the sums of
multiplicities of helper runs whose miss sets contain D, separated
according to whether they carry. Write F(r,t) = a + bX. For a free
arrival sum F(i+1,t) over supported i. For a compulsory position i
use F(i+1,t) alone. With no compulsory position use 1. Multiply
F(0,t)^c, the free-arrival sum to power m, and this final factor.
Sum over targets with their multiplicities, obtaining P(X).

For each helper and each target, adding multiplicities at equal
digits preserves its weighted sum by distributivity. Grouping in
the helper sum preserves each linear factor. Grouping in the target
sum then preserves P. This also works for an empty support, since
the zeroth power is one.

By induction over the list of runs the coefficient at h is exactly
`Rank.row D runs h`. Multiplication by a + bX sends coefficient zero
to a times that coefficient, and sends coefficient h+1 to a times
itself plus b times coefficient h. This is `Rank.times`. No term
above the number of runs survives. Summing proves that coefficient
h in P is `Rank.aggregate` at D and h.

All coefficients are nonnegative and at most P(1). Set B = P(1)+1.
Divide P(B) by B exactly h times, taking the integer quotient each
time. The remainder modulo B is the required coefficient. The
constant term is strictly smaller than B at each division, so it
cannot contribute a carry. This includes the zero polynomial with
B = 1. Apply this identity to every D before the four subtractions
in `Masks.unpack`. The extracted exact-mask count is therefore
`Rank.table.count`. No subtraction takes place between packed digits.

For a count a and positive denominator d, compute the integer
(a·2^320 + d−1) div d. Multiplication by d gives a value at least
a·2^320 by the remainder bound. Division by 2^320 therefore yields
an upper bound for a/d. This is exactly the rounding already used
in `Law.pay`, and introduces no new rounding at the 200-bit action
stage.

## Packing the sixteen exact masks

There is a second base for combining the masks after rounding. For
m free arrivals let A = n (16n)^(c + m + f). Inversion can only
decrease the inclusive count at the queried mask. The count is
therefore at most A·4^m by the branch weight bound. The denominator
is A·4096^m·m!. Thus each integer rounded numerator is at most

    U(m) = ceil(2^320 · 4^m / (4096^m · m!)).

The falling factorial for m free arrivals is at most 2048^m. Any
set of allowed arrivals is a subset of 0 through 14. Integer division
and addition on these fifteen indices give

    sum U(m) · 2048^m < 2^328.

Consequently each mask can occupy a field of width 328 even after
the falling factorial and the restricted sum. Reorder the two finite
sums to add packed integers first and extract the chosen field last.
The per-field strict bound is what justifies extraction. No such
packing across signed subtractions is used.

## Replay

Run `python3 -I -B docs/reduction/scripts/RetainedRankPacking2752.py`.
For width 32 the four support masks in book order are 0, 12, 15 and 15.
Check the extreme legal numbers of old runs and free arrivals for each
book and compulsory position, using all outgoing counts. The 11,424
resulting exact-mask fields agree with the integer recurrence. The Lean
identity treats all counts and all support masks.
