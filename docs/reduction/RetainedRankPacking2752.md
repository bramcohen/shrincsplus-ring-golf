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

## From the fields to slot costs

Fix the incoming and outgoing states and a set of allowed total
arrival counts in 0 through 14. Intersect with feasibility for the
chosen compulsory position. Removing the compulsory count is now
injective on this set, since all remaining totals are at least f.
Use its image as the summation set for the 328-bit fields. Each
extracted field divided by 2^320 equals the corresponding sum of
`Law.pay` over the original allowed totals. Infeasible totals had
zero cost. This works for either cut of an exit bracket.

For the ordinary operator multiply these sums by the cost of the
miss mask and sum over passing masks. For a changed block multiply
the free sum by the price with the fee erased, and add the forced
sums with the original price and compulsory-position masses. The
pass predicate always uses the original mask, including for a free
change. Distributivity and commuting finite sums justify this order.

## Computing a helper count without a quadratic scan

Keep the alphabet in its existing order, with a 16-bit field per
word. Write R = 65536, n for the number of words and T = (R^n−1)/(R−1).
For a coordinate j, shift the alphabet right by 4j and mask with 15T.
The resulting field i contains the jth digit of word i. For a
threshold t between 0 and 16 subtract these digits from (15+t)T.
Each field lies between 0 and 31, so there is no borrow. Retain
only bit 4 with the mask 16T. It is set exactly when the original
digit is strictly less than t. Threshold 16 imposes no restriction.

Take the bitwise intersection of these four packed comparisons.
Reducing modulo 65535 sums the remaining fields since R is 1
modulo R−1. There are at most 2048 words, so this sum is at most
32768. Division by 16 gives the exact count, with repeated digit
words included. An inclusive stay test imposes thresholds at the
positions in D at or after its start. A stop at d requires d outside
D and imposes thresholds only from the start up to but excluding d.
These are the same helper tests used in the linear factors above.

For evaluating the outer sum, take the least significant word of
the alphabet as a target and divide the alphabet by R to advance.
After i divisions the low word is exactly the word used at index i
by the signature code. Iterate for n steps, including any leading
zero words. Summing one summand per target this way gives the same
polynomial as the grouped formula by distributivity. In particular
the base chosen at argument 1 also agrees, so both methods extract
the same coefficient at every carry index.

For reusing the result across carry indices, take the same base
2^800 throughout. The bound at n = 2048, c = 33, m = 14 and f = 1
is 2^759. Every coefficient is at most P(1), so extraction works
in this fixed base as well. The script also compares the packed
threshold calculation to direct helper counts at all 16 subsets
for each of the 1,004 distinct targets across the four alphabets.

## Checking the joint profiles

Each mask for a book has a dictionary of k joint profiles. A profile
carries a 12-bit multiplicity and five pairs of 16-bit coefficients,
in order r=0..4. The four books have 663, 893, 1838 and 1559 total
profiles over 16 masks. At 172 bits per profile the hex data take
212979 bytes, plus an assignment of each occurrence to its profile.
At 12 bits each the latter takes 191040 hex bytes. Profiles need not
be distinct.

For each occurrence i check that its assignment j is below k and
that the five factors read from entry j equal the five fastForm
values at base 2^800 for the actual target i. Check also that
the sum over occurrences of 4096^j equals the base-4096 number
with digits the k stored multiplicities. The actual count of any
index is at most the alphabet size <=2048. Therefore there is no
carry, and uniqueness of the digits gives equality of each count
with its stored value. Every polynomial summand depends only on
these five factors, hence grouping by assignment and weighting by
these counts yields exactly the original polynomial at base 2^800.

The occurrence check can skip an entry if a next entry exists and
both the target word and the assigned index agree with that next
entry. Induct from the end of the list. The last entry of each
such run must still pass its five comparisons. The multiplicity
calculation uses every assignment, including the skipped repeats.

Reproduce the declarations between the profile markers with

```sh
python3 -I -B docs/reduction/scripts/RetainedRankPacking2752.py --profiles
```

The generated section takes 401,312 bytes. Each of the 64 checks
has its own kernel proof. The tables supply inputs only. No
backward vectors are stored in them.
