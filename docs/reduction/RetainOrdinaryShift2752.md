# Shift evaluation of the ordinary gate

## Approach and estimate

In [the grouped evaluator](RetainOrdinaryGate2752.md) the three
Horner sums still call a general power at each step. For b-bit
digits E=2^b and L=2^(b(q+1)), use the operation

    A(i,j,x) = x + ((i x) << b) + ((j x) << (b(q+1))).

The largest Horner sum at load 28 uses 28 updates. All three
together use at most 28+27+26 = 81 updates, each with two calls
to A and one multiplication by a coefficient of the input.
The age-two palette uses at most 28 additional calls on valid
states. This bounds the count of operations per evaluation. Width
is variable and the multiplication by a coefficient may involve
thousands of bits. The check in scripts/RetainOrdinaryShift2752.py
compares 100 words at load six and 228 at load fourteen against
the power formula on the four rate regimes.

## Algebra

The shift identity gives A(i,j,x) = (1+iE+jL)x. Write
P=1+2s(E+L) and B=1+num(E+L). Start at (1,f(0)) and update at
index t≥1 to

    p' = A(2s,2s,p)
    v' = A(num,num,v) + f(t) p'.

After index t the pair is (P^t,H(t,f)), by induction using
the last-entry recurrence. Apply this to each of the three inputs
of gathered. Shift the second output by b and the third by 2b,
omitting the same empty sums as before. The result equals gathered
at the designated radix. Fold A over the age-two factors with
their actual rates, including trimming. Repeating A(i,j,·) n
times multiplies the input by (1+iE+jL)^n by induction. Hence
the three repetitions with the original palette counts give
the product with younger, which establishes combined. This also
holds for b=0, so both the width computation at one and the
second evaluation use the same formula.

## Kernel cost

Use induction on an unrestricted repetition count and on one
unrestricted Horner degree. Only the two shift identities
and the distributive law need arithmetic tactics. Apply them
by rewriting the three sums and three factors. Replacing the
two evaluations in family then follows by function equality.
No evaluation of an array is needed to check the identities.

## Exact load-six comparison

Run scripts/RetainOrdinaryReplay2752.py to compare the shifted
group evaluation with the unmerged incoming words from the exact
load-six walk. The first step has no ordinary input. At each later
step every normalized column agrees as an integer for all three
widths. Position counts include zeros. The entry width is the
largest bit length of a grouped word evaluated at one over all
three widths. In particular the sixth step cannot rely on a
uniform 590-bit bound for this use.

| Step | Sources | Groups | Positions before | Positions after | Bits |
|---:|---:|---:|---:|---:|---:|
| 2 | 267 | 267 | 1930 | 1930 | 404 |
| 3 | 1405 | 767 | 14320 | 6771 | 611 |
| 4 | 3558 | 970 | 39324 | 8696 | 838 |
| 5 | 4164 | 974 | 47030 | 8780 | 1018 |
| 6 | 4168 | 974 | 47114 | 8780 | 1184 |

## One concrete check

The optional generator scripts/RetainOrdinaryProbe2752.py takes
the width-16 load-six exact batch after step three. It selects the
19 occupied positions with incoming bit one, k=0, x=1, y=0 and
both retained tags zero. At step four there are six possible
oldest counts. The output has at most 21 occupied positions and
highest exponent 35. To obtain the expected literal, use the
original per-state words at stride 96, extract every valid digit
and sum with these 19 weights. Repack the resulting 21 sums at
the bit length of their total. The Lean input contains only the
19 weights and the expected word. It checks one grouped evaluation
at one and one at the computed width. Each evaluation has 5+4+3
Horner updates, with no age-two factors. Thus the test exercises
an actual group with less than 36000 output bits. It checks the
arithmetic on those literal inputs only. No stage or load result
is inferred from the probe.
