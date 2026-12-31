# Pooling the three widths at the second selection

## Approach and estimate

Use [the common late rates](RetainLateRates2752.md) after step
two. At a fixed marked input state and a fixed mask class, sum
over the width only after pricing the e free selections at step
two. This is the width substitution of the grouped pair estimate.
The comparison here is an exact identity on rationals. It has
no rounding cost and needs no restriction on the input weights.

## Proof

The installed shelf tests the width only at book one. Thus any
two widths have the same lane function at books two to seven.
The grouped continuation uses just book seven and the fixed
last catalogue. By induction on the number of remaining steps,
each of the last four prefix steps is common as well. At step
two the marked scans, book two and all following terms can now
be moved outside the width sum.

Fix the age-two and age-three choices. Write F for the number of
free positions at the start of the step. With R(u)=u/(u−1), the
remaining factor for e free choices is

    choose(F,e) ∑_u W(u) R(u)^e.

Interchange the width sum with each finite scan. Distributivity
gives this identity separately at each e, including e=0 and e=F.
It also applies to a state with a nonzero age-three count. The
actual input at two has zero in that group. In particular, moving
the width sum inside the free scan does not replace e by the total
number of activations. The [two-step product](RetainWidthProduct2752.md)
clears the width denominators before the first output rounding.
