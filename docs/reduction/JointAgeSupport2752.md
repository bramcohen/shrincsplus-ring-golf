# Offered alternatives by live age (6.2.2.13)

Assume code zero is present. For each i < 6 with H i ≠ 0 assume
that code i+7 and each j+1 with j ≤ i are present. This is just
the list of outcomes of the endpoint test on an age-i record.
No other code needs to be present.

For any d < 13, if ageNum xs H0 H d ≠ 0 then d occurs in the
list. At zero use the first assumption. In the compulsory case
the product cannot be nonzero if its H factor is zero. For free
code j+1, suppose it is absent. Every summand with i ≥ j has
H i = 0 by the prefix assumption, since i < xs.length ≤ 6. Every
summand with i < j has zero weight. Thus the numerator vanishes.
The same support implication holds after dividing by 2^231.

Compose this with ageRate and liveMix. For a nonnegative continuation
v the sum over the thirteen codes of v d y times ageNum d / 2^231
is bounded by the actual Dated mixture. Missing and duplicate
alternatives are covered. The condition on age i is applied to
the physical amount H i, never to its rounded upper price.
