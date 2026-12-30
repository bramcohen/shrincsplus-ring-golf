# A last-coordinate interval for the 2752 rank projection

## Approach and estimate

Write C for the book cap, S for its common four-digit sum and C+1
for an omitted coordinate. The first three projected coordinates
already constrain the fourth one. Use their admissible interval
before reading the fourth-axis masses. No assumption that every
digit tuple occurs is required.

With k=0, before any output-bit restriction, the possible numbers
of visits to the charge function are as follows. The old count is
(C+2)^4. The new count tests only the sum condition. With k positive
the existing leading-coordinate rule is also imposed.

| C | S | Old, k=0 | Interval, k=0 | Interval, k positive |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 8 | 6561 | 1096 | 679 |
| 6 | 9 | 4096 | 1187 | 773 |
| 8 | 12 | 10000 | 2338 | 1581 |
| 7 | 12 | 6561 | 1974 | 1363 |

## Proof and cost

For a visible digit its possible contribution is the singleton
containing that digit. An omitted digit contributes between 0 and C.
Add these lower endpoints to get L and the upper endpoints to get U
for the first three positions. The existing source lemma gives
a word realizing every projection of positive mass. Its fourth
digit lies between 0 and C, so L ≤ S ≤ U+C is necessary for the
whole slice. If it fails the entire fourth-axis sum is zero.

For a visible fourth digit w we additionally have L+w ≤ S ≤ U+w.
It suffices to retain the half-open range from S−U through the
exclusive upper endpoint min(C+1,S+1−L), using natural subtraction.
When the leading rule excludes the entire low range, retain only
the omitted coordinate as before. Otherwise the two discarded
intervals have identically zero charge. Splitting the sum at their
endpoints gives exactly the original low sum. The original sign
and subtraction are applied unchanged. The outer three axes only
need congruence. For arguments outside the ten-element axes one
may use the old reader so that congruence holds without dependent
domain conditions. The proof uses a single source witness, bounds
on its four digits and induction on an interval, with no numeric
projection scan.

The check scripts/RetainRankInterval2752.py enumerated the intervals
and compared them with the direct word dictionaries. Every positive
projection mass survived the first test, and every projection with
a nonzero center survived the leading rule. In Lean intervalExact
uses the source lemma to remove the conditional SumLaw premise and
gives equality with PairLite.calcSum for every book and output mask.
