# J3 — arithmetic cost per load for the exact H vector

Use the [per-load formula](https://github.com/bramcohen/shrincsplus-ring-golf/blob/004118134804e1ee454d4458ba4dda8bbb4e2301/docs/reduction/InteriorLoadBound2752.md)
and the [512-bit cancellation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7bdd25287212dca963482fb39ffbfba667fba8a7/docs/reduction/InteriorLaneWidth2752.md).
This counts kernel arithmetic on closed Nat arguments under
explicit sharing. Actual reduction steps and memory require the
transcribed definitions and a kernel benchmark. In particular
there is no assumed conversion from one Nat operation to one
heartbeat or to a fixed time.

## Constant shifts for the checker

With e as in the 512-bit version and x₀ the upper falling
product, test (Z/e)x₀ < 2^(512−v) for v in decreasing order
224,200,176,152,128,104,80,56,32,8. At the first success also check
A x₀ ≤ (2^v−1) Z. Reject on failure of either the search or
the last check. Put s=512−v. This gives both strict precision
and the carry bound. Use literal bias (2^s−1)E and mask
(2^v−1)E for each branch. It dispenses with computing bit
lengths inside the kernel.

## Counted steps

Count one evaluation of a closed Nat add, subtract, multiply,
divide, shift, bitwise operation or comparison as one arithmetic
step. The table gives counts in the following evaluator for all
n tuned rates of q **together**.

* C counts output levels from a nonempty marker interval.
  Given A,Z and the preselected shift and masks, charge seven
  steps for shift A, divide by Z, multiply by X, add bias,
  shift back, AND mask, OR into the output.
* M counts lane maxima with both operands nonzero. Charge ten
  for add, subtract, AND, shift, shift, subtract, AND, XOR,
  AND, OR as in §4 of the formula.
* U counts updates of a weighted sum by one nonzero vector
  and one nonzero column coefficient. Charge two steps each.
* P counts nonempty payment vectors. Charge six per lane for
  shift, mask, add the denominator minus one, divide, shift
  and combine, plus one per vector to add to H.
* T counts precision threshold comparisons. These are excluded
  from the vector column and included in the expanded estimate.

The vector column is 7C+10M+2U+(6n+1)P. The small fixed final
column additions and sample extraction are excluded. The
maximum count includes the final h maxima. Zero terms are
skipped before the vector arithmetic.

| q | n | C | M | U | P | T | Vector | Expanded estimate |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 1 | 0 | 5 | 5 | 1 | 52 | 105230 |
| 5 | 1 | 5 | 16 | 29 | 24 | 5 | 421 | 118970 |
| 6 | 1 | 40 | 78 | 335 | 132 | 40 | 2654 | 142275 |
| 7 | 1 | 150 | 144 | 1671 | 342 | 150 | 8226 | 189228 |
| 8 | 3 | 370 | 303 | 4956 | 534 | 370 | 25678 | 211560 |
| 9 | 4 | 718 | 560 | 9752 | 709 | 718 | 47855 | 263387 |
| 10 | 4 | 1425 | 1374 | 19764 | 907 | 1425 | 85918 | 350065 |
| 11 | 5 | 2322 | 2303 | 29253 | 1033 | 2322 | 129813 | 454531 |
| 12 | 7 | 3667 | 4046 | 45279 | 1104 | 3667 | 204159 | 614859 |
| 13 | 7 | 4873 | 5881 | 59026 | 1153 | 4873 | 260552 | 733180 |
| 14 | 9 | 7437 | 8942 | 80968 | 1189 | 7437 | 368810 | 979786 |
| 15 | 9 | 10233 | 12946 | 102760 | 1213 | 10233 | 473326 | 1237962 |
| 16 | 8 | 14463 | 19282 | 124837 | 1245 | 14463 | 604740 | 1607184 |
| 17 | 10 | 16864 | 22544 | 145530 | 1269 | 16864 | 711957 | 1853085 |
| 18 | 10 | 21453 | 27103 | 164812 | 1291 | 21453 | 829576 | 2219365 |
| 19 | 12 | 27484 | 30698 | 191420 | 1309 | 27484 | 977765 | 2710637 |
| 20 | 14 | 33320 | 35481 | 210991 | 1326 | 33320 | 1122742 | 3206873 |
| 21 | 13 | 37151 | 34336 | 230970 | 1344 | 37151 | 1171533 | 3498030 |
| 22 | 13 | 44102 | 36139 | 252603 | 1362 | 44102 | 1282908 | 4027218 |
| 23 | 12 | 48662 | 38492 | 270168 | 1379 | 48662 | 1366557 | 4398691 |
| 24 | 13 | 57820 | 42936 | 294624 | 1397 | 57826 | 1533711 | 5185147 |
| 25 | 12 | 68818 | 52348 | 317626 | 1415 | 68870 | 1743753 | 6088972 |
| 26 | 13 | 77534 | 58653 | 340523 | 1432 | 77690 | 1923442 | 6850697 |
| 27 | 13 | 88382 | 60716 | 362377 | 1450 | 88848 | 2065138 | 7778904 |
| 28 | 13 | 96903 | 62688 | 382630 | 1468 | 97731 | 2186433 | 8522753 |
| Total | 208 | 664197 | 558009 | 3642909 | 26032 | 665705 | 19127719 | 63348589 |

## Scalar work and what to measure

For the expanded estimate add the following allowances to
the vector column. They describe a specific implementation
budget for the arithmetic around the vector operations.

    12K + 40J + (4n+4)R + 18L + 16C + T + 2B + D

* K counts distinct (m,g,c) requests including discarded
  profiles. Budget 12 for feasibility and initial factors.
* J counts marker stages before the exclusive upper limit
  empties, including terminal tests. Budget 40 per stage
  for the threshold products, ceildiv, comparisons, running
  minimum and factor updates. R counts candidate nonempty
  integer intervals before restricting to sampled rates.
  Two comparisons per rate and conditional mask addition,
  plus selection of the packed falling product, fit 4n+4.
* L counts levels visited including the terminal ratio search.
  Budget 18 per visit for index comparisons, ratio products
  and advancing the coefficients. In particular advance A by
  multiplying by (i+l+1)(k−l)1024 then dividing by l+1,
  and Z by multiplying by d. This division is exact from
  the binomial formula. Maintain (8g)^l by multiplication.
* The additional 16 per emitted level allow forming the
  cancellation shift and e, computing (Z/e)x₀, and checking
  the upper product. T is separate. Precompute F_t at every
  integer upper rate for x₀.
* B counts all maximum calls including zeros. D counts
  level rows tested for a nonzero weighted update. Budget
  two zero tests per maximum and one per level row.

This model assumes one evaluation of each (m,g,c) interval
list per load, one level vector per (i,m,g,c) and one menu
maximum per distinct (i,menu), with short weights gathered
as in the formula note. It excludes producing the menus,
normalizing sparse indices, list traversal, term construction,
table lookup, checks on the input data, initial masks and
falling tables, and the proof machinery. Kernel unfolding
can duplicate work. A transcription that repeatedly evaluates
the same term for each column loses the sharing used here.

For q=28 the auxiliary counts (K,J,R,L,B,D) are
(2703,10840,3449,200680,149134,118453). This gives
2,186,433 vector arithmetic steps and about 8.52 million
including the scalar allowances. Benchmark one i at q=28
through the shared service before scheduling the full table.
Measure a second run with named intermediate level vectors
if the first run spends most of its time normalizing maxima.

My integer replay with the ten fixed shifts matched every
one of the 4,368 sampled outputs. Across 664,197 emitted
levels the precision test took 665,705 comparisons. The
step of 24 bits matters. Spacing the trials by 32 bits
missed the required output width by three bits on a q=28
term. The all-rate replay with the original 1,536-bit lane
and the 448-bit gcd version separately matched all 19,425
outputs. The table above concerns the tuned grid only.
