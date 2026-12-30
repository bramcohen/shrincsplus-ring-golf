# Test mask restrictions once per terminal row

## Approach and estimate

The price of a terminal arrival sums first over s ≤ c = k+E+L
and then over sixteen masks m at each slot d. Exchange the two
finite sums. Test the flag, population and degree restrictions
before starting the s loop, and shorten it for the population.
The remaining nonzero terms still use the original mask digits.
No new data table or numerical lemma is required.

The script scripts/RetainMaskRows2752.py counts all triples
(k,E,L) with c ≤ q−minimum and the three modes (initial with
zero incoming flag, then both propagated flags). Count every slot
and mask before filtering. The last column counts s positions after
the tests but before removing zero digits. These are loop counts
for one copy of the triples, independent of the number of source
windows per triple.

| Load | Original inner positions | Row tests | Surviving inner positions |
| ---: | ---: | ---: | ---: |
| 6 | 26880 | 6720 | 2881 |
| 10 | 327360 | 42240 | 74412 |
| 19 | 3702720 | 255360 | 1171254 |
| 20 | 5440512 | 340032 | 2017568 |
| 28 | 18986880 | 863040 | 7254639 |

## Proof

Use induction on the outer length and pointwise addition of finite
sums to commute the s and m indices. At fixed m write r for the
population of dueWord and b = q−c. The condition that bit d be
present and that a fresh start pay a positive population is
independent of s. If this fails, lastMask is identically zero.
The weight guard requires 2r ≤ E+L < 26+2r and s+b+r ≤ q.
If the first two inequalities fail or b+r > q, the weight vanishes
for all s. Likewise if b is smaller than cut(q,r,b,m,d), the cell
lane vanishes for all s by its initial comparison. Multiplying
either zero by the other factor gives zero, including when the
conditional payment short-circuits.

In the remaining case b+r ≤ q, so s+b+r ≤ q is equivalent to
s ≤ q−b−r. The latter bound is at most c because q−(q−c) ≤ c,
including when c>q. Truncating to q−b−r+1 preserves the sum by
the weight guard. Inside that range every condition in lastMask
and maskWeight holds, leaving just the weight multiplier times the
sum of the two digit reads, paid against the same cell. Equality
for lane transfers to clipped by clipped_eq, and hence also to the
terminal diagonal and the interval score by substitution.

## Computing the remaining digits

After the row tests the narrow case E+L ≤ 5 still evaluates two
signed projections twice for each price word. Use shortRank of
RetainRankAxes2752 under precisely the original freeAt guard, change
no parameter and retain the original conversion to naturals.
The equality shortRank_eq requires only Law at block seven,
discharged by allBooks in RetainRankSupport2752. Substitution first
at evaluation argument one and then at the resulting base proves
equality before division by the base power and reduction modulo
the base. At E+L > 5 keep the original unrestricted calculation.
Thus maskDigit is unchanged on every input, and the preceding row
proof applies by rewriting once at function level. The bound of
2,952 positions per positive-center middle projection instead of
10,000 applies before testing individual masses and signs. Make
the numerical layer depend only on the arithmetic module, and
supply the book theorem at the final score comparison.

### A nonzero terminal check

Take block seven, k = 1, E = L = 0, zero incoming flag, propagated
start, slot zero and mask seven. This is allowed at load six.
The paid population is zero. The selected bits force the first
three coordinates to be low. The fixed-sum argument forces the
last one to be the sentinel, so the reduced sum has only 8³
candidate positions. Both versions of calcTerm reduce to sixteen
times center, because the four unreserved factors are two and
the two entrant powers have exponent zero. At the remaining
points center is the common count times (1+R). From the input
profiles the sum of mass times count is 38,628, giving 618,048
times (1+R) as the signed answer. At one this is 1,236,096, so
both digits in base 1,236,097 are 618,048. Check only one
version at argument one first. This tests the new terminal
projection directly without expanding a score or any other
mask. The old all-low branch uses 9⁴ further positions.

The first local kernel check gave 1,236,096 in 5.80 seconds at
1,075,855,360 resident bytes. The next check reads both digits
for that version in one declaration, sharing the first value and
one new evaluation at the digit base. These two reads also exercise
the unrestricted guard and the conversion to naturals.

Both digits checked in 6.88 seconds at 1,100,677,120 resident bytes.
The small probe can be run separately against RetainRankDispatch2752.

```lean
import RetainRankDispatch2752
open RetainPacked2752
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

theorem sampleDigits :
    RankDispatch.digit 16 1 0 0 0 7 true 0 = 618048 ∧
    RankDispatch.digit 16 1 0 0 0 7 true 1 = 618048 := by
  decide +kernel
#print axioms sampleDigits
```
