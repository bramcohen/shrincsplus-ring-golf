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
