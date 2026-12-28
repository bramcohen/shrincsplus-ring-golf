# Wider prefix calculation after marker resizing

**Historical calculation.** The marker factors shared through `three_grid_upper.lanes` use 1/1024 for grade zero. [The actual grade-zero charge](ThreeGridPooled.md) is 1/512. The old script is retained to reproduce these tables. Do not use their totals as upper certificates. The [slot pilot](ThreeGridSlots.md) uses the corrected factor.

**Paper bound, too loose for rebooking.** This extends the [row-zero calculation](ThreeGridUpper.md) to rows 0 through 10. It retains all lane options. An exact conditional rank mean is taken on each relaxed list of positive path records. The relaxation loses too much to certify the budget. The tighter one-ordinary-label argument remains preferable in row zero.

At (10,27,0), the coefficient upper at K=1,A=2,B=C=D=0 is about 3,811 times the corresponding two-digit-rank idle witness coefficient. Multiplying this upper coefficient by just the direct portion of the positive continuation already gives about 8,620 μG. For K=1,A=B=1,C=D=0 the analogous product is about 24,626 μG. These numbers lower-bound the **proposed upper estimate** when priced at full replay. They are neither lower bounds on the actual grid nor justified replacement bookings. A smaller estimate or a changed book is needed.

## Running it

Use `python3 -I -B docs/reduction/scripts/three_grid_many.py`. This compiles the local C++17 word multiplier in a temporary directory with GMP and uses a single calculating process at a time. Supply a specific j as the first argument to restrict the scan, or `all` for all dates. Without a table each output line is i,j,k,s,K,h,numerator,denominator. Here h counts ordinary and inserted active cold labels before the three marked roles are folded. Each such label has the same upper rate for each of A,B,C,D. The function coefficients expands the remaining color choices and includes factorials.

With a second argument naming a CSV with columns H,b,K,A,B,C,D,numerator,denominator the output is i,j,k,old ticks,new ticks,increase. Supply H=i+5, explicit zeros and unscaled nonnegative continuation entries. At the end of a full scan the row lines show row index, sum of positive increases in ticks, and residual ticks beyond reserve plus debits. Divide by 2³² for μG. For certification the table must itself give valid upper bounds.

## Early words and the three markers

Use the entry-history bound of section 4 of the row-zero note up to f=max(0,b−8). With q=i+4 labels there are l live, u untouched different owners, z recent exits and q−l−u−z older inactive records. Choose three distinct inactive inputs for the named roles by ordered sampling without replacement in this symmetric envelope. The exact physical labels are fixed. The ordered probabilities just recover the mass per label assignment from counts.

A live input at f cannot reach its marker. For untouched labels take the different-owner prefix bound. For recent exits use 1/512 (a gap of eight or less is impossible). For older records the exit was no later than f−4, so the site bound at distance h−f+4 applies for marker date h. The marker weight is attached here. Its later lane fees use the same multipliers as in the row-zero note. None of these three labels can serve on dates f through j−1. Ignore their constraints on the miss at j.

## Remaining labels

The remaining i+1 ordinary labels can share the final tests. Apply the positive record law again on f through b−5 if that word exists, with a modified output on each label. Apply the same construction to b−4 through b−1 including the inserted carrier. An inactive record either stays blank or is named for a nonblank record. Choose its label by a binomial coefficient. In a word each recorded label gives a linear polynomial in X (active cold), Z (centered).

* Alignment through the word gives Z. A last recorded exit at site u gives 1+2^(u−b)X. This includes a free visit and each isolated direct or outer contact. At most seven further steps remain. The doubled exit difference belongs to ±{2,3,4}. After n positive steps its unrolled value is even with magnitude from 2 through 6·2^n−2. Thus there is no further visit, send, child contact or alignment. For a fixed helper prefix through u all remaining completions have the same trace and distinct sites at b. The idle part counts all, but the peak can use only one per prefix. In particular these exited labels are removed from the next word.
* A blank through both words gets idle mass one. For its active cold mass allow 2^(f−b) for a completely silent trace, or the different-owner site bound at b when f=0. An inner child contact alone may change that trace without appearing in the outer-child test. Add the sum over f<h≤b of fresh(h,w)·2^(h−b). Such a contact pins the next site by twice its difference equal to the target sign. Group by the last such contact and count one suffix per fixed prefix reaching it at h. Finally allow a late alignment at b via fresh(b−1,w)/2 times Z. A nonblank record takes priority over these blank alternatives. Ignoring observations before the recorded exit does not merge their keys, since the bound counts all prefixes through that exit.
* The carrier starts at j+1. Include the imposed cylinder mass 1/(w·2^min(b,j+1+g)). If g=1 and the forced turn is visible, average it against the uniform target bit there. The other record bounds hold uniformly in this bit. The carrier then has the usual half probability to leave at each visible slot. Its sends before leaving and its free departure apply only after j.

Test an original pass by either a direct success or the outer child. Require no ranked send at j and at the restart miss if present. The inserted label does not participate at j. On restarted passes only direct service is allowed in the physical schedule. The calculation may additionally allow outer contacts, a relaxation. At forbidden slots the grouped inactive free-singleton mass is allowed without a free flag, so it cannot incorrectly exclude an outer-only contact. The other free visits there are removed. Ignore slots after the restart failure. Rank tests use the actual multiplicities and joint digits. The positive weight of an admitted record is summed by signed inclusion-exclusion, exactly in GMP. Only the nonnegative resulting coefficients are rounded up, on a mesh of 2⁻²⁴⁰.

## Extra atoms and colors

Drop each extra marker test separately while retaining its restart demand, grant fraction, and number of label choices. The price at the marked extra is bounded by the corresponding ordinary cold price in this calculation. For idle this follows by inclusion. For an active label let h be its actual marker date. If h≥b, a fixed key at h splits into at most 2^(h−b) keys at b, offset by the density denominator. If h<b, a fixed key at h maps to a single key at b and the normalization costs 2^(b−h). Here h≥j+2 and b≤j+4, and when h<b the generation is at most one. Thus the returned multiplier times this penalty is at most 6·4/1024. For h≥b the largest returned multiplier is at most 3·2⁷/1024. Distant discounts only decrease it. A marked extra is cold by trimming. The relaxed ordinary sum also admits hot labels in additional terms.

For h active ordinary or inserted cold labels and a vector u of four color counts summing to h there are h!/∏uᵢ! allocations. If the marked roles add counts m, multiplication by the closing factorials gives h!∏(uᵢ+mᵢ) falling mᵢ. This is the multiplier in colored. As with the row-zero bound the scalar, row weight, grants and role multiplicity are included before taking positive excesses.

## Both departure changes

Pass `--gone` before the other arguments to this script or to [the row-zero script](scripts/three_grid_upper.py) to apply [the visit and image construction](ThreeGridGone.md) in addition to the marked resize. Use the specialized calculation for row zero. The CSV formats are unchanged. For a check independent of any continuation export, run

```
python3 -I -B docs/reduction/scripts/three_grid_many.py --gone partial
```

This prints i, booking, the A=2 term and a larger sum containing that term, in μG. Fix j=27, k=0, K=1, D=0. Use the [direct replay with returns](ThreeGridCombined.md) for 1≤A+B+C≤8, multiplying each entry by its own upper coefficient including factorials. For A=2 alone take B=C=0.

| i | Booking | A=2 alone | Partial sum |
|---:|---:|---:|---:|
| 0 | 1.095934e-6 | 6.942076e-8 | 1.920356e-6 |
| 1 | 3.460539e-5 | 1.629261e-5 | 0.000924225 |
| 2 | 0.000415257 | 0.000497709 | 0.0692458 |
| 3 | 0.00292131 | 0.00695226 | 2.65412 |
| 4 | 0.0141657 | 0.0571103 | 61.0966 |
| 5 | 0.0518683 | 0.318476 | 932.116 |
| 6 | 0.152757 | 1.31559 | 10056.5 |
| 7 | 0.369561 | 4.26272 | 80021.6 |
| 8 | 0.760562 | 11.2740 | 484673 |
| 9 | 1.35896 | 25.0588 | 2298545 |
| 10 | 2.15275 | 47.8576 | 8763238 |

Even row 6 in this estimate costs more than the entire three-item target. These are **partial prices of upper coefficients**. A full positive replay can only raise this estimate. No conclusion follows about the minimum cost of certifying the grid.

### Changes to the bound

* The near multiplier per active lane is 2^g/512 relative to the marker probability, counting all prefixes through the marker in the image key at t. Idle retains 1/2. In the specialized row-zero calculation every ordinary or inserted departure is a visit. Replace the active multiplier 2^(−h) there by 1/512.
* In the wider calculation a free singleton from an inactive label includes fresh(u,w) for the outer child, with the remaining mass for true visits. Split these before charging. A true visit contributes at most 1/512 times its prefix mass to each active lane, since the suffix cannot visit again. The outer contact retains 2^(u−b). It cannot serve a restarted pass on its own. A miss excludes a true visit and permits an outer-only contact. The carrier likewise pays 1/512 after a visit. An isolated ranked send still uses the old bound. Blank and hot rates are unchanged.
* For extras first fix the restart e and the designated ordinary label. For idle, different markers on that label are disjoint by FrameOf.oneMark as in [ThreeMarked](../../src/Uniform2754ChainThreeMarked.lean), and each grant fraction is at most one. This saves repeated charges for the same name.
* For active extras let h=t+e+a. Relative to the fresh rate the earlier argument costs at most (3·2^a/1024)·2^max(0,b−h). Relative to the visit bound, suppose the label visited at site date u in the final words. Then h−u≥9. Indeed, orient the restart miss to zero. At h the marker has difference 2^(a+1)−1−1024−v minus the target suffix of length a, at distance at least 769 since a≤7. From a visit at most eight steps earlier the distance is at most 511. If h<u, then u−h≤2−a. For a=0 the next two differences lie in [2,4] and [3,9], and for a=1 the next lies in [2,8]. None is a visit.
* Each prefix at u can therefore reach the fixed marker at h with at most ceil(2^(h−u)/2049) suffixes. Dividing by 2^(h−u) gives at most 1/512. Thus the marker mass is bounded by the visit allowance before applying the returned multiplier. In both cases charge checks that the sum over allowed markers of grant fraction times (3·2^a/1024)·2^max(0,b−h) is at most one. Retain the i+1 choices of label. This compares with the upper rates used in the calculation, which omit the distant visit discount.
