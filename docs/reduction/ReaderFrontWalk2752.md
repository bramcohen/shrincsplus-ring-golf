# Full arithmetic pilot for the twenty retained front rates

Update W19.09, ReaderFrontRates2752 at a6435d803. The original
pilot covered six level indices and isolated vectors. This
one includes the main and extra walks and their final sums.
No new resource credit is proposed.

## Simultaneous walk invariant

Use the interval partition, compact 512-bit fields and rate
order of ReaderFrontRates2752. At level l below k the ratio
of the next unrounded value to the present value, whenever
the present value is positive, is

    (1 + i/(l+1)) (k−l) 1024/d.

Both variable factors are nonnegative and nonincreasing in l.
Thus after the first nonincrease in the terminal range all
later values are bounded by the present one. If the present
value is zero the multiplication update keeps it zero. This
justifies ending the maximum search at the same level for all
rates having a given k, even when the ceilings tie before
the unrounded maximum. Do not stop on a tie of ceilings.
Before reaching height 7 retain each separate level. If the
loop ends below height 7 the remaining positions stay zero.
For i ≥ 7 the terminal range starts at l=0.

With G the sum of the guard bits and U the sum of field units,
the subtraction G+x−y for two packed level vectors has no
inter-field borrow. Each field result lies between 1 and
2^512−1, and its guard is set exactly when x ≥ y in that field.
Shift the masked guards down by 511 to get b. The value
(b << 511) − b is the sum of 511 low ones in each selected
field. This follows by distributivity over those units even
for adjacent selected fields. Intersect x with this mask,
intersect y with its complement inside G−U, and take their OR.
Each projection is the desired maximum.

For a fixed main key with i positive, after each row the
consumed prefix consists of exactly the gaps at least its low
threshold. The thresholds are descending. The level maximum in
each field is the maximum over that prefix by the preceding
identity and induction on the newly consumed entries. At i=0
reset the maximum and use only an exact gap. For the extra walk
reset at each menu. In either case after any prefix of weighted
updates each field of the accumulator is the corresponding
scalar weighted sum. The empty case is zero. For the step,
multiply by the common weight and add the old accumulator.
The 282-bit level bound and total weight below 2^226 leave
every such partial sum below 2^508. Therefore projection
commutes with both operations. Extract before rounding and
keep divisions separate for each i and each of main and extra.

## Reproduction and limitations

Run scripts/ReaderFrontWalk2752.py at the repository root.
It reads the literal inputs at 9b5586cc3. The scalar control
loops directly at each rate, runs through all level choices,
takes scalar maxima and accumulates ordinary integers. The
packed version uses threshold intervals, fixed-point division
and the guarded operations. Both use the same parsed inputs
and threshold traversal. Assertions compare the levels and
all unrounded accumulator fields. The script also checks the
rate-30 lit, mainTab and litE values against the stored modules.
The other 19 rates have no separate Lean literal check here.

| Scope | Feasible profiles by i | Nonempty intervals | Packed level vectors |
|---|---:|---:|---:|
| Main | 22821 | 41628 | 253144 |
| Extra | 856 | 1962 | 12132 |
| Total | 23677 | 43590 | 265276 |

The 2991 menu keys supply 8034 weighted leaves over 18
nonempty columns. The aggregate helper references occur once
each in the corresponding root. The input weight sum is
30728856099. This pilot uses those weights as supplied and
does not prove that the underlying groups are covered.

For each rate, form 168 entries in increasing 21*h+col order
for each part. In the last table sum the parts and then the
columns 7*f+z from f=first through 2 at each h, before maximizing
over h. Emit the 21 results in increasing 7*first+z order.
The script verifies SHA256 of decimal values with LF in the
given rate order. Main and extra each have 2880 nonzero
entries out of 3360. The final table has 360 out of 420.
These are regression checks only. The result does not measure
Lean time or peak memory, verify a kernel replay, or include
the separate triple branch. Keep the high-risk stage 2 price
of W19.09 and its overlap with W19.05.
