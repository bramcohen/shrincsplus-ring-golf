# Two exact simplifications for the terminal guard

W21.80 applies to the 12521 guard inputs remaining after
W21.63. Keep the guard bank proof, all support checks, all
49 output lanes and the 142-bit compaction. Use CellCommon
at 315d20a4c, with the original opens.

~~~lean
theorem guard_zero_k (q : ℕ) (s : Mix.State)
    (hk : s.k = 0) (r : ℕ) (hr : r < 49) :
    guardNumWith q (buildGuardFeeBank q) s r =
      guardNumWith q (buildGuardFeeBank q) s 0

theorem guard_large_k (q : ℕ) (s : Mix.State)
    (hk : 4 ≤ s.k) (h8 : s.k ≤ 8)
    (hq : s.k+s.x+s.y+s.h+s.w ≤ q) (r : ℕ) (hr : r < 49) :
    ceilDiv (guardNumWith q (buildGuardFeeBank q) s r) (guardDen q s) =
      ceilDiv (computeGuardFee q s.k 0 r) (2^204)
~~~

## Bank and arrival argument

For k ≤ min q 8, t < 5, r < 49, guardIdx k t r lies below
(min q 8+1)·245 ≤ 2205 < 4096. Apply natBuildGet from
RadiusRebuild2752 to the depth-12 bank, then guardFeeLeaf.
Remainder and quotient first by 49 then by 5 give r,t,k,
so the returned value is computeGuardFee q k t r. Use the
same reasoning at the retained bank via its construction
equality. At k=0 computeGuardFee takes the first branch at
every r. The mapped lists in guardNumWith therefore agree
entrywise by the bank equation. This proves guard_zero_k.
Compute the single ceiling at r=0 and repeat it 49 times
before padding. Its value can still depend on the state.

For k≥4 the default cases of guardMean and guardHist give
(1,1) and none for all t. In both branches of computeGuardFee
the answer then depends only on q,k,r. Write F for this answer.
The arrivals fold always has five entries and after L rates
their sum is 79872^L. For the induction step all three possible
rates p satisfy p ≤ 79872. Each of the first four coordinates
has total multiplier (79872−p)+p and the fifth has multiplier
79872. The initial sum is one. With n=q−k−x−y−h the hypothesis
hq gives w ≤ n, so L=h+w+(n−w)=n+h. The zip sum is therefore
F·79872^(n+h). The denominator is 2^204·79872^(n+h).
Cancel the positive common factor in the ceiling. Explicitly
for positive d, ceilDiv a d ≤ z iff a ≤ z*d by division with
remainder. Apply this to the two ceilings and cancel in the
right-hand inequality for every z. This proves guard_large_k.
Build one entire output per q,k in this case. The old bound
and decrease check are preserved by equality.

## Counts and price

Run python3 -I -B docs/reduction/scripts/ReaderGuardCases2752.py.
Use the original RG packed output as comparison on every
live terminal input. Enumerate k=0…8, d=x+y from 0…9−k
but exclude d=0 at k=0, and h+w ≤ 9−k−d. At k=0 choose
y=1, at k>0 choose y=0, so each representative is attained
under W21.63. At j=11 the endpoint restriction on w is absent.
Output word records in script order have SHA-256
95651a7bce6473da84582f1c64318f4ebe2bd1b796a40744c885764ea4b40769.

All 12521 outputs agree. Keep 7011 general calculations for
k=1,2,3. Replace 3135 by single-lane evaluations for k=0.
They have only 975 distinct arrival triples, but no cross-q
sharing is charged. For k≥4 replace 2375 by 95 full outputs.
Respect every existing cut, referencing the shared result
by q,k. No separate credit for shortened slices.

Use the same half of the original PC guard charge as W21.63,
3199.815/2 seconds over the original 13566 inputs. Exclude
the 1045 already removed. At one quarter cost per single lane
and full price per retained column, the gross saving is
546.186909 CPU seconds. Allow 96.186909 s for replication,
access and transfer. Net sensitivity −450 CPU seconds, zero
μG, +16000 B. This requires actual sharing across cuts and
a guard cost scaling with evaluation count. Retain the old
calculation for any cell lacking the bank equality or support
bounds. Pilot both branches and the general branch together.
