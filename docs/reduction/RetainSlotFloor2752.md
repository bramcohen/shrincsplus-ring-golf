# Degree contributed by later selected slots

## Approach and estimate

RetainCards62752 requires a degree floor for every front panel.
The uniform floor in RetainFrontFloor2752 can be increased by the
number of later set bits. At load six and width 16 this predicts all
141 observed minima (46 at two, 55 at three, 32 at four and 8 at
five). Thus it can justify omission of all but 1277 of the 16676
fee requests without evaluating the 141 pairs of front panels.
The prediction is used as a lower bound only. The separate check
in scripts/RetainSlotFloor2752.py verifies 42 intervals containing
1568 positions for loads six through nineteen.

## Proof

As in RetainFrontFloor2752 take μ ≤ min(q,8). Each selected later
slot i satisfies 1 ≤ i ≤ 3. Its root has the form
N − 2μ·2^i for N the invoice at time 29+i with count q.
Use the interval test of RetainFrontMask2752 with M = min(q,8)·2^i,
L = N − 2M, the eight early levels and budget zero. Positivity of L
and the clear mask exclude paths of length zero at every such root.

For arbitrary input rows E, strengthen the feed induction. At degree
n the output vanishes if for every path of length j ≤ n the input
row E(n−j) vanishes. A stop or root zero uses j = 0. A single step
extends a path k by one and (n+1)−(k+1) = n−k. In the series at
index j, a path of length k in the next layer gives k+j in this
one and (n+j)−(k+j) = n−k. Recur at index j+1 with one fewer
degree as before. This proves the statement for any E, hence
an input vanishing below degree B and a list with no paths shorter
than A give an output vanishing below A+B. For A = 0 no path test
is required.

Induction over the later selected slots now raises the floor by one
per slot. Their eight credits are positive and their roots at most
512. Thus the cooked output agrees with feed. Apply the same lemma
to the near first strip with A equal to the uniform floor. Apply it
to the far strip with A one less. The extra push supplies the missing
degree, also when A is zero. Addition and taking the maximum preserve
this bound for every coefficient of the grouped front row. Finally
Low.price_zero gives the claimed tariff omission at each fixed mask.

## Cost

The new checks are three window computations per load
and three eight-level budget-zero support words.
There are no cooked entries to reduce. Each arithmetic mask has at
most 65 positions. Use a single small declaration per load and reuse
the separate proof of the first-strip tests. The recursive proof on
lists does not split over the sixteen masks or enumerate shifts.
