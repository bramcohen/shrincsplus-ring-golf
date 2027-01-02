# Pooling H3 closing moves before thinning

The existing HeavyLossDual argument pays for rational steps on
arbitrary nonnegative continuations. At a closing step a smaller
integer upper operator is available. Pool only **after** testing
the existing cut, and after resetting the source. States below
the cut still contribute their full pending weight to the loss.

Fix the non-mask fields (k,count,pending,flags,group) of the reset
state s. Put b=2^(t%4). Use three prices on the original masks.

* Skip takes the multiset of all active and retired masks.
* Join and leave both add one b to this multiset.
* Old applies Marks.update with k and b to the original marks,
  retaining its k>3 exception.

At closing the target clears the lists. Thus only the rank price
can still depend on a split. A split preserves the union with
multiplicity, so Skip, Join and Leave use exactly the indicated
prices by rankPermutation. Old can occur only for i=k survivors.
This is explicit in moves except on the final date, when the
outer filter already forces it. With l active marks (l≤k), the
anonymous count a is at most k−l. If i=k, every active mark must
survive. The split then has all original active masks and no new
retirements. This proves the Old clause even on the final date.

For any function f of survivor count, summing
choose(k−l,a) f(a+number of surviving explicit marks) over all
splits and a=0…k−l gives the sum of choose(k,i) f(i) over i=0…k.
Indeed removing one explicit mark replaces f(x) by f(x)+f(x+1).
Pascal's identity turns that into one extra anonymous mark. This
counts identical masks as separate choices. The last-date filter
is part of f. The linearity scale_moves isolates the binomial
coefficient.

For each non-mask key and price type store the integer sum
P = Σ_s weight(s)·rankPrice(type,s). For each i and mode use the
ordinary moves at base choose(k,i), suppressing i≠k on the last
date. Emit to the cleared target the ceiling of

    P[move.check] · move.weight / 2^(move.shift+48).

All factors outside P are shared. Distributivity gives precisely
the unrounded rational continuation on the kept layer before
taking these ceilings. The ceilings dominate that continuation.
There is no assertion of equality to the old rounded layer.
Subsequent thresholds apply to the new layer. Carry the same
Counts invariant by observing that the chosen i is realized by
some split, or directly by the existing move-count inequalities.
The dual loss induction needs only that invariant and the step
inequality. In particular old numerical results do not establish
the new cap checks.

A standalone integer probe at width 16, load 29, date 36, cut 110
takes 324619 retained entries at t=35 to 11455 non-mask keys
before the move loop. It executes 579852 positive-rate emissions
there. All nine ceilings still sum to the installed cap. This
optimization does not address the preceding non-closing steps.
