# Upward rounding for the two retained lists

Use Uniform2752RetainedConcrete at d298a023a4c94b023c88aa57bf3b4678a413715a.
The two target statements in Retained.Compact stay exactly

```lean
theorem early_budget :
    W 1 29 * (FirstCover.bill 1 29 (range 26) (amount 1 29 early) +
      spillS (Event.width 1) 29) ≤ firstPrice 1 29 - 1
theorem middle_budget :
    W 1 29 * FirstCover.bill 1 29 (Ico 26 36) (amount 1 29 middle) ≤ midPrice 1 29
```

For each endpoint in [1,2,3,4,5,8,13,20,33] take 48 early entries
or 20 middle ones. The first four early entries have date i and flag
false. For the remaining early slots set t = i+4, and for middle
set t = i+52, with i zero-based inside the endpoint. Read date t/2
and bit t%2. This enumerates exactly the old keys including the missing
true flags at dates below four. In particular the final early pair
has date 25 and the first middle pair has date 26.

Write Q = 2^201. Replace every old amount x by Q ceil(x/Q). All 612
quotients are below 2^36. Store their base-2^36 numeral low slot first.
Division by the corresponding power and reduction modulo 2^36 recovers
each digit since the preceding digits sum to less than that power.
The new units are pointwise greater or equal by addition over matching
keys. Thus each previous Delta inequality survives, including the case
where the previous endpoint contributes zero. Keep all nine blocks per
endpoint checked directly against the new lists. No equality of amounts
or imported proof about the previous constants is required.

For the total checks use denominator 32^29 times 2^200 = 2^345.
From Alias29Pooled take bank 1 at index 29, divide by 2^200, multiply by
2^20 times 10^6, npos 1, acc, 2^127 and 820/(29 times 2826571050756).
This is W 1 29. Add spillS 32 29 inside the early multiplication only.
Exact rational arithmetic gives the following open intervals in ticks.

| list | old weighted total | new weighted total | allowed |
|---|---:|---:|---:|
| early | (46833662.78015, 46833662.78016) | (46833662.79528, 46833662.79529) | 46833663 |
| middle | (1367698.58843, 1367698.58844) | (1367698.59527, 1367698.59528) | 1367699 |

In particular the decimal upper estimate 46833662.780 in RetainedH12752
would be too low for this old early total. This observation concerns
the weighted bound from these entries, without asserting that the actual
bill exceeds the estimate. Both integer claims follow by transitivity
from weighted. The decoder needs no correctness hypothesis since Lean
checks both totals and the directed inequalities on its actual outputs.
