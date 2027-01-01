# Small closed test of the Front stream

At 0f1861482 use chunkA arcsL 23, filter by colOfA arcsL p = 1,
and apply the same exception filter and emit as in
[FrontStream](FrontStream2752.md). Define the routing function by
folding over the rest, 69 and the sorted erased ages, updating x to
71x+d+1. Test bit n of x by division and remainder. Depth 14 uses
bits 13 through 0. Take (q,r,i,h) = (29,66,2,2) and the existing
caps [289,405,637,1101,2029]. This is a closed test of the transition
from arcs to a raw coordinate, before division.

```lean
theorem slice_check :
    splitSum route (rawG 29 66 [289,405,637,1101,2029] 2 2) 14 slice =
      40700010252424606118271243117028241221392426722859314265331675
```

The chunk has 11 paths. The seven column-one paths all have gap 36
and mandatory value 90. They expand to 72 deletion records and 68
distinct complete keys. Of these 25 have two deletions. Compute each
maximum at index zero of the list from levels 2. Multiply once per
distinct key by its fee and multiplicity, then sum. The test asks
the kernel to recompute this number directly.

**The result cannot be added across first arcs.** For example the
two paths [19,25,29,37] and [23,25,29,37] both allow deletion of
their first arc, giving the same key ([25,29,37],[4],31,1,91).
In fact it occurs with first arc 7, 11, 15, 19 and 23. Only the
complete-key partition in FrontBuckets permits addition. Prefix
slices have to merge by key and coordinatewise maximum first.
