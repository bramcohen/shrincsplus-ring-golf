# Guard displacement and comparator allowance in WSR283

W21.81 updates W21.73 with the W21.74, 75 and 80 cuts and
WholeProfileWeights2752 at 3c1ff281c. W21.79 is optional.
This calculation takes no additional credit. All times are
conditional. Use the flat C56 construction with 283 serial
launches of 9.40 wall seconds and two available cores. Keep
the E placeholder. Unknown C replacement work, comparison,
replay, changed peaks and other costs remain to be priced.

## Attribution

Use the PC and PQ baseline in W21.73. Assume the changed
guard and other Step work is outside the mandatory singletons.
Allocate the six FullLow changes to the serial donors. Charge
the additional 20 CPU seconds of W21.55 as serial. The size
change is relative to PC, PQ and S5. Keep all launches even
when a donor disappears. Require the same placement and
reprice against the actual build if it changes.

| Set | Pooled saving x | Serial saving y | Serial extra e | Size B |
|---|---:|---:|---:|---:|
| 55, 62–66, 71, 74–75, 80 | 1300 | 1030 | 20 | −314000 |
| Same plus 79 | 1450 | 1030 | 20 | −290000 |

For the first set the body changes by −2310 CPU s. This is
separate from the 1010 s reduction in compulsory idle under
the one-core donor assumption. Include no selectorBill credit.
Use the precise heavy and E sum 9191.854815 from the profile
partition when all 45 singleton bodies are serial.

## Rejection test

For gross serial allocation D, net build body B, and extra
nonoverlapping elapsed time T require

    B + D − y + e + 18.8·283 + 2T ≤ 72000.

Here B = 60640.995204 − x − y + e. Even perfect scheduling
of every nonserial body cannot evade the inequality. At the
other prices of the first set, with guard displacement g
and all 45 singleton bodies serial, this gives the following
test in microseconds.

~~~lean
theorem guard_replay_required (g T : ℕ)
    (feasible : 60640995204 + 9191854815 + 18800000*283 +
      2*20000000 + 2*T ≤ 72000000000 + 850000000 + g + 2*1030000000) :
    283250019 + 2*T ≤ g
~~~

Collect constants and cancel the common addends. Thus even
with zero extra time the guard must save 283.250019 CPU s.
At g=450 only 83.3749905 wall seconds remain. With W21.79
fully realized the minimum drops to 133.250019 s and room
increases to 158.3749905 wall seconds. At T=0 the first set
permits at most 291 launches under the all-45 assumption.
Under TR14 the cap is 287 even with ideal use of two cores
for every body and no compulsory idle.

## Profile sensitivity

Following WholeProfileReport2752 let K be checker seconds
at the profiling speed and v positive replay speed relative
to that speed. Require T ≥ K/v plus separate loading,
traversal and all unallocated extra elapsed time. Under the
first set the post-cut profile weights, assuming the same
assignment, are

    K = 634.82 r003 + 188.54 r032 + 7861.74 r009
      + 6836.634815 qHeavy + 17252.925185 qProduct
      + 1325.22 qE + 24211.115204 qResidual + 20 qNew.

Give the new serial work its own fraction. The weights sum
to 58330.995204. Do not count a checker twice if the measured
elapsed baseline already includes the same replay.

| D | Spare worker s | Max common K/body at v=1, ppm | Max ordinary only, ppm |
|---:|---:|---:|---:|
| 6774.91 | 2583.694796 | 22146 | 148742 |
| 8100.13 | 1258.474796 | 10787 | 72450 |
| 9191.854815 | 166.749981 | 1429 | 9599 |

These caps round down to whole parts per million and assume
zero other added time. The last column even sets all excluded
fractions to zero. Thus a common 1% ordinary checker fraction
alone would take 86.851 s at v=1 and violate the last case.
For unequal ratios apply the weighted expression directly.
This says nothing about actual measured ratios or whether C
and E can be made to pass.

Run python3 -I -B docs/reduction/scripts/ReaderReplayBudget2752.py.
Output digest with LF
3c11dcb38b1350567e5ef784453cc83e84693bc698dc71a38e9ea56787d32878.
