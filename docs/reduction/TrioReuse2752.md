# One Trio estimate for the overlapping loads

Use the wide route already imported by FaceWide. The narrow route
is needed for the same three loads by two clients. Both can instead
use strictly stronger established bounds.

In LatestWide replace the import of TrioLatestFinish by TrioEarlyCompose
and TrioLatestRate. In Window.Early, after the section variables D and
p used in usageWide, supply the missing charge under a fresh name and
replace the two references in digitsWide.

```lean
def chargeWide (c : Fin q) (x : Fin q → Pair) :=
  value D (raw D p x) c false + value D (raw D p x) c true
```

Use the original theorem statements of ModelFinish.jointFromSiblings
and TwinJoint (the consumer of chargeLatest). Inline the following
specializations or give them new names. For each i = 6,7,8 separately
the exact desired term has type Window.earlyGoal i.

```lean
theorem early6 : earlyGoal 6 := by
  intro E hE P hP S
  exact (Early.earlyClosedWide 6 (by decide) (by decide) E hE P hP S).trans
    (show capAWide (load 6) ≤ capA (load 6) by decide +kernel)
```

The three comparisons are 57927 ≤ 59584, 67118 ≤ 69013 and
77463 ≤ 79596. The left sides inside earlyGoal and earlyGoalWide
are definitionally the same second moments. Supply these three terms
to finalInputs. In Window.Latest use

```lean
theorem chargeThree :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) +
      amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) +
      amount 8 (fourthEarlier 8) + 352614/10^9 := by
  linarith only [price16, price17, price18]
```

The three numerators sum to 341821634, below 352614000 at scale
10^12. Use chargeThree at the TwinJoint call. Keep the old ceiling,
so no downstream arithmetic and no μG credit changes. Make the
three clients ModelFinish, TwinJoint and ExtensionSplit import
LatestWide in place of the old finishes. No proof from ExtensionSplit
uses a narrow conclusion. Preserve both old files for other roots.
The two optional files had 2,202 and 3,743 planned B respectively.
Subtract the added code before pricing. The graph of the two new
prerequisites reaches none of the clients or the old finishes.

This reduction does not justify discarding the shared early or
window estimates. They feed the 13-load result directly.
