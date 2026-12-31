# Share the three face charges without weakening positivity

Start from the six files at 9f2138d9b, including the associated
TrioOptionalWide outside the root closure. Expanding WideLoad
recovers 74 of the 75 old theorem headers across these modules.
The remaining positiveWide proof in the proposal requires
WideLoad q. For example at q = 0 that premise is false, but the
old inequality still holds with allowance 1/100. Keep the old
allowanceWide definition, the following original signature and
its proof in Window.Early. Restore both local uses to pass q.

```lean
theorem positiveWide (q : ℕ) (r b : Bool) : 0 < allowanceWide q r b
```

Split on the two Booleans, then the load equalities. Every branch
is a positive numeral divided by 100, including the fallback.
Budget comparisons use the same 13 values on the specified range.

Use Window.Latest's face inequality in place of the separate
latest charge proof. The target is

```lean
theorem chargeThree :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) +
      amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) +
      amount 8 (fourthEarlier 8) + 352614/10^9
```

For i in 6, 7 and 8 decide layer i = 0 and WideLoad (load i).
Early.earlyClosedWide gives the required early moment bound.
Applying estimateEarlyFace and then jointAllowanceFace bounds
each left term by the matching fourthEarlier term plus markFeeFace i.
Add and regroup. The three fees sum to at most 352614/10^9 by
kernel decision. For the ModelFinish callers reuse the same early
estimate and compose with the three numerical inequalities
capAWide (load i) ≤ capA (load i). The imported conclusion
earlyGoal i is unchanged.

Keep the separate 33 optional price and fee proofs. Rebuild all
six external callers plus TrioOptionalWide. The static 41-root
closure sheds TrioLatestFinish and TrioJointFinish, 8682 bytes
in total. Their original files remain available.

## Isolated S30 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the ExtensionSplit group.
The reference change is 2ca184d20. Keep unrelated suppliers at
the parent revision. Probe the 41 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
