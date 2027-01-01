# Preserve the Walk cap identity at small loads

WQP is a variant of WQ in WalkSmall2752 at 019abcaef. It takes the
same supplier cut once and claims no additional bytes, seconds or μG.
It excludes WQT. The source interfaces below are at 275c88ebb.

## Invariant

For each active load the three integer allowances add to the published
cap exactly. If the checked ceilings are a,b,c and the cap is n with
a+b+c ≤ n, use (n−(b+c),b,c). Natural subtraction is safe because
b+c ≤ n. The first entry dominates a by the hypothesis, so every
pointwise upper bound survives. The two facts needed in Lean are

```lean
theorem pad_first (a b c n : Nat) (h : a+b+c ≤ n) :
    a ≤ n-(b+c) ∧ n-(b+c)+b+c = n
```

Both conjuncts are linear natural arithmetic. For rational costs
use monotonicity of natural cast and division by the positive denominator.
For the integer firstLimit of SourceTargets2752 the multiplier and
divisor are independent of the allowance. Multiplication and natural
division are monotone in the numerator, also when the divisor is zero.
This proves preservation of an upper bound only. Any cached **equality**
to a firstLimit must be regenerated.

| q | Checked ceilings | Stored row | Sum |
|---|---|---|---:|
| 3 | 5, 1, 1 | 350957698, 1, 1 | 350957700 |
| 4 | 724, 40, 1 | 54626030, 40, 1 | 54626071 |
| 5 | 18755, 1081, 9 | 976934707, 1081, 9 | 976935797 |

I replayed WalkSmall2752.py with the local exact evaluators. Both
directions agreed for each width. The numerator digest was
`3cb536dd02cf893bc7bfd48a0a20556b4a0b67c87ff97efc1ef9ef0408cbd4fd`.
The replay shares input data with WQ and does not certify the Lean rows.

## Implementation contract

In RetainRefinedCaps2752 prepend the stored rows in order to prices,
index by q−3 at q ≥ 3, and retain the zero default outside the upper
range. If old inactive width values matter use index 3 for q < 3
(the old lookup selected the first large row). Set ticks to zero
for q < 3 and the sum of the three widthTicks otherwise. In its namespace

```lean
theorem active_sum (q : Nat) (h : 3 ≤ q) :
    widthTicks q 0 + widthTicks q 1 + widthTicks q 2 = ticks q
```

Unfold ticks and eliminate q < 3 using h. For q ≥ 6 the new index
is (q−6)+3, so dropping the three prefixes restores the old lookup
including out-of-range defaults. For 3 through 5 use the table sums.
Thus ticks is unchanged everywhere, largeTotal and allTotal retain
their statements and refinedSum still totals 114847216979 / 10^9.

In SourceWalkGrid2752 use the WQ widened WidthRows and source_joined
premise 3 ≤ t.val+1. The low structural branch needs 2 ≤ t.val
and t.val ≤ 18. The high branch is unchanged. Retain the original
glue call with n equal to ticks. Its final equality now follows by
active_sum. The same guard rewrite in totalRoom remains valid under
its existing stronger hypothesis. In source_walk the complement of
the zero case implies the new premise. The three paid cases disappear.

This does not supply the widened receipt premises. Require the nine
checks through finalRow, the full import closure and axiom audit,
and measurements of the widened evaluation before adoption.
