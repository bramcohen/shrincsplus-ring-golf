# Pair charges and mask cells

## MorePairs

Keep the charge implementation at 33e3db33f. Move the original
ProductRow, count, rows and checked proof into MorePairsAudit,
importing MorePairs and reopening Short2755.Primary.MorePairs.

```lean
theorem checked :
    rows.map (fun z => (z.1,z.2.2.length+1)) = indices ∧
    rows.map (fun z => (z.1,z.2.1)) = indices ∧
    rows.map (fun z => count z.2.2) = totals
```

For size k each row has k-1 entries. At zero-based position j
the contribution is the sum of four coordinates times the
binomial coefficient for choosing j+1 of k. Recomputing all
575 entries matched all 31 totals. Keep the original kernel
decision as a separate build target. The proof concerns literal
consistency. It supplies no bound on its own.

Flex uses MorePairs.charge. The checked calls in Flex take
arguments and cannot refer to the closed conjunction above.
The charged module retains

```lean
theorem fits (w : Row) (hw : w ∈ tightTable) :
    charge w ≤ fraction * (part true w).v ∧
    charge w/(4*d .equal) + free * (part true w).m ≤ Shared.active w
```

Split membership into the nine cases. Each comparison reduces
using the original totals and rates. The bridge adds the mean
bound to the existing allFit inequality and the combined charge
bound to the second part of fits. All inputs to Shared.close
therefore remain available without the literal consistency proof.
The saving is for the import closure only.

## Pair batches

Use 32b94b58f. In the Pair namespace the new proposal satisfies

```lean
theorem proposal_eq (m n : Mask) : block m n = proposal m n
```

Expand the two intermediate lists. The resulting nested weighted
sum is the right side of fastBlock, proving the equation. Each
of 36 unordered mask pairs uses the same two masks in the proposed
value and the checked equation. For example

```lean
theorem check00 : block (false,false,false) (false,false,false) = v00
theorem complete : ∀ m n, block m n = known m n
```

For the first statement rewrite with fastBlock and check the
evaluated value in the kernel. For the second, split on six
Boolean coordinates. Use a direct certificate for 36 cases and
swapped followed by the reversed certificate for the other 28.
Retain PairFinish's separate integer arithmetic check.

## Isolated S20 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the PairBatch0 group.
The reference change is ffeb67f75. Keep unrelated suppliers at
the parent revision. Probe the 41 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
