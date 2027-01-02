# Width-specific block charge on the Owner first-seek tape

For a reached Owner visit, use the physical `Front` from
`firstSeeksWithRows`. Its ring entry and first seek are the states
`s` and `a`. The claim is that there are an instruction count
`i` and a list `qs` with

```lean
Prefix image x.h ownerStop s a i ∧
TracePrefix x.h ownerStop s a i qs ∧
(∀ q ∈ qs, permitted (.leaf x.p) q) ∧
(qs.map Query.blocks).sum = RingRows.price (height x.p).value.toNat 44 ∧
i ≤ 33688579
```

This is the fixed ring construction charge. The later Owner search
and the 97-block allowance are separate parts of the invoice.

## Keep the block index on the same permitted execution

In `Stamped h s t b o`, keep the exact trace that witnesses
permission and add its block sum as an equality to `b`. The trace
itself already exists inside `good`. Preserve the old
`Stamped.trace` by projecting away the equality.

The ring row constructors suffice:

- The reflexive and ordinary cases carry an empty list and block sum
  zero.
- The HASH case carries the singleton `[hashInput s]`. The existing
  `Port` proof yields the same one-block packet
  `mkQuery 1 … words` that the permission proof uses. Its sum is one.
- Composition concatenates the two lists, composes both stopped
  prefixes at the shared state, uses membership in an append for
  permission, and adds their exact block sums. Weakening keeps the
  same tape and only changes the ordinary instruction allowance.

These cases cover the ring descent through
`descendStamped` and `descendLogged`, which use those constructors.
In `rowsTracedWithCopy`, prefix the row tape with the metadata run
and suffix it with the row-two copy, both of which have empty
tapes. The existing `blocks_price` rewrite identifies the sum as
`price d 44`. Carry the resulting priced `RowTrace` through
`clearTraced` and `clearLogged`. At each search constructor append
the empty `seekHeaders` tape. Retain the physical receipt in
`TracedSearch` and copy it into the `Front` it constructs. Keep
`actual` and `actualTrace` as projections for the older users of
the cycle budget.

The number equality follows for the very tape that reaches the
first seek of this `Front`. Two executions that happen to reach the
same state at different instruction counts would not by themselves
justify equating the query lists.

## Width and scope

Use `price 4 44 = 780143`, `price 5 44 = 793974`, and
`price 6 44 = 807293`, from `RingRows.prices` and
`Uniform2754.Calls.exactCosts`. Under the route's width-to-height
identity these charges are `ownerFixedBlocks w`. Replacing all
three charges by 807293 spends an extra 27150 at width 16, above
the 10680 whole-cache slack. The exact width therefore matters
even before the search invoice is connected.

The fixed receipt does not classify any calls after the first
seek. The remaining hard bound must separately charge each tip or
internal production to its unique position, each menu fill to
its newly cached cell, and each offer to its one-unit debit.
