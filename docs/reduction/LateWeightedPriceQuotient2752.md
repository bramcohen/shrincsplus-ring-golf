# RP-2. Exact price classes across LateWeighted dates

The grouping by sorted mask lists in
`LateWeightedCreditGroups2752` can also erase zero masks
and merge dates with the same effective failure mask.
This is an equality for the installed `rankPrice`.

## Remove zero masks

Fix a bank b and let W = `wordCount b`, which is positive.
Let xs be the list obtained from ms by removing its z
zero entries. The folded union of the masks is unchanged,
so every subset visited by `rankCount` is unchanged.
For each visited d and target, a zero entry contributes
`below b target 0 = W` to the product. Commuting natural
multiplication and summing yields `cost_ms(d) = W^z * cost_xs(d)`.
The common factor then comes out of the signed sum:

```
rankCount b fail ms = (W^z : Int) * rankCount b fail xs.
```

Taking `Int.toNat` preserves this scaling since the factor
is nonnegative. The price numerator therefore gains exactly
the factor `W^z` also present in the denominator, because
`ms.length = xs.length + z`. For positive d and M,
`ceilDiv (M*a) (M*d) = ceilDiv a d`, as shown by the
equivalent comparisons `a ≤ d*q` for all natural q.
Apply that equality if xs is nonempty.

If xs is empty and ms is nonempty, all masks are zero.
The folded union is zero and the subset list is exactly
`[0]`, even with a nonzero failure mask. Its one cost is
`W^(ms.length+1)` because each target has a product of
`W^ms.length` and `choices b` contains W targets. The
price is exactly `unit`, which is also the installed
empty-list branch. If ms itself is empty, both calls use
that branch. Thus the quotient preserves every price,
including the all-zero case.

## Bank and effective failure mask

After removing zeros, sort the remaining masks and apply
`price_perm`. Fix t and last, and put
`f = if last then 2^(t % 4) else 0`. If the folded union
has no bit in common with f, every subset d of that union
has `d &&& f = 0`. The disjointness test therefore keeps
the same subsets as for failure mask zero. Every original
mask m also satisfies `m &&& f = 0`, so
`m &&& (d ||| f) = m &&& d`. The inner products and the
signed sum agree with the zero-failure calculation.

Except for the empty branch, `rankPrice` uses t only
through `b = t/4` and this failure mask. Therefore use
the key `(b, f', sorted nonzero masks)`, where `f'` is
zero if f is disjoint from the folded union and is f
otherwise. In particular all four stop dates within the
same bank can share a price for identical masks. A close
date shares that price when its failure bit is absent
from every mask. These comparisons still use the
original date in each node's price factor and credit.

For one key, check the exact quick price of an attained
representative against the minimum of the corresponding
integer credit bounds. `quick_eq` applies with that
bank's checked moments. The key equality transports the
price to every represented node from the existing walk
coverage. Kernel cost depends on the actual key counts
and the grouping work. This quotient alone establishes
no additional packed-size credit.
