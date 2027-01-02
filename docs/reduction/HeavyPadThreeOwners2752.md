# Three owner exclusions suffice for the heavy padding bound

The H-pad route upper-bounds the existing unrestricted heavy
bill at omitted loads by proved bills at retained loads. The
same formal event and same heavy and final security caps apply.
The local one-ticket comparison can use a factor u/(u-3) with
u = Event.width k.

## Fixed old bucket, target and new turn word

Suppose `deepAt j k q a r` holds. Write S for
`Sibling (Event.path k r) j`. The `First` premise contains
both the failure of `Direct` and the failure of `Immediate`
at j. Choose a Boolean b for which no old label has
`Pair (pathSite (j+1)) (step S b)`. Write Y = `step S b`.

Append a ticket x. First forbid an owner whose path at time j
is a parent of S, where parent means `Pair` as in
`Alias29ContactsGuard`. For either Boolean direction a parent
satisfies one equation `step z direction = S`. The same-bit
step is injective on the 2049 sites. Indeed equality implies
`2*(z-z') = 0` modulo 2049, and 2 is invertible. For fixed
turns, iterating these injective maps makes the site at any
time injective in the starting owner, which is embedded in
the sites by `Event.path`. Thus at most two owner residues
are excluded by this first check. It prevents both a visit
to S at j+1 and a proposed send to S from j, regardless of
the new rank digits.

The two possible parents of Y at time j+1 include S, because
Y = `step S b`. The first exclusion already prevents the
new path from visiting S at j+1. For the opposite Boolean
direction, at most one additional owner residue has that
parent of Y as its site at j+1. With that residue excluded,
x cannot satisfy the missing `Immediate` branch. The union
therefore contains at most three owners for each fixed
new turn word. This argument applies to every new rank word.

Every older ticket remains at its original index under
`Batch.append` and `Fin.castSucc`. The earlier
`Direct ∨ Immediate` witnesses survive under that injection.
`Event.joined_mono` transports the Joined parts of all old
validity witnesses. The GoodSend parts and the Guard
witnesses transport by the same inclusion used in
`Event.monotone`. This preserves `Event.regular` directly.
Use the two exclusions above for the negative premises at j.
The resulting event is `deepAt j k (q+1) (Batch.append q (a,x)) r`.

## Exact average and iteration

A ticket is a product `((Fin 64 × Fin (2^46)) × Ranks)`.
Fix the second and third coordinates first. The first
coordinate is uniform on Fin 64 and `Event.owner` is its
remainder modulo u. Since u is 16, 32 or 64, each owner has
exactly 64/u preimages. The fiber over o is enumerated by
`o + u*s` for `s < 64/u`, with uniqueness by quotient and
remainder. Hence at least `(u-3)/u` of appended tickets
preserve the event in each fixed turn and rank fiber.

Let `M(q)` be `prob q (deepAt j k q)`. Pointwise in a,r,
the new-date indicator averaged over x is at least
`((u-3)/u) * Masks.ind (deepAt j k q a r)`. For a false
old indicator this follows from nonnegativity. Average over
a and r and exchange the finite averages over r and x.
`Batch.appended` and the product-mean identity combine
a,x into the uniform `Bucket (q+1)`. This yields
`((u-3)/u) * M(q) ≤ M(q+1)`. The factor is positive,
so for q ≤ q' iteration gives

```text
M(q) ≤ (u/(u-3))^(q'-q) * M(q').
```

The proof uses the original product of finite uniform draws.
It does not require an optimized retained schedule to be
monotone in the load. When applying the weighted bill, use
the unrestricted early and middle comparisons at the
retained load before multiplying by W(q)/W(q'). Preserve
the same spill accounting as H-pad. Reprice the omitted
load set with exact rationals. The improved factor decreases
each padding charge, but a larger dropped set still needs a
checked residual budget and a matched byte count.
[Original H-pad proposal](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296083481)

## Repriced load set

Use the three `Alias29Pooled.bank` lists and the
`Uniform2752LargeOriginalCaps` rows with both exit discounts
from `Uniform2752LargeDirect` at width 32 and load 29.
Let c(k,q) = firstPrice(k,q) + midPrice(k,q). For each omitted
q with next retained load r, use this extra charge:

```text
sum_k [ bank(k,q)/bank(k,r) * (u/(u-3))^(r-q)
          * (c(k,r) + 21242) - c(k,q) ].
```

Keep the original spill in the baseline. This is conservative
even when several omitted loads reuse the same retained load.
For each consecutive kept pair p,r, precompute the rational
sum of these charges for p < q < r. Start with load 29 kept,
end at load 45 kept, and minimize by a dynamic program keyed by
the final kept load and number omitted. A predecessor p adds
one segment charge and increases the omitted count by r-p-1.
Ceil only the final rational sum.

Using four exclusions reproduced 120,041,076 ticks for the
published seven-load proposal. With three exclusions the same
set {33,35,37,39,41,43,44} costs **109,958,397 ticks**,
leaving **13,804,352** of the 123,762,749 available ticks.
The published six-load set costs **69,840,549 ticks**.
The cheapest eight-load set in this model costs
**184,402,192 ticks** and omits {32,34,36,38,39,41,43,44}.
Thus the stronger argument gives more room for rounding and
may share its remaining margin under one heavy ledger.
It leaves the maximum seven-load removal unchanged within
this model.
