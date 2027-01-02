# RP-2. Exact tag erasure at the page boundary

The proposed tag quotient can use the
original directPrices.invoices. An arbitrary
upper invoice table may distinguish the tags.
Use its maximum on each quotient group if
continuing to use that table.

## Equal invoices on empty cohorts

In Invoice.shape, strip with cohort count
zero is empty for every badge argument.
Thus x = 0 makes the fine invoice independent
of tx. When y = z = 0 it is independent of
ty and tz. The second claim needs both zero
counts because the last strip uses the sum
of the two badges. The shape guard depends
on counts and is unchanged. Invoice.readyEq
transfers the equality on the valid shape.
Outside that guard both ready prices are
zero. Prices.choice either uses that same
fine price or a pooled price depending
only on counts.

The terminal sheet uses the same detailed
rate list and the selected price, so
replacing one of these empty tags preserves
its kept charge. In book, eligibility and
the pooled baseline also depend only on
the age and counts. Ineligible rows and
blocks before eight therefore have
tag-independent invoices without the
empty-cohort condition.

## Equality in the recurrence

If y = 0, erasing ty leaves rates unchanged.
A depth-one successor does not read ty.
A depth-two successor carries tx but not ty.
At depth three, move has a zero last count
because the original y is zero, so its last
tag is zero as well. High and pool lookups
do not read ty. Hence the continuation is
identical in any given next page. When the
row is before block eight, has y = z = 0,
or is detail-ineligible, its invoice is
also identical and advance gives equality.

The continuation rates do not read tx.
When b ≥ 1 and k > 5 or k+x+y ≥ 10, every
admitted low j gives depth one. All low
successors are independent of tx in this
case. The condition also makes the detailed
invoice ineligible. This gives equality
without a hypothesis on the next page.

For the other tx erasure with x = 0, a
depth-two or depth-three successor copies
tx into a tag whose count y' is zero.
Use the preceding ty erasure on the next
true page. It applies in the following
cases.

- At b ≤ 6 the next invoice is zero.
- At original y = 0, a depth-three
  successor has last count zero. A
  depth-two successor is detail-ineligible.
- At k+y ≥ 9 with x = 0, any higher-depth
  successor forces k+y = 9 and j = k.
  A depth-three move then keeps the last
  count y, since k+y ≤ n. Its total
  count is 9 and is detail-ineligible.
  The depth-two case is again ineligible.

The current row has x = 0, so its own
invoice is unchanged by the empty strip
argument. At block ten the continuation
is absent. This proves the equality on
true pages by the existing reverse
recurrence and the ty equality.

Finally, ages two and three have the same
depth choice and shift cases. Their rate
lists agree when z = 0 or when the
age-three last tag is 2. They give the
same invoice when the age-three detail
is ineligible, or before block eight.
This justifies the proposed age merge
where the two states and their needed
destinations are covered.

## Keep the quotient visible to SparseBound

Store only one numeric tick per canonical
state. The SparseBound lookup can still
return some of that tick for each original
covered state mapping to it. Otherwise a
noncanonical state would be unconstrained
by Matches in a local row proof. If a
canonical representative is outside the
chosen directory, its entry must be
supplied or that merge omitted.

This distinguishes equality of the true
pages from equality of an arbitrary
completion. For the checker, prove that
every changed successor maps to the same
canonical key, so the completion has the
same matched value. The invoice and
coverage obligations remain explicit.
The paper gives exact equality conditions
and no additional packed-size credit.
