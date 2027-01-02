# RP-2. LateWeighted bank-zero pilot

The existing `Node.fits` at date t compares the
price p times f = base^(t % 4 + 1) · 1000
with b = unit · credit · inflation(t/4).
All quantities are natural numbers. For each node
and each terminal or regular-close mode, use
one affine choice with constant equal to the
existing `quickPrice` and no predecessor terms.
Use scale one and ticks b / f with natural
division. The checker shows p ≤ b/f since
`quick_eq` identifies the candidate price with
`rankPrice` from the original definition. Hence
p·f ≤ (b/f)·f ≤ b, by monotonicity of
multiplication and `Nat.div_mul_le_self).
The rounded-down number here is the existing
budget expressed in price units. It is the
checked upper bound on the price, as opposed to
rounding down the candidate price itself.

Use the current `walks` and `arranged` traversal
and replace its price-test callback. The equivalence
of this traversal to `layer` is already proved by
`walks_eq`. For a bank-end date, the outer cases
are walks at depth one, then the arranged
successors at depths two and three. Both
the stop list and the regular-close list are
checked for each such node. For earlier dates
only the stop list is needed. The existing
`full_members` argument makes this exact coverage
independent of the choice of test callback. Thus
it also establishes the same `Date t` for the pilot.

At date 3, swap the callback while using
`moments0` and its checked table unchanged.
This lets the packer discard the two old price
trees for that date if the closure has no other
consumer. Start with the ten existing first-slot
chunks so a slow calculation in one chunk can
be diagnosed in isolation. The exact same
bridge applies to dates 0 through 2. The packed
measurement compares the same declaration root
before and after the substitution. A standalone
pilot may drop unrelated declarations, so its
standalone byte count cannot establish a
whole-submission saving.
