# A common mask for prefix openings and observed frames

The current posterior service sets its accepted predicate to
`Source.Wins`. The frame argument therefore asks for equality
with the census verdict on observed picked places. If the
consumer can choose an accepted predicate when constructing the
service, there is a weaker exact feasibility test.

Fix a source `s`, its domain `D`, a set of observed places
`Seen : P → Prop`, and a verdict `B : P → Prop` that is fixed
for the row. The exact statement is

```lean
theorem prefixMask_agrees_iff (Seen B : P → Prop) :
    (∃ A, s.PrefixMask D A ∧ ∀ p, Seen p → (A p ↔ B p)) ↔
      (∀ p, s.Wins D p → ¬ s.Before D p) ∧
      (∀ p, Seen p → s.Wins D p → B p) ∧
      (∀ p, Seen p → s.Before D p → ¬ B p)
```

Necessity follows because the prefix condition requires acceptance
of every winning place and rejection of every earlier place. At a
seen place these requirements transfer to the observed verdict.

For sufficiency, set `A p := s.Wins D p ∨ (Seen p ∧ B p)`.
Every winning place is accepted. An earlier place cannot be in the
first part by the first premise, and it cannot be in the second
part by the third premise. At a seen place, membership in the
first part implies the verdict by the second premise. Membership
in the second part directly implies the verdict. Conversely a
positive verdict at a seen place is in the second part.

For a live posterior row take `Seen p` to mean that some observed
word in that row picks `p` at the normalized pair, and `B p` to
mean membership in the shifted census set. `B` is independent of
the message cell. The existing prefix replay can supply the first
premise when a reached replay witness is available. The other
premises concern winning and earlier places only. In particular,
the construction can accept a seen place that passes the census
without requiring a successful signature at that place. A
three-place example is a winning place, an earlier place, and a
third seen place whose verdict is positive. With the third place
outside the winning and earlier sets, the common predicate exists
and differs from the winning set there.

This is a feasibility theorem for the accepted predicate. It does
not transport the existing attached gate or its service payload
under a change of predicate. A consumer using the constructed
predicate must build its attached service with that predicate and
prove the two census implications at the relevant cells.
