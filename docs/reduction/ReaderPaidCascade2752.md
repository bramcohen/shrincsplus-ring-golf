# A successful paid cascade clears the upper failure fields

For one paid step, suppose its successor selector returns
`some o` on the table at address `a`. The step's tag is a map
of its predecessor, so the predecessor must be present. The tag
therefore has the form `some (a,t,c)`, where `t` is the table's
endpoint tag and `c` is the retained predecessor carry.

The selector's definition provides a successful cylinder whose
examined cells match the current block. If the row were in
`UpperRow.W`, its zero witness would carry the same tag and the
same block. Equality of the tags identifies its input pair
`(t,c)`. The paid row's `separate` theorem excludes a zero on
that input and block. Thus the exact one-step implication is

```lean
theorem Step.next_some_clear
    (paid : ∀ a, Paid (R.J a) l)
    (zeroEq : s.zero = fun a => (paid a).zero)
    (h : s.next hb (fun a t c => ((paid a).successes t c).select) a x = some o) :
    (s.prev a x).isSome = true ∧ ¬ (s.row hb).W a x
```

Apply this implication to the branch step when
`rec0 hb C p.2 x = some o`. Its predecessor is the suffix
selector and is present, so apply the implication to the suffix
step at `p.2.2`. The suffix predecessor is the top selector;
apply it to the top step at `p.2.2.2`. Their three exclusions
are exactly `clearAt hb C p x`. The owner carry now equals
`outCarry 0 _ o p.1` by unfolding its map and default.
Consequently a successful branch record plus a first owner exit
at that recorded carry suffices for membership in the census
keep set, with no separate upper-clearance assumption.

Clearance alone does not produce a branch record. In a toy
cascade with an absent first predecessor each lower step is
disabled and hence has no zero witness. All three upper failure
predicates are false, but every successor is absent. The return
direction would require additional hypotheses about successful
record coverage.

For a physical receipt, `paidBase_covers` supplies the first
record when its tagged launch reads agree, and `paid_covers`
supplies a matching cylinder and the output carry at each actual
lower success. The theorem here discharges the negative
failure-field obligations once the three matching records have
been assembled on the specific shifted table.
