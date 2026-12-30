# Following an accepted lower offer

## Approach

Use the positive direction of the callback lemma. Fix a list for which
the pure search succeeds. At a live head, assume its actual packet answer
equals the answer indexed by that head, the carry is the requested one,
and the pair has no veto. These premises concern the current state only.

## Estimate

Entry costs 40 steps, the callback takes at most 12,179 and the return
takes at most 25. Thus one successful or continuing round uses at most
12,244 steps. The list length fits in the remaining slots. After dropping
a head with a successful suffix there is at least one slot left.

## Proof

Keep the status from decision_return. A successful pure search rules
out a four. On an immediate acceptance use the selected children to
build the end report. On a continuation exclude the empty counter using
the suffix length. The completed callback supplies both the next
refusal count and the resume state. This argument requires no claim
about the order after a list has ended.

## Lean

SignLogCapWin2752 proves the one-step result for the three lower layers.
The check enumerates all refusal counts and counter boundaries on a small
example and checks the cost sum.
