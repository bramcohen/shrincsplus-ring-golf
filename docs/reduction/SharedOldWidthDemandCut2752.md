# Bound the next physical draw by a supplied old-width cutoff

Let `q` be the physical catalogue line at an internal frame. The frame
has emitted `n` outputs, its cursor is zero, and its current half-step
is `t`. The `Front q n t []` predicate gives `(q.past t).length = n`.
Suppose the budget calls for `T` outputs, `n < T`, and a half-step cutoff
`c` already supplies at least `T` matches in `q.past c`. The discovery
list is monotone by prefix in the half-step index. If `c ≤ t`, then
its length at `c` is at most `n`, a contradiction. Thus `t < c`.
This implication compares two finite prefixes and permits a physical
catalogue wider than the priced catalogue.

Choose `c = reach rho T` for the priced residue tape. It is enough to
identify the discovery count at that one cutoff with the residue
count there and prove the residue tape has its first `T` matches.
The supplier selected at a physical zero-cursor descent has exactly
`t/2` existing records by `Shape.drawn` and `made_none`. The supplier
is the left child at even `t` and the right child at odd `t`. From
`t < c`, its existing count is strictly below `(c+1)/2` on the left
and `c/2` on the right. This gives the exact descent room used by
`RecordBudget.step`.

For nonroot frames the strict pending clause of `RecordBudget`
provides `n < T`. For the root let the allowed offer prefix end at an
actual screened hit and price only that many offers. The current ideal
next key belongs to the first `T` entries of the catalogue's full
order. In a `Demand` witness it is also the entry at ordinal `n`.
The full catalogue order has unique packed keys because its two child
lists are distinct internally, `disc_nodup` preserves that property,
and `pack` is injective. The two positions of the same key must agree,
so `n < T` holds before a pending root offer, including at resumed
searches. The last successful offer stops, so the proof needs no
root demand beyond this prefix.

This isolates the remaining input for the ordinary tree bound. Supply
`T ≤ (q.past (reach rho T)).length` for each catalogue frame with an
outstanding request. The ideal geometry and residue replay have to
establish that inequality for the assigned child budgets. A bound on
the full physical width is not among the required inputs.
