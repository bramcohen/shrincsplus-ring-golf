# Production seed and fee coverage

Specialize WarmTickets and RadiusTickets at the published grid. Reuse
the existing zero-seed exclusion, 7-step guarded policy, and first-step
injection. Let values be GridInvoice.bill grid WarmCore.Cube16B8.data.
GridInvoice.permitted applied to Capped.validated and Cube16B8.valid
proves Accepted grid K values for every width policy K. Its fine
inequality uses runValid for each member of unionFine and finalUpper
for every digit. The fallback uses looseUpper for every l ≤ q, with
the max against zero. No assumption on the policy or the terminal
bill is needed for these pointwise checks.

In Adjusted.Tight.Bulk.Tickets the direct consequence is

```lean
theorem production_tail (K : GridInvoice.WidthPolicy) :
    WarmTail 4 (adjustment 4 grid K values)
```

Apply grid_tail with the proofs above. This retains each signed charge
difference. For the combined bill take the supplied GridInvoice.charge
route throughout. It already covers loads five through seven. Never
add the separate Funded.advance adjustments on this route.

In Radius.Reuse.Later.Walk2752.Source2752.Terminal use

```lean
theorem production_retained (S : Thresholds)
    (score : ∀ t : Fin 28, 6 ≤ t.val+1 → ScoresAt (loadCuts S t) t)
    (now : Current) (K : Bulk.GridInvoice.WidthPolicy) :
    (∑ i : Fin 26, retainedAt i) ≤
      Bulk.GridInvoice.charge grid K Bulk.Tickets.values + 114847216979 / 10^9 + 123/1000
```

Apply retained_tickets with Reuse.check_grid and Reuse.ready_grid
from WalkGuardGrid, each of which works for every t and S.
Pass permitted for the same K. The remaining numerical inputs are
the three width scores for each of 23 loads, and the Warm charge
comparison against the selected allowance. No change in μG.
