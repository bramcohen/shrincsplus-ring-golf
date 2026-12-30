# Both outcomes from tree and owner reports

## Approach

Fix one selected place and one physical HT2 request. Supply a report
there, a report for each next request with its selected target, and the
owner report at the ring. Use one shared sequence of ready predicates.

## Estimate

The total allowance is the sum of the four request caps, three reveal
and call lengths, and 45 steps for a failure handler and restore. Each
stopped segment fits its fuel when the combined allowance does. No
numerical bound on report production is asserted.

## Proof

Use the request theorem at HT2 and the preceding ready predicate at
each of HT1, HT0 and owner. Substitute these comparisons in the paired
agreement theorem. The model places retain their exact successive
coordinates. The incoming target at HT2 is ignored by the model.
