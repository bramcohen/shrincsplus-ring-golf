# Fixed HT3 continuations for 2,752

## Approach

Use the same Ended record as the pending-read simulation and
supply the final execution under each fixed hash. Compose ordinary
prefixes, batches and single insertions by their concrete endpoints.

## Estimate

For k steps and b blocks retain k + 17b ordinary cycles. Each new
pair uses 13 ordinary steps, one hash and a reply of at most
50,318 steps with an 18-cycle surcharge. Its ordinary contribution
is bounded by 14 + 50,318 + 17. A preceding batch adds at most its
capacity in blocks and its own loop budget in steps.

## Proof

Combine the exact segment for a batch with the continuation at
the reported state. Add the two cost records and apply the block
bounds. For one insertion choose the actual hash answer, apply
the table reply and then continue at the inserted state. The
caller can weaken the step and block budgets independently.
