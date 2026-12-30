# Reached rows and first-pass orders at 2,752

## Approach

Take the all-zero reference replacement before looking at the sampled row.
Use failed_local with this reference to test only a reached stage.
Apply the nested order certificate from SignLogOrders2752.

## Estimate

Reachability is a deterministic implication on each sample. The
unreached case needs no loss allowance. In the reached case use
the old-prefix loss, without the additional enlarged shortage term.

## Proof

If the reference never reaches the row, a failed replacement would
contradict failed_local. For the existential PricedInput witness
LocalInput.priced chooses carry zero, no defect and consecutive indices. There are
enough indices since the price is below the size of the draw table.
No successful or failing scan is asserted for that list.

Otherwise obtain the order on the nondraw coordinates with a carry
fixed at the reference. Apply failed_local to a failing replacement,
then invoke the local simulation. It gives a failed scan on the
available alternating order. Take the priced prefix using failed_take.
Its length and distinctness follow from the old square certificate.
The producer and consumer use the same packet indexing and tape.

## Lean

SignLogOrderReached2752 gives Orders.priced_of_reached for each
header. Slot coverage and local execution remain
explicit. Locations.rate_of_priced consumes the result.
