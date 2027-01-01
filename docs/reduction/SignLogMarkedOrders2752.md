# Reached orders for the marked 2,752 signer

## Approach

Specialize ReachedOrder to the same loaded state, mark gate, painted
table and updated digest tape as MarkedSearch.

## Estimate

The conversion is pointwise with no additional loss or change of
domain. The existing enlarged-domain argument covers all one-block
judge packets.

## Proof

Fix the domain and one-block membership witness. At each ready,
selected, eligible frame, use logReplay on that domain and the
all-zero reference in priced_of_reached. This supplies the exact
PricedInput required for that frame. Quantifying over the frames
gives MarkedSearch. Apply markedRows for HasRows.

## Lean

SignLogMarkedOrders2752 provides markedSearch_of_orders and
markedRows_of_orders. Both retain the reached execution premise.
