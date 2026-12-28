# Extending the invoice table to every valid state

## Approach

Fill the entire triangular table of pooled invoices. Store detailed
invoices only for the eligible rows requested by the six-degree
replay. For all other queries the pooled entry provides an upper
bound. This makes the invoice bound apply to every valid state
without a separate proof that the replay visited all reachable rows.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_full_bills.py`.
The [check](scripts/late_direct_full_bills.py) fills 26,466 pooled
entries and 92,022 detailed entries, with 93,012 positions allocated
for the latter. The two sets of prices and the two maps between
directory ranks and positions take 578,015 hexadecimal digits.
All previously read prices remain unchanged. The 66 upper cells
still give 723,135,702 direct ticks including the low cells.

## Proof

At a state of size k+r at most n, the pooled invoice is the sum
over the four dates of the block. The detailed invoice, when
eligible, is the minimum of this sum and the corresponding sum
on the retained state. Hence a bound on the pooled sum suffices
for every missing row. To use the minimum, check both sums and
verify that the state reconstructed from the selected position
equals the query. A value increased by one distinguishes a stored
zero price from an absent entry. Checking each nonempty position
in turn covers every accepted lookup. For a pooled continuation
use r = n-k, which is in the triangle whenever k is at most n.
