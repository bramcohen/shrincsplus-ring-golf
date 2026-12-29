# A slot bound for the final 2,752 HT3 batch

## Approach

Keep the existing fixed-batch history. Replace only the outer
step allowance. Track remaining comparisons and unoccupied slots
separately. At a request reserve the old-pair surcharge in the
preceding turn.

## Estimate

With r previous records, capacity c, f turns and a available
slots, reserve

    8 f + (7r + 8 + 7(r+c) + 58) a + 8c + 10.

The bound includes the final filter. For r ≤ c = 7,183 and
two input lists of at most 1,492 records, the batch including
setup takes at most 1,101,857,280 steps. The residual cycle
price adds 17 times the actual number of blocks.

## Proof

Each miss, row change or loop exit fits eight steps. Reuse
occupies a slot. A request spends that slot on lookup, hash
and reply. The remaining slots therefore pay all future lookup
costs. Apply the original filter and cursor induction with these
inequalities and preserve the original batch trace.
