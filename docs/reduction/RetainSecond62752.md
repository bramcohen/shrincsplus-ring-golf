# Passing verified first-transition data to the second transition

At load six and width 16 the 267 incoming states yield 1469 positive
ordinary column entries at step two. Their first-step band sizes are
182, 275, 510, 322, 145 and 35. The widest weight has 383 bits before
combining equal entries. The independent order is the first-step band,
then the state index, then the sum of early and late counts, then the
early count. Use the full raw coefficient at each entry. The largest
separate band fits in 1.10 GB in a scratch check. Check the concatenated
list as one declaration if it also fits.

Suppose batches have the same value for all state prices. A new step
preserves this equivalence. The ordinary term uses the equality on
the predecessor price. The injection has exactly the same value on
both sides since it only uses the configuration. Radix grouping also
preserves the value. The identity applies to all output prices by
ignoring the extra flag in the price function. At step two the residual
list for invalid inputs is empty. Check that separately so the valid
column list together with the new injection suffices.
