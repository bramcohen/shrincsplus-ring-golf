# Three inputs to the tariff at 2,752

The group calculation takes a first ticket, a last ticket and a rank
function. The first ticket depends on the position, mask, due count,
remaining count and region size flag. The last ticket depends on the
output mask and its late class, the region size flag, whether the
due count is zero and the extra index. The rank depends on the start
count, two age counts, active count and output mask.

For each fixed rear size and index there are only sixteen output masks.
Replace the finite-set sum by the integer enumeration. Of these masks
only 4 and 8 are isolated above position one, so only those two need
a positive late class. Compute the limit from on=q-(q-s-p). When on
is at most five the limit is on. Otherwise it is min(q,10) through
ten and min(q,on) thereafter. Cap the late class at eleven.

Keep the weighted sum over masks inside the rear function. The
sparse menu equality gives the joined group for every set of its
arguments. The resulting evaluation uses just these three ticket
functions and the first six ledger rows. All three are read from
the original exact costs. No additional upward rounding is used.
