# Narrow menus at load six

In a lane with remaining degree p and extra count s, the left menu
degree is a and the right menu degree is e = p-a+s+r. Here r counts
the overlap. The sparse formula requires r ≤ h ≤ a ≤ p. Consequently
a ≤ p and e ≤ p+s. Whenever p and s are each at most six, neither
degree can exceed twelve, so the two wide regions vanish identically.
This argument is independent of the two tables.

Among the narrow terms, r > p makes the entire inner row vanish.
The same holds at every a > p and at h < r. If the front panel
vanishes through degree M-1, then all a < M also give zero. Thus a
row with p at most the load can use r from 0 to p, a from max(M,r)
to p, and h from r to a, with all original remaining guards.
Extending any of these shorter sums only adds zero terms. This
changes no rounding because the entire reduction precedes the
numerator calculation and the single final ceiling.
