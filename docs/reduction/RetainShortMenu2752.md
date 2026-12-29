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

## Table lookup test

An index function can suggest an offset into a list of previously
verified key-value pairs. Read the value only if the key agrees in
full. On any miss, use the original function. List membership and the
validation equation show that a hit agrees with that same function.
The proof needs no ordering or uniqueness hypothesis.

For the three positive requests of the first profile, holding the
input rows and short formula fixed, the sequential lookup used
23.84 seconds of user CPU and 4.48 GiB peak resident memory in the
local arithmetic check. Offsets into triangular blocks of the same
lists used 1.94 seconds and 1.07 GiB. Both tests used precomputed
literal inputs, excluding construction and verification of those
inputs from the measurements.
