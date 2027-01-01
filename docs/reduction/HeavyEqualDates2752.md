# Ordinary collisions at a common request date

Use the generating turn t as anchor for A, D, O and X, including A
even though its role has no donor root. For A and D the date is t.
For O it is t+1. For X it is t+2+i where 0≤i≤7. Each point is placed
at its anchor with that age in the sense of LargeSweepBand.

Suppose two such requests have the same point and date s, with anchors
t<u. Shift the later placement back to t+1 by placed_shift. If s=t+1
the older request is O. Relative to w(t+1)+1024, its coordinate is
either −1 or 2, while the later point has coordinate 0 or 1. Equality
modulo 2049 is impossible.

Otherwise s=t+2+i and the older request is X. Put L=2^i and subtract
4L w(t)+1024. The older coordinate is 3(1-b)L+x for 0≤x≤L, where
b is the target bit at t. The later coordinate is 2bL+y for
0≤y≤2L since the shifted interval starts at 2L w(t+1)+1024. For
b=0 the former is at least 3L and the latter at most 2L. For b=1
the former is at most L and the latter at least 2L. All coordinates
lie in [0,4L] with 4L≤512, so reduction modulo 2049 preserves this
separation. This argument includes age zero without a residue table.

Thus the anchors coincide. Equal dates then give equal roles except
possibly for A versus D, and those two points differ by one. It remains
to use uniqueness of a marker point at fixed role inside the selected
footprint, and distinctness of assigned labels for repeated A slots.
These are properties of the listing, independent of this argument.
The result does not concern first markers or guards.
