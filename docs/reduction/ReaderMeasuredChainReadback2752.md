# Chain readback before the measured copy exchange

Fix a measured leaf's fine index, its frozen snapshot (u), and a
source chain coordinate (d) of class (k) below the actual schedule
bound. The chain-domain theorem at (u) says that the moved address
of (d) is physically free exactly when (d) is not the distinguished
coordinate of class (k). This theorem uses the frozen snapshot, so
it applies to the seed-indexed factory as well as the original
ordinary-policy factory.

Suppose the target permutation agrees with the snapshot's move at
(d), and the source coordinate is not retained. The guard retains
every distinguished coordinate. Consequently (d) is not
distinguished, the target address is free, and the placement sends
(d) there. The completed inverse pairing at that address is the
ordinary coordinate (d). Its old physical read therefore equals
the original ordinary value at (d). This is the direction needed
for the free equation of `exchanged_table_iff`: the exchanged
leaf at that physical address receives the old value. Readback
from the new root table to the pre-exchange assignment is the
other direction of the pairing and does not substitute for it.

If (d) is retained, its ordinary send is absent. If its image
under the target permutation is free, no other ordinary coordinate
can send to that address, by injectivity of the target. The
completed inverse there is its address-indexed spare. The original
ordinary value and the spare value can differ. To identify every
live chain read with an independent source installation, a caller
therefore needs a separate readback argument for this spare case,
in addition to the outside equation for non-free coordinates.
