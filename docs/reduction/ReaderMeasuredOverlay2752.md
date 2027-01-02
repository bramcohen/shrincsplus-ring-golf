# Posterior observations under measured placement

Fix a padded fine index (i) of the measured book. Let (x) be its
original ordinary table and (s) its sampled seed. The completed route
is a pairing between its physical free cells and source words, some
of which are spare words. On the ordinary component its forward map
is the partial send map of the placement.

If (d) is in the original posterior footprint at (x,s), then the
record retained (d). The placement therefore has no forward send
from (d). Any completed route write leaves (x(d)) unchanged, by the
unmatched-coordinate equation of the pairing. Apply the fixed-seed
footprint proof to the old ordinary table and the ordinary component
of that write. The proof gives equality of each of the three inputs
required by `InstalledRows.preserved`: shifted paid row decisions at
(s), clean top carry, and observed message replies. It gives that
equality for every choice of physical write table. The projected
ordinary table at a book leaf is a special case, using its free
assignment as the physical write.

Here is the exact source-coordinate overlay realized by these writes.
Define (A_i(d)) by existence of a physical address paired to source
coordinate (d). For an arbitrary ordinary assignment (z), choose
the physical write at (q) to be (z(d)) whenever the inverse pairing
at (q) is the ordinary coordinate (d). At the other addresses use
any fixed write. For (A_i(d)) the paired-coordinate equation gives
(z(d)) at the source coordinate after the write. Outside (A_i)
the unmatched equation gives (x(d)). Thus the source ordinary
component equals `overlay A_i x z`, and the three observations agree
for all such overlays. An installed mask can use this conclusion by
identifying its source-coordinate predicate with (A_i).

The condition is on the ordinary source component of the pairing.
It is not an identification of its physical free set with (A_i).
For example, one free address paired to a spare word and no ordinary
send gives a nonempty physical free set and an empty ordinary mask.
Likewise a send from (d) to (q\ne d) requires the write at (q)
to carry (z(d)). Exact installed row and gate alignment is a separate
condition.
