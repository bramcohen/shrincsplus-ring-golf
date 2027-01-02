# RL-12. Use the snapshot's posterior slot in the measured service

The installed decoder uses a fixed positive number N of slots.
The measured factory can use the uniform draw on Fin N as its
private coin. For a snapshot u, read the reference table by
restricting u.reference to D. Decode the slot from u.raw, this
table, and u.privateCoin. This supplies the seed and salt tables
and the chosen option fiber from a single actual posterior
payload. For any further independent private tape, the same
construction can use the appropriate slot coordinate of a
product draw.

## Compare with the original table

Let b be the common raw table, x the original table and y the
snapshot reference table. For each original slot i, suppose
the kernel weight of its decoded value agrees at x and y.
This is the premise of DecodedKernel.fiberEquiv for that value.
Send i to its image in that fiber equivalence. The new index
decodes at y to precisely the old value at x.

This map is an injection on all Fin N slots. If two images
are equal, decoding that index at y shows that their old
payloads agree. View both inputs in the same old fiber, with
the same weight equality proof by proof irrelevance. The
fiber equivalence is injective, and taking the original
indices gives equality of the slots. An injective self-map
of Fin N is bijective. Consequently transporting the uniform
draw by this slot permutation preserves its weights exactly.

Equal weights do not imply equal decoder values at the same
index. For example, take two equal-weight payloads, put them
in one order at x and the reverse order at y. Both decoders
have the specified counts, and the correct transport swaps
the two indices. This is why the factory needs comparison
after the slot permutation.

## Exact remaining support condition

For the installed kernel, weight equality at a realized
payload follows from its seed's paid decision equality, the
cleaned top carry equality, and equality of message replies,
by InstalledPosterior.kernel_congr. The conditions must
compare the original table with the completed snapshot
reference. Ordinary Factory.replace alone compares an
unshifted mask and does not supply this condition. To claim a
uniform-slot permutation one needs the kernel equality for
every original slot in that fiber of the raw table, including
the inactive ones. A proof on one matched live row suffices
only for transport of that row's slot.

For constructing a later installed row on the snapshot, use
the decoded seed in the PointOwner argument to AllRow.menu.
AllRow.menu already computes the actual paid owner windows,
labels and packet relation from raw and the reference hash.
The computed normalized top pair, decoded salt and that menu
supply ReturnChoice.Source, whose reached catalog and Wins
predicate are the installed constructions. This identifies
where the remaining panel, game, tree, bid and placement data
enter. It does not identify the measured book with the
existing installed grid or turn the snapshot support condition
into an unconditional fact.
