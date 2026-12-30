# Indexed acceptance preserves the live heap

At the pending cut take Staged, spacing in the left lane, room,
and the selected chain with every member at a live index of the
active root child j. If the helper accepts, both runs perform
the same setWord32 at its terminal q with the same value. By
chain_end either q is a head at LIMIT+4*k or it is an earlier
record address plus 28. In both cases q is 4-aligned.

Use the left layout after increment, justified by committed_update
and the helper's heap-only memory effect. For each slot of the
new prefix write b = A k + 32*i. Then

    q.toNat < b or b+28 ≤ q.toNat.

For k=j the head case follows since b+32 ≤ LIMIT. In the other
case compare the two slot indices, using stride 32. For k<j use
the upper bound LIMIT k ≤ A j. For k>j use q+4 ≤ LIMIT j + 512
in natural addresses and the stronger spacing bound
2*LIMIT j ≤ A j + A k. The indexed capacity 12250 gives
LIMIT j + 512 ≤ A k. This also handles the new slot. Neither
disjointness of the two lists alone nor a statement restricted
to the old occupancy would suffice.

For a common store at q the first two dwords at b and b+8
cannot be its aligned address. The three 32-bit reads at
b+16, b+20 and b+24 are all distinct from q and survive by
getWord32_setWord32_ne. At b+28 split on equality with q.
In the equal case both flags become the common value. In the
unequal case both flags survive. Thus each Cell and Fit holds
in the new states, with the same label and child links.
The three-instruction commit writes only the frame base and
leaves these reads unchanged.

Before applying this argument take old Cells with targets
weakened to the incremented counts. Supply the new Cell and Fit
from Staged and Pending.tagged at equality of the index. Transfer
the cache by agreement below the frame area and install the new
layouts by composing the unchanged helper frame with the commit
update. This proves Sound at the actual resume PCs. The proof
also retains each record's low limb and label, hence Tagged for
every previously tagged root child. The link store changes no
descriptor, position or copied menu input.
