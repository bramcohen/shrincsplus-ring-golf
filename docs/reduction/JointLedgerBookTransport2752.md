# Book transport for the canonical joint ledger

The canonical ledger takes its local rank tables from the representative
block. The physical source uses the actual block. For the first and second
blocks the indices coincide. For blocks 2 through 7 use representative 2,
and from block 8 onward use representative 8. These are exact cases from
`bookOf`. Block 8 has radix 2025, while the old representative 3 has
radix 1445. These values follow by unfolding `Paths.radix`.

The two equalities in `Uniform2752InteriorJointLedgerBuild` identify the
radix and lookup at the two indices. Cast each rank through the radix
equality. The cast preserves its value. In `digitAt`, the ranks then
address the same lookup word. The digit offset agrees because
`(4 * b + j) % 4 = j % 4` for every block `b` and local offset `j`.
This gives termwise equality of the unresolved masks at every offset.
The rank atom then has the same four mask bits, live indicator and unit
weight. The cast sends the ascending finite rank list to the ascending
finite rank list, so mapping the atom equality gives the same rank-token
list with its ordering and multiplicity intact.

This identity supplies the representative-to-physical substitution
in the rank table and exact tail count. The coverage of concrete
ledger fees by these rank terms still requires the canonical
`RawPaid` proof.
