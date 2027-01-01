# Second source audit of the deep pair edge

RA-21, CERT.8.2.4.3. **SOUND as stated** at `810c4da2c8).
The exact declaration is
`Alias29.U2752.LogCap.OwnerWalk.edge_pair_deep` in
`SignLogCapWalkEdgePair2752`. It takes `phys`, `ret`, `regs`,
the `.pair r depth step off` cut, the old budget certificate
`ok`, and `deep : 4 ≤ r`. It produces
`Edge q (Returned …) (LiveAt …) b u` for the same entry state,
with a live successor at `.back pr depth pstep`.

## Machine window and successor

The pair cut supplies `r < h.count`, the two child records at the
required depth, and room for one more row record. The stack pops a
waiting parent with `r = supplier pr pstep`. In the deep case the
parent is at least 2, so the successor's back phase is the nonroot
one. `phys.store.pair` and the installed-node projections give
the rows and table required by `phys.store.slots.deep`. That
window supplies a `Leg` charging one compression and
`7 * a.c r + 72` ordinary cycles.

The write scope includes the destination slot and may include a
twin update within the same row. The proof establishes that any
twin's earlier slot offset lies within the pre-existing row. The
frame update and row slot write consequently preserve memory
strictly below the affected row and the retained low, control and
high regions. This preserves both low-row head lists when
`4 ≤ r`. `Store.save` and `Account.valid_bump` give the
successor store at `a.bump r`. The pointer to the child frame,
the parent control word, the bumped parent lengths, and the
popped stack provide the back cut. Counts and padding are retained.

## Budget

`usage_bump_internal` increases the internal count by one and
the twin count by `a.c r`, with no indexed production charge in
this branch. Tip count and test count agree. The new validity
bounds make the decrements in the capacity terms legitimate.
Under the depth bound from the stack, the change in reserve
from `(depth + 1, .pair)` to `(depth, .back)` is
`64 + 42 - 18 = 88`. The decrease of 700 in the production
allowance covers that increase and the fixed 72-cycle price.
The twin decrease pays the `7 * a.c r` term. `spend_pair`
uses one pair ticket and the new least budget.
`edge_of_leg` uses the positive fuel and the one-block ticket
to turn the proved machine window into the desired edge.

This audit covers the pinned `LiveAt` contract. The indexed
pair rule is a different declaration. The later `LivePlus`
composition has its own witness obligations. The pinned theorem
has an axiom print. I did not run kernel or VM verification here.
