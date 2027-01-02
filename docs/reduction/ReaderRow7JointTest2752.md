# Row-7 counts and targets give the joint Reader test

This connects the matched installed fee replay to the rowTest
used by Reprice.Test (PR #690). It leaves the action family and
the exact required mark witnesses as inputs.

## Bound the actual installed fee

Use the exact parameters of installed_grid_fee_count. Given
the same tree and Matches premises, let J be r6ActiveSet on
the usable paid carrier and I the row7FeeSet of its selected
leaf on the full grid observation. The count theorem gives
|J| ≤ |I|. The usable branch of LiveFees.installedFee is rowFee
of this installed r6Row, so rowFee_r6Row_le_card_floorQ gives

    LiveFees.installedFee ≤ |J| floorQ ≤ |I| floorQ.

The last comparison uses floorQ = 1/2^128 ≥ 0. Both halves
are those of the matched grid copy.

## Put one row and one target on each visible key

Use row 7 constantly and fix a finite set L(b,es,q) at each
visible key. Assume the capacity bound for row 7 at every key.
At each observation assume the cost is at most its row7FeeSet
count times floorQ. At each required observation assume either
the terminal signal or an actual row7FreeSet occurrence whose
observed answer belongs to L at that occurrence's visible key.

Use SignedRow.projected with the bid assigning row 7, enabled,
and membership in L. Its leaf is ReaderLeaf.assigned for the
constant row and those targets. Its service, suffix walk views,
terminal core and fee set use the same panel answers as the
base projection, since only desk.bid was replaced. Apply
row7_covers on the repriced projection. Its fee projection and
the count bound give pays for the assigned targets. Use pays_iff
to transfer the fees to the empty target, which is the fee member
of rowTest. Its mark projection gives the mark implication for
L. Filtering univ by membership in L returns L, so the assumed
capacity supplies Admissible. Apply mark_feasible_iff to obtain
Allocation. The constant 7 belongs to smallRows.

The result gives the exact rowTest on any supplied family,
including the tagged full grid of Reprice.Test. It does not
construct the finite targets or prove which physical events are
required. Those are the remaining parts of R.12.4 and R.12.5.
