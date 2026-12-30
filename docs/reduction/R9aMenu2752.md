# A common owner menu when the captured degrees differ

Continue R9aSeeks2752. Work in SignerLog.Scan.TargetStages.Retry.A5.
The input to the physical tip comparison is the paired book, common
position and tip parameters, and MenuData. Generalize the latter to

    SameLabels d.value.toNat s t
    Stores.Menu.High s t
    Stores.Menu.Degrees t

The left degree bounds are already supplied by the left Menu.Bounds.
Degrees on the right means each of the two selected digits is ≤ 7.
It is supplied by the second seek's parameters, and transfers by the
word at 5120. The right ROM agrees since both owner starts retain it
from launch and both seeks retain the high range. SameLabels is the
conclusion of the deep comparison. The common initial inventory and
cleared cache give a Live.Book with empty rows.

## The two outputs of a chain

For any starting triple x and arbitrary two capture digits d,e,

    (walk q hdr base d n x).1 = (walk q hdr base e n x).1.

Induct on n, generalizing x. Zero returns x. At the successor the
first projection is the preceding walk applied at the same unary
absorb. Only the second projection chooses whether to save x.
Hence equal loads in a pair call give equal first projections of spec
even at different capture degrees. The second projections are each
Small by smallSpec. This is sufficient for opening each individual
signature. Equality of the saved marks would be too strong. For
example at n = 1, x nonzero and constant zero replies, degree 1 saves
x while degree 0 saves the zero result.

## Cache invariant and reuse of the physical traversal

In Cache.Payload use equal roots, Small for each saved mark, and the
existing Meta for the two link words. Keep Hot on exactly L on both
sides. Unchanged moves roots and each individual mark. Generalize
Paired.fill to separate Done results with equal first projections
and both marks Small. The new slot follows from Done.root, Done.mark
and Done.links. All old slots are outside the write and their metadata
is monotone. The credit equation is unchanged. Payload.marks now
gives two mark bounds. Book.lanes uses exactly these two projections.

On the quarter fill the load equalities are MenuData.loads. On the
half fill use the two equal roots from the live quarter entries. Apply
the first-projection identity and the two bounds in each case. The
right calls use their own degree bounds. The execution length formula
243 is uniform for degrees ≤ 7. Cache hits use the common roots and
links. Consequently the existing paired side, tip and live append
proofs apply, with the same counts, addresses, linked nonce indices,
typed lane bounds and credit decrease. The same-ticket application
continues to use Front.menuData with the right side's bounds.

This comparison ends at tip append. To compare a complete search one
must also connect the traversal induction to the two new starts and
supply separate typed openings at a selected callback.

The implementation retains Paired.fill for identical result pairs
and adds Paired.fillAcross for distinct result pairs with equal roots.
The two bounds are Payload.small and Payload.otherSmall. The mark
bounds are the two conjuncts of Payload.marks. The right degree bound
is stored directly as MenuData.degrees.
