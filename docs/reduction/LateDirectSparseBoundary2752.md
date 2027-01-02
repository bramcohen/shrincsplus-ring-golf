# RP-2. Reuse the existing sparse completion

LateDirectSparse already proves the extension
needed by a shaped checker. Use a separate
SparseBound for each original degree and
block. Return some of the common page value
exactly on that degree's covered states.
All other lookups return none, even when
the common union has a value there.

For SparseBound.Valid, consider an arbitrary
continuation page matching the supplied
entries of the next block. The positive-sum
rewrite reads only matched values at every
positive coefficient by shaped closure.
Terms with zero coefficient contribute zero.
Apply the common normalized row comparison
with those exact matched values. This proves
the requested Bounds on the stored cells
and supplies Valid. The existing extension
fills other cells with the true advance of
its completed continuation page. That fill
is a proof witness. The numerical row tests
need not evaluate those other cells.

For an early-only checker, take the existing
shared true pages at blocks 9 through 11.
At block 8 certify Bounds for the frontier
against the existing true page, using the
tail guard or a finite fallback bound.
Set the completed block-eight page to
the frontier filled over that true page.
Bounds.fill_le proves the full inequality
there, and matches_fill supplies precisely
the matched frontier entries. Complete
blocks 7 down to 0 by the same local rule
as SparseBound.extension. At blocks above
eight the shared advance equality is
already exact. These pieces give
SharedUpper for the complete page function.
This variant does not need to prove
SparseBound.Valid for every arbitrary
completion of the original tail.

The installed consumer expects SharedCaps
for the original directPrices.invoices
and Direct.deck. It needs the aggregated
root numerator below the selected bound
for each degree. Keeping the existing
numerator as the last comparison preserves
the exact Six.verified interface. A route
using the normalized root envelope can
first supply a new natural numerator to
direct_high and then compare the resulting
directFee with the existing one. That
second comparison still has to pass.
Preserve the original invoice comparison
and the separate low-degree supplier.

This leaves two concrete proof obligations
for a hybrid pilot. Cover every positive
lookup of the early local rows, and certify
the actual block-eight bounds at the
frontier. Global numeric completion is
unnecessary. The checker remains subject
to its row count, integer widths and the
fixed final allocation.
