# A spare record interval after every owner frame

Write B(j) and L(j) for the natural values of START and LIMIT.
For all live frame indices 1 ≤ j < k < 2·count carry

    2·L(j) ≤ B(j) + B(k).

For j = 2 or 3 also carry B(j)+512 ≤ L(j). Thus the half-open
interval [B(j),L(j)) and, on either indexed child, its extra
512 bytes at L(j), both finish by B(k). The empty root causes
no problem since its START and LIMIT coincide. This predicate
uses neither END nor the cursor and survives arbitrary changes
preserving all START and LIMIT values. Individual Bounds cannot
give this implication since two independent intervals can coincide.

Prove the first inequality by induction on Nodes with FitsRows,
strengthening it at a suffix starting with index i and base a to
include a ≤ B(j) for every i ≤ j < 2·count. The empty suffix has
no such j. For the first row of capacity c, offset r < i gives

    B(i+r) = a + r·(72c),  L(i+r) = B(i+r) + 32c.

The row bound a+i·(72c) ≤ 0x800000 removes both additions' 64-bit
wrap and the descriptor fields' 32-bit truncation. The next row
starts exactly there. For another offset r' > r in this row use
(r+1)·(72c) ≤ r'·(72c). For a later row use the same comparison
with i on the right and the strengthened suffix bound. Each gives
B(i+r)+72c ≤ B(k), so the required 64c fits. If both frames are
in the suffix apply induction directly.

At installation use Ready.allocated. The first capacity is zero.
The next row starts at 0x104000 with capacity 12250 and width two,
giving the second inequality by the same row formula. Prior 128
preserves START and LIMIT because the frame dwords at offsets 0
and 8 are below 0x103000. Thereafter transfer by descriptor equality.

In particular an occupied record or a pending record with room has
its full 32 bytes in the interval of its frame. A bucket terminal
is a 4-byte head cell or the final 4 bytes of a record in that
same child. Opposite children therefore have unequal terminals.
Within a single frame, records at distinct indices are separated
by at least 32 bytes. The aligned dword touched by a terminal link
in a record is at offset 24 and cannot touch the two label words or
the child word. These facts distinguish cursor and link updates
from an overwrite of the selected path.
