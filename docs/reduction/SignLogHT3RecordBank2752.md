# Live HT3 lists across the four remaining frames

## Approach

Keep the full record lists separate from the arrays of survivors.
Track array validity for frames above the current one. A suspended
join needs its saved pointer on the partner list's 32-byte grid.

## Estimate

Use consecutive allocation boundaries 0xc0000, 0x13e438, 0x1bc870,
0x1d6c10, 0x1ef860. For frames 6 and above, only the lower bound
0x1ef860 and the global memory bound are required. The four frames
are processed in descending order.

## Proof

The list of the active frame only grows. A batch changes its END,
COMPLETE, USED, records and output array. Its child indices are
strictly larger. Existing links in other frames survive because
the old record areas are disjoint from this allocation and every
old target remains a member of its list. Previously completed
arrays are all above this allocation. A pending cursor in an earlier
frame refers to a start address, which never changes.
