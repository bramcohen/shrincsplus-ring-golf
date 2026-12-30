# Closing the first owner tip transition

Let h be the height chosen by Front. At the two FirstTip states
the frame f is baseAt h.count. The starts at this index agree by
PairedInventory.starts and the unchanged memories on the descent.
Call their common value a. The descriptor number is zero. Both
entries are at h.tip with n=0. The x7 and x26 registers are still
zero by Seeking and Kept.regs. Use coldPair and menuData for the
inputs. Pull the two OfferAt statements forward by Held. Clear
establishes Paired with the empty set, and Rows at n=0 is empty.
Apply the tip append theorem for owner zero, which exists since
h.count is at least 16. Retain Extended, the actual two tips and
their Held witness for the continuation.

For any Result at a legal entry the four StableWords obligations
follow from its frame. The owner region lies either below 0x1928,
in [0x10000,0x80000), or at or above 0x800000. The extra words
0x18f8, 0x100008 and 0x100010 also miss all writes. The upper
end of the menu is at most 0x80000+8192*63+4480 < 0x100000.
The frame starts at or above 0x101000 and precedes the record list.
Even the last record ends at or below 0x800000. The earlier marked
word is within that same list by search_found. The same reasoning
preserves the labels at [0x44000,0x48000). Take the physical prefix
of the first good trace and the entire second good trace.

For the remaining induction use the exact rank

    ownerAllowance - h.descent - 264 - 267*4480 + credit M

at the first resume, with M the returned live slots. Since credit M
is at most 267*4480, this drops by at least 264. The decrease covers
the walk by the append price at n=0. In particular the first tip
case of Front.fromRoot can always move to this state. No assumption
about progress at a cold menu remains. Later transitions from resume
still need the waiting-parent argument.
