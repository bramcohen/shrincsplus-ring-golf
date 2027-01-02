# Owner counters at the two first seeks

For Front x d w y u s a b retain from the installation the conclusions

    count a = 1150000 ∧ a.getMem 0x18f8 = 0
    count b = 1150000 ∧ b.getMem 0x18f8 = 0
    HasCounts a ∧ HasCounts b.

The first two lines refer to the 32-bit count at 0x100010 and the
full 64-bit refusal word. The existing Ready.frame excludes the control
block, so it cannot alone imply the first equality. For instance, in
the storage frame alone, changing the low word at 0x100010 leaves all
the stated equalities at addresses outside that block intact.

## Installation

The select code clears 0x18f8 and the call leaves memory fixed. The
first six installer instructions set x3 to 0x100000, save the link
and position, then form 0x119000 - 976 = 1150000 in x8 and store
its low 32 bits at x3 + 16. Read that half only. The upper half
depends on old memory. The allocation trace writes frames starting
at 0x101000 and the bucket clear writes only at or above 0x104000.
Both preserve the counter. The refusal pad survives by OutsideTree
and Beyond. Retain these two assertions at the same step endpoint as
dispatch, using the unique endpoint at the fixed number of steps.
Pass them through seekQuiet on both sides with the two initial
prefixes. No statement about an arbitrary Ready witness is needed.

## Count tables

On the physical side use the count frame from the ring to the first
seek. On the isolated side start with Paid.hasCounts. Every CountCell
is in [0x10000,0x40000). All such words survive pay, attached_frame',
install and the first jump. They are in InputStorage at the isolated
ring, so SearchStart.storage keeps them through the second seek.
The first component of allCounts gives the precise OfferZero.Table
used at callbacks. Both pads therefore satisfy the bound 14, both
counters are positive and each credit is 158869778.
