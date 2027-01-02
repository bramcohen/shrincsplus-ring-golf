# Leaving a root bucket with both searches ready

The parameter n at first root supply is retained across the
entire suffix walk. In addition to BucketState retain Ports
on both sides and (field s 24).toNat = n. Drawn c 1 n is a
pure fact. From Active.row at first supply obtain n+1 < 2^21,
which suffices for the final increment. Do not assume this
bound for an arbitrary isolated root scan.

For the inductive step of Reach use cursorStore on the first
cons entry and the left callback's heap preservation. The
write is at 0x10105c, so the low half of the dword remains
the old STEP. Both frame pointers are root by the two scan
callers. Alternatively retain Restart.step directly in
nextWithSource. Resume supplies the four hash port values
and Done.snapshot gives x27 from the saved radix register.
The call wrapper, root scan, pair ordering and reload all
preserve this register. Hence the invariant is available
for the next BucketState, without any new premise on the
initial callback.

At the final empty scan x13 still has field 24. By advanced,
the new field 24 is the zero extension of the low 32 bits
of x13+1, thus reads n+1. Moved.same gives the model result
and Moved gives both zero cursors. The chosen source changes
to the old peer, and the new peer is the old source. The two
count identities in Drawn therefore give Waiting n+1 on
both sides. Fill the omitted entry of Resting.empty.

The last scan and advance preserve x2, x3, x5, x6, x7,
x10 through x12, x26 and x27 by their two scratch lists.
Use Write.frame separately for x4. The caller data, RowData
and Ports yield Active with Moved.inv. Both writes leave
0x100000 alone, giving Control via Paid.rootTree_eq. Moved
gives the two seek PCs. Together with equal x26 this recovers
the root seek on both sides. Spacing and HeadRoom follow on
every transition by the frame updates with increment zero.
