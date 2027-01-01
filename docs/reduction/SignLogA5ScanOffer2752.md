# From an indexed partner to the owner callback

Use a nonempty RootScan at height d with list p::ps. At the original
two calls require AtScan, x6 = 0x101040, x3 = 0x100000, x2 = 0x18d0
and the saved link of the owner tree. Require equality across runs
of x7, x14, x20, x26, and physical occupancy of x20. For a first
scan these addresses arise from Supply and the live opposite table
via common_tag and scan_at. A resumed chain need only supply the
actual live suffix.

The scan returns at seek+176 with x16 = p+32. The call writes x1
and the helper's register set is x16, x21, x23. Thus all required
registers survive. The saved link is outside the cursor dword.
OffCursor.start keeps x20 occupied and RootScan.live gives the same
for p. Follow exactly five ordinary words of the log image.

* At word 44 branch on x14. For zero, words 45 and 46 put x20
  and x16−32 in x17 and x18. Otherwise words 48 and 49 reverse
  these two operands.
* Jump at 47 by 172 or at 50 by 160 to word 90.
* At 90 take the branch x4=x6 by 576 bytes. Its destination is
  seek+936, the matching Tree.base at all three heights.

Memory is unchanged. The original paired inventory at the return
thus transfers to the callback, and both roots are occupied in the
order given by the common x14. The pass and twin registers agree
and the stations have their actual PC, link, control and stack.
Each final PC lies outside the owner stop windows. Keep the five
steps as an OwnerWalk, so together with the scan there are at most
19 steps and no queries. The first callback ECALL remains part of
the separate offer charge. At height (height x.p) the tree equals
x.caller by splitting the two tests of profileNumber.
