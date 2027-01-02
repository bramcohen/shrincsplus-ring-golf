# The paid side probe on the capped image

For a tip with Entry at any of the three sites take OwnerTip.prepare.
The exact seven fetches use the first seven words at that tip. Check
the two placements by CodeAt and use ownerCheck with length seven,
ending at JALR. The last jump destination is certified by Calling.
Memory is unchanged and x8, x14 and x13 give exactly the entry's
destination, owner and nonce offset. x26 and x27 are preserved.

Use the same transfer on the 22 Cached.prepare_walk words at 0x6da8,
the 12 Cached.side_walk words at 0x6e00 and the four next_walk words
at 0x6f50. Each has a fixed count and any branch is last. The save
writes only [0x1928,0x1980). Thus both runs retain the common table
and the +56 flags, including those at the half pointers computed from
the current table. The saved registers refer to the actual Calling
endpoint. The side lookup writes exactly one 32-bit link. Its containing
dword is dest+16, in [0x104000,0x800000), strictly above the cache.
The subsequent flag test therefore still tests the pre-probe flag.

At each side pair take a common valid g and i<2. Assume agreement of
the two tested hit predicates and Menu.High, which gives equal half
indices and pointers. Both paths then land at 0x6e30 on a miss and
0x6f50 on a hit. In each lane retain the actual Write, WalkRegs,
Side, x31 and x8, and the original memory off the link. The following
four instructions from 0x6f50 go to the other side or to root setup
according only to i. These paths have empty requests. The first
probe from a tip costs 7+22+12=41 instructions and 44 cycles. Use
the instruction count in Prefix, keeping both counts in Steps.
All endpoints avoid OwnerExit.windows. For OwnerWalk preserve
ownerRegion, position, pad and the offer count. For labels and the
cache use the stronger explicit off-save and off-link frames.

At paired first tips use ColdMenu for agreement of the two flags
(both zero) and Front.commonTable for the two selected indices.
Thus the first cold branch is reached on the paired actual machines
with the same half and side. This prefix does not assert a hash reply
or a cache fill.
