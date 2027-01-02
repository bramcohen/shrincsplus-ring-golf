# Two menu sides and the exact root call

At 0x6e00 take the paired live set, common g and MenuData, both
OfferAt positions, table and digit bounds, both Side registers and
owner o<count. Set k to the common table byte and x to halfSlot o i k.
The address equals each computed pointer. Use the actual Write
from side_walk. The low or high 32-bit store at dest+16 preserves
cache, labels, 4320, digits, high table and saved registers. Hence
the argument registers at a miss are exactly MenuMiss.Input and
x8=w k. If x belongs to L take the 0x6f50 branch. Otherwise take
the cold fill and project Side, WalkRegs, and FrameAt. In both
cases use next_walk to reach the next side or root setup. Each
transition gives a live x in a superset, an actual Write followed
by FrameAt, and a good trace on both lanes with the same number
of instructions. The cost plus new credit is at most 88+old credit
by 12+72+4. For i=1 retain the earlier low link by first_survives.

Starting at OwnerMenu.Entry, the setup costs 29. The two turns
preserve the saved register tuple from the seven-word call. Their
link words decode to the two certified live half addresses. The first
remains live through the second by inclusion. Combined charge to
0x6f60 is at most 205 plus the net decrease in cache credit.

At root setup both packets agree pointwise. The two root triples
are equal by Paired.live, including the high limbs used for the
tag. Position and g.owner agree. For permission take the low 12
bits of word zero. The two shifts by 40 and 41 vanish and leave
1280, so the low byte is 0 and the next four bits give 5. The low
48 bits of word one are pos, since the owner is shifted by 48 and
pos<2^48. Apply root_permitted. Transfer root_packet_walk's 23 steps,
execute the ECALL at 0x6fbc, and transfer the 26 reply steps ending
in JALR. The saved x1 is the even tip+28, outside the exit windows.
The reply preserves all cache cells, the saved tuple and the two
links. Its only writes outside the packet are the two words at the
destination. It restores the original x26 and x27, sets x15 and x16
to the common answer limbs and restores packet position. Thus the
entire menu through return costs at most 255 instructions plus the
decrease in credit, with both half witnesses at return. Keep the
actual reply and address evidence for the twin loop.
