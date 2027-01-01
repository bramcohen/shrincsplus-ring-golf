# Matching the physical lower schedules to all wire slots

For group g of layer l and slot j = start k g + m in that group,

    LogHeap.modulus l (walk l (row p l) (m+2)) = Wire.pathMod k j

where k = profile p. This is the schedule of the parent of the
compared children at level m+1. For HT0 and HT2 the numerator defining
walk ranges inclusively from 512 to 1023. HT1 has two disjoint cases.
For even k the numerator is 1024 plus the row, between 1024 and 1983.
For odd k it is 512 plus row minus 480, between 992 and 1023.

Divide both endpoints by 2^(m+2). For each of four profiles and at
most nine positions, check the two endpoints lie on the same side
of every comparison used in the layer schedule, and that the modulus
at the lower endpoint equals pathMod. These finite checks include
the split at 248. The HT1 ranges at m = 0 are 256 through 495 and
248 through 255, both giving modulus one. At m = 1 the corresponding
ranges are 128 through 247 and 124 through 127, giving 16 and 17.
Monotonicity of division and of each threshold comparison gives the
same modulus at the actual frame.

Now apply Archive.selectedTags at m+1. Reading a sibling as a natural
and then casting to 128 bits gives the packed cell. The direction
test only permutes the two projections, so both the chosen and the
opposite record have the same stored tag. This proves Compared and
thus MatchedAt on all three lower groups from KeptHead alone.
