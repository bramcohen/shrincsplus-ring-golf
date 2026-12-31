# Routing a selected partner to a root offer

For each of the three lower heights and three owner heights, start 24
bytes after the scan call. The first branch is BNE. Zero in x14 puts
the current record on the left, while nonzero puts it on the right.
Subtracting 32 from x16 recovers the partner address. Each arm takes four
instructions including the initial branch and a jump to the root test.

At the root the compared registers x4 and x6 agree, so the fifth
instruction lands at the offer entry. No intermediate PC is a stop.
Thus the expected path length is exactly five on both arms, with no
change to memory. The check decodes both jumps and the two branches
against the packed image and verifies all twelve paths.
