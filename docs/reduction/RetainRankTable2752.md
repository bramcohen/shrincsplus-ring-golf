# Reusing the middle rank entries

At blocks two through six, all three widths have kind four. Thus
each narrow rank entry comes from directMatrix with width 16 and
block 2, independent of the width and block of the caller. At load
six there are 77 possible triples (k,e,l) with k+e+l≤6 and e+l≤5.
The two incoming bits and two output bits give four rows of four
tags at each triple. A single combined check of the first six
triples at degree two exceeded 5500 MiB, so check tag values
separately and pass checked entries to later stages.

Use the same directMatrix for an ordinary transition. On a start
the incoming bit is false. When the output bit is false drop the
two empty-demand tags before widening. This follows by inspecting
the eight flag cases. For a nonempty mask either seen bit passes
the guard. With the empty mask only the two low tags occur and
the outgoing bit determines the guard at a start. Other inputs
use the existing computation. Widen exactly once on each lookup,
retaining all k+e+l+1 digits. A direct check against the 512-bit
code tests the representation as well as the numeric value.
