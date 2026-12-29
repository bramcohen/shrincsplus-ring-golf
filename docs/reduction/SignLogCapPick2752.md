# Current and opposite child pointers

The two child frames lie 64 and 128 bytes past the root. The low step
bit selects one child and toggling bit six chooses its sibling. The
remaining step bits give the current record number. At either step of
round j, the selected record starts at byte offset 32j from that child's
list start. The small bound on j excludes a shift overflow.

The check enumerates all scheduled draws at both root addresses.
It verifies both sides, displacement and the cursor's separation
from either child frame.
