# Returning to the next draw

The last empty scan leaves the step increased by one and the cursor
zero. The low half of the new state word is the new step; the high
half is zero even if the previous cursor was nonzero. A bound on the
incoming step excludes wraparound. The endpoint is the next seek.

The offer sweep can therefore hand the caller the entire empty exit
as one stopped prefix. In the owner case a reserve of 18 instructions
covers this exit. The suffix after a credit cut need not run.
The arithmetic check exhausts all step values used by the four rows.
