# A live suffix at the next seek

A saved cursor names a link word and is nonzero. Thus selecting the
next partner never falls back to the directory head. The reload takes
the current record from the selected child start plus 32 times the
draw index. It reads the side bit from the low bit of the step.
The reload and call only modify registers. Hence the saved cursor,
the current record and all labels in the remaining chain survive.

This reduces the next scan to a memory invariant at the seek, without
requiring the callback to preserve scratch registers x8, x9, x14 or
x20. Nineteen instructions of reload and at most nineteen of scanning
and routing give a bound of 38 before the next callback in this bucket.
The check covers both side bits up to the maximum row width.
