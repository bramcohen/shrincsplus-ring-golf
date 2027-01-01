# A stopped read of the next labelled partner

Isolate the 15 words beginning at 0x3c18. Neither owner stop lies in that
interval. Both possible search boundaries of each lower tree lie above it.
The same scan therefore gives a stopped prefix for either application.

On a nonempty chain return the first labelled record and the selected
successor chain in the updated memory. The saved cursor must lie below
the records, and the end of every 32-byte record must fit within 2^32.
These two inequalities imply separate word writes, a nonzero next link,
and exact recovery after truncation. For an empty chain the PC advances
without a write. In both cases the machine uses at most 13 steps.
