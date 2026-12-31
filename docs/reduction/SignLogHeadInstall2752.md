# Installing the lower frames with the indexed cap

`LogHeap.installed` places each entire installer through the word before
the first seek. `SignLogSlice2752` transports runs from isolated code
slices, recording that every fetched instruction avoids the supplied
stop predicate. The clear routine uses its own slice.

The initial seven instructions and the frame loop are unchanged. For
each row the depth update, schedule selection, list allocation, child
or leaf fields and closing stores use at most 74 cycles. List space
advances by 72 bytes per unit of capacity. The root allocates nothing.
For capacity C at rows 2 and 3, their LIMIT fields are 0xc0000 + 32 C
and 0xc0000 + 104 C. Each points to 512 bytes of head storage above
the frame interval. `LogHeap.layout` derives both loads and the access
bounds from frame readback.

The last six installer instructions split into two groups of three.
The first resets the frame pointer and batch flag, then calls
[clear](SignLogHeadClear2752.md) with x1 as link. The second sets
the radix and last frame. `LogHeap.install` bounds the whole run
by 403 + 74 times the number of frames. It records the two changed
arrays explicitly in `Indexed`. The theorem `Indexed.heap` also
permits the frame calculation to be read as if clearing happened
before installation, since no frame address lies in either array.

Run `scripts/SignLogHeadInstall2752.py` to check each instruction
window, jump, frame bound and pair of head addresses.
