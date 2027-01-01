# Reloading the saved owner root cursor

On a paid root hit carry a description of the supplying record
independent of scratch registers. At the next seek require x4 = x6
= 0x101040, x7 = 0 and PC = d.seek. Define

    step = word(root,24)
    supplier = word(root,16) + ((step & 1) << 6)
    opposite = word(root,16) + (((step & 1) << 6) xor 64)
    record = first(supplier) + ((step >> 1) << 5).

Assume both child frames have 64-byte spans, record is an Entry,
and CUR = word(root,28) is nonzero with a chain to the terminal.
These are enough for nineteen ordinary instructions up to the next
indexed scan.

The root test at 0 takes one step to 6. The nine words starting at
6 load STEP, side, both frame addresses and CUR. Nonzero CUR takes
the branch to 24. The next nine words reload record into x20 from
the supplier START and STEP. Zero x7 takes the branch to 38, the
actual helper call site. These slices are unchanged in the log
image. None stores. The helper therefore sees the same CUR and
selects it regardless of the head cell. Its label address is valid
by Entry. The cursor address and x4 = x6 come from the root.
The preserved caller controls and the supplied chain give a new
AtScan and chain at selected. In a paired execution this segment
preserves every matched word and charges nineteen to OwnerWalk.

For a nonempty scan the cursor at the offer is p+28, where p is
the consumed record. Its natural address lies in [0x104000,2^32).
The saved 32-bit cursor is therefore nonzero. The store changes
only the upper half of the dword at root+24, preserving STEP.
AtOffer changes no memory. Done.frame preserves every dword at or
above 0x101000. In particular this preserves the full root frame,
both child descriptors, every record and every link. Induct on the
chain from p+28, using the lower bound on each occupied address,
to move the unvisited suffix to the resumed state. Done.snapshot
gives the root and pass registers. Resume.pc with pass zero gives
the next seek and Resume.ctrl restores the control base. Hence
resumption cannot restart a bucket, even if the next link is null.

For an empty scan the caller starts at word 51. Four instructions
increment x13, store its low 32 bits into STEP, clear CUR and jump
back to seek. Only root+24 changes. This path costs four, preserves
the inventory and has zero CUR, so it takes the fresh-child path
on the next seek. Both executions agree on the new STEP if they
agreed on x13. No non-wrap premise is needed to prove this equality.
