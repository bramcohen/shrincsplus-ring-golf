# Composing the indexed append and END store

Assume the old paired inventory, both AtAppend states on a child
j of the root, room, equal limits and equal candidate label and
child words at x8. Use the following argument on the accepted edge
of headWrite. Its posted table already includes the new entry but
the frame count is still c(j).

The store address q lies in the heap. Both states store the same
32-bit word at q. Equality of any previously equal dword survives:
off the aligned dword use the store frame, on it use equality of
the old dword and the common argument to replaceWord32. In particular
this works on both label words and the child dword for all old live
records and the pending record. This is a relational fact. To use
the old *values* in either individual path also apply the separation
lemma of SignLogA5OwnerSpacing.

All descriptors are below 0x104000. For a HeapOnly transition make
an Update at frame 1 of increment zero. Thus Inventory.move preserves
all counts. START, END and LIMIT at every valid index are unchanged,
so the old occupied witnesses still index the same slots. Transport
the paired inventory with the equal-dword property. The head tables
of both children are framed as in SignLogA5OwnerSpacing.

The two Outcome.regs preserve x4, x7 and x8 through the helper.
The call itself writes x1 and loaded writes x9, both disjoint.
On the paid path use x7=0. The candidate address still reads the old
END since START is fixed. Transfer room to the second side by equal
END and equal LIMIT. This gives AtSave on both sides. Apply both_saves
to the transferred paired inventory and candidate words. Each side
does three ordinary instructions. The packed write address is the
aligned frame start in [0x101000,0x103000), hence StableWords holds.
Use commit_step and the final PC seek+72 outside the exit windows to
retain the two prefixes and empty model trace. The new counts are
bump c j 1. The append and commit cost at most 2571 per side, of
which 2568 is the helper allowance and the remaining three belong
to the fixed join work. A rejected append skips this step entirely.
