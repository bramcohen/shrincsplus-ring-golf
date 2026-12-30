# Keeping both head arrays throughout a bucket

All heads and list slots lie above the control frames. Use a cutoff
eight bytes below the lowest allowed slot for each family of trees.
The extra eight bytes permit aligned doubleword reads at every link.
The callback and the empty exit preserve all memory from that cutoff
upwards, so both labelled directories transfer unchanged.

At a fresh draw the new record stores its seven-bit label at offset
24. A read of the opposite frame at offset eight supplies the head
array base. The two reads select exactly the directory entry indexed
by the label. This supplies the first chain and the bounds on all its
records, including when the entry is empty.
