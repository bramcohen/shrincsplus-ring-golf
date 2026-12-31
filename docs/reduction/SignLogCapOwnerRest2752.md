# Retaining the partner list after an owner callback

A successful scan moves the cursor to the link word of the selected
record. That word fits in 32 bits and is nonzero since owner entries
are in [0x104000, 0x800000). The callback preserves the owner root
register and memory at and above 0x100070. This includes the cursor
and every remaining label and link. Induction on a chain therefore
transfers its exact linked order across a completed callback, even
when the first unconsumed pointer is null.

This step uses only the completed callback. Re-entering the scan
after a resume additionally requires the seek walk to reload the
current record. The check verifies the alignment arithmetic for every
possible owner entry address.
