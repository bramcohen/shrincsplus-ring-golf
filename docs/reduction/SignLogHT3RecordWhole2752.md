# Whole child lists at a pending scan

## Approach

Add an integral record count to completed frames through frame
nine. This ensures that comparing a slot address with COMPLETE
suffices for full membership in the list.

## Estimate

A slot on the grid with start strictly below END has at least
32 bytes remaining. Only frames six through nine require initial
counts at the frame-five boundary.

## Proof

A write to the current frame preserves all later START and END
fields. A completed batch supplies its new count as the sum of
the original count and the number of hash blocks. A read-only
move preserves both endpoints. Finally use the integer count to
turn strict comparison at a grid point into room for one record.
