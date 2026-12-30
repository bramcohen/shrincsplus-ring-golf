# Capped discovery order across buckets

Each half-step appends the matches of one new record against the
already inserted opposite side. The even half-step reads a left record.
The following right half-step already sees that left record. The resulting
list is the discovery list, including the final diagonal exactly once.

Run stops requesting partners when its remaining credit reaches zero.
A callback has to continue the proof only on actual resumption. Joining
runs subtracts the full earlier block length with truncated subtraction.
Consequently an empty block can leave its pending traversal at the same
state and charge it on the next emission. The final continuation is
unconstrained once all labels have been processed.

The check enumerates small shapes and asymmetric match masks and compares
against sorting by later insertion, then earlier insertion. The Lean proof
takes a per-half-step transition invariant as its input.
