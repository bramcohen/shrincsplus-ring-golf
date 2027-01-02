# Physical block count of a native Owner tip append

Use the exact cache-credit tape through the Owner menu lookup.
A warm half returns from the probe without a HASH. A cold half
uses the nested fill receipt. The ordinary instructions that
test the cache and advance to the next half have empty tapes.
For the two halves, compose the two receipts at the first
advance endpoint. If their cache charges are a and b, then
the charge is a+b and the two cache-credit equations telescope.
The links and record payloads are the existing paired outputs.

The tip root at PC 0x6fbc executes exactly one HASH after its
23-instruction preparation. Its actual input is the existing
one-block root query on the two cached half operands. The next
26 instructions restore registers and the return PC without
a hash. Give the resulting 50-instruction path a one-block
receipt. The earlier call setup and the later scan for a matching
old tip, END update, and resume branch are ordinary.

Thus the physical and model tapes at the same endpoints of
`Append.run` can each be given a charge `cacheBlocks + 1`,
where `cacheBlocks + blockCredit new = blockCredit old`.
The extra one is paid by the next inventory update for the tip,
not by a new cache slot. The trace must be the one accompanying
`Extended`; an unrelated trace with the same cost is insufficient.

This proves a local receipt for a completed tip. The iteration
still needs to retain that receipt with `Book.tipRun` and
combine it with the slot debit at the next boundary.
