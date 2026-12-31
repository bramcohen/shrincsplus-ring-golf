# Owner state at an offer

The owner root lives at 0x101040. The scan writes a single 32-bit
cursor at offset 28, so only the doubleword at 0x101058 can change.
The control link, offer count, refusal count, carry, packed coordinates,
half tables and all owner inputs lie outside that doubleword. Each
orientation of the pair uses two owner entries supplied by the scan
invariant. A zero twin register excludes the veto. These facts give
the callback entry contract and identify the answer at the packed pair.

This argument requires the root address, valid entries, first-pass
state, table and nonzero credit at the call. It does not establish
those properties at earlier seeks. The numerical check enumerates the
decoder table addresses and both orientations.
