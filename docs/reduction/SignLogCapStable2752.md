# Stability of the current draw

The cursor is the upper half of the step doubleword. A scan writes
only this half. Its lower half, the current step, survives by the
distinct-address law for two aligned 32-bit accesses. The child link
and selected child start are separate from the cursor. Both words
of the current record are separate as well.

The callback preserves these addresses and restores the root, pass
and reference registers. Hence the next seek computes the same draw,
opposite child, side and record address. It needs no equality of the
whole memory. The check tests both root addresses and halfword
preservation at the first and last admissible steps.
