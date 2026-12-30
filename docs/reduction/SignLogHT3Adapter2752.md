# First seek as a walk reference

Use the state returned to frame 256 as both the reference and the
current state. Frame 512 has one entry and join 256 has taken one step.
All other counts, steps and cursors are zero. The companion check packs
and reads back the relevant fields for every frame.

The walk measures occupied intervals using 32 bytes per entry. The
installer advances by 72 bytes per capacity unit. The installed offsets
therefore separate the intervals and guarantee eight-byte alignment.
The root has no list, so capacity agreement is used only from frame 2.
The shape modulus is the installed frame modulus at each join. The
heap comparison outside the write set holds by reflexivity.

Use the persistent registers of the first return to carry the root and
hash ports forward from the stored snapshot. The parent supplies the
current frame, mode and clear twin flag. The stack pointer is the one
specified by the loaded-state witness.
