# HT3 heap after the first tip insertion

The loaded signer is already at frame 256. The first tip record at
frame 512 occupies one slot. The step at 256 is one and its cursor is
zero. The two doublewords that differ from the frame writer's output
are exactly the start and end pair at frame 512 and the step and
cursor pair at frame 256. In each case only one half changes.

Use the stored snapshot to recover the frame writer's readback.
For every other field the aligned address lies in the installed
interval and differs from both exceptional addresses. Reading the
saved words at offsets 0, 4, 8, 12, 16, 20, 24, 28 and 40 therefore
supplies the complete initial walk layout. The check covers every
frame and every one of these offsets, including the four halfwords
which require the explicit first-return facts.
