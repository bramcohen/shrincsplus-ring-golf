# Carry the phase guard from the lower request to the leaf return

The four ordinary instructions at `treePC l` establish the
existing frame and transfer to the leaf. Run the same verified
symbolic program on the image slice containing those four
words. Its result is the same symbolic state, so it supplies
the same `LowerFrames.Leaf` witness. Transfer that path back
to the installed image using its existing `CodeAt` witness.

Every successful fetch in the slice lies in the sixteen-byte
interval starting at `treePC l`. These intervals are
[0x4d18, 0x4d28), [0x41ec, 0x41fc), and [0x3748, 0x3758)
for HT2, HT1 and HT0. They exclude the common scan PC and each
layer's next handoff PC. Thus `slice_run` yields a guarded
ordinary path with exactly four instructions. Compose this
prefix with the guarded leaf execution from FreshLeafGuard2752.
The fixed charge, memory relations and group witnesses are
preserved by using the same endpoint from that execution.
