# The first parent seek and the frame-five handoff

## Approach

Start at Signer.Entry.treeState of the log submission's initial
sign state. The entry code has already set the stack, tree index
and return link. Retain the endpoint of HT3Builder.signer as the
reference state for the walk. This is the first parent seek after
one tip record has been committed, not the earlier seek reached
immediately after frame installation.

## Estimate

The launch bound is 31,226,465 instructions, 89,047,877 cycles
and 380,724 blocks. Charging all cycles as ordinary is safe since
the residual subtracts the hash charge with natural subtraction.
The 90,000,000 allowance leaves 952,123 cycles. At a total of
609,051 blocks and 4,408,522,852 ordinary cycles, reserving the
rounded launch allowance leaves 228,327 blocks and 4,318,522,852
ordinary cycles for the walk and suffix.

## Proof

The loader supplies the key at byte zero. The tree call leaves
memory unchanged, sets the return link to 0x1010 and the stack to
0x18d0, and clears the tree index. In the launch equation set the
residual fuel to zero. The resulting execution is unfinished at
the very state satisfying HT3.Launch.First. Apply FixedSegment.of_prefix
at the measured fuel. Replace its block count by 380,724 and bound
the residual by the measured cycles. Bind at that exact state.

The layout adapter at First gives Shape for Frames.modulus, the
initial heap and the registers. The current frame is 256, the
only existing record is at 512, and only frame 256 has STEP one.
Loaded.beforeStep compares every 32-bit read in [0x92040, 0x96018)
to the same installed heap. This interval covers Grandchild.extra,
FrameFive.extra and Resume.starts. Loaded.initial supplies the
control registers, saved link and Before.Headers.

To move these facts to a later state use Before.Preserved for
the control and fixed fields. Compose read equality on the three
lists with the comparison above. The first two lists then give
Grandchild.Installed and FrameFive.Header. For frames three and
four use Resume.Lists.ready with the third list. The bounds on
child COMPLETE relative to START and on the live STEP and CUR come
from Resume.Lists at the later state. No equality of these dynamic
fields to their initial values is assumed.

## Lean cost

Use one specialization of the existing interpreter equation and
one application of of_prefix. Keep the instruction list opaque.
Project the shape, heap and registers without enumerating the 823
frames. Prove the three finite address inclusions once, over lists
of length 10, 7 and 4. Use transitivity of read equality for the
transfer. No computation of a trace or hash function is needed.
