# Cost plan for the indexed traversal at 2,752

## Approach

Keep the instruction and memory arguments in
[the installer](SignLogHeadInstall2752.md) and
[the first seek](SignLogHeadSeek2752.md) separate. Derive the first
leaf index by substitution into the general lower tip formula. No
evaluation of the frame-origin recursion is needed in the capped proof.

## Estimate

The root descent takes 13 instructions. An interior frame adds 18,
and the tip takes 6. There are eight or nine interior frames, hence
163 or 181 instructions. Seven initial instructions, at most 74 per
installed frame, the 390-instruction clear and six final instructions
give 403 + 74 times the frame count. With at most 1983 frames this
is at most 147145. Neither calculation enumerates the installed heap.

## Proof

The origin-free leaf index is j minus cut when j is at least cut.
At j equal to cut the hypotheses count/2 ≤ j < count are immediate
from (count, cut) equal to (1024, 512) or (1984, 1024). The subtraction
is zero, so the leaf pointer uses the initial triple. Reuse
LowerFrames.leaf_index, which already proves agreement with the
packed position. In particular, an additional normalization of
position through 1024 frames would repeat work.

For the first-run buffer, use a cumulative piecewise-linear upper
bound starting at zero. Its slopes on intervals starting at
0, 4, 8, 32, 128, 512 are 11800, 2540, 1250, 350, 105, 9.
The offsets at the breakpoints are 0, 47200, 57360, 87360, 120960
and 161280. Each slope dominates the physical capacity on its
interval in each of the three layers. Induction gives the pointer
bound 0xc0000 plus 72 times this envelope. At 1984 the bound is
at most 0xfcf000, so neither addition nor the 32-bit store wraps.
Positivity for nonroot frames makes the LIMIT test strict.

## Lean cost

Use the imported leaf-index theorem at one argument. The three
concrete (count, cut) comparisons reduce to small naturals.
Keep the spine check to the ten depth values and the address
checks to the two head positions per layer. Use symbolic execution
only on the fixed local blocks. Prove variable-length loops by
induction. In particular neither the 256-node linked chain nor
the 64 clearing turns should appear as unrolled executions.
The accompanying script checks the envelope and counts without
requiring the Lean kernel to evaluate a frame list.
