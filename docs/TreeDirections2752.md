# Initializing the four hypertree paths

[TreeDirectionsSteps.lean](../src/TreeDirectionsSteps.lean) proves a
14-instruction RV64 setup fragment. It starts at any PC satisfying
`CodeAt` and finishes 56 bytes later in 14 ordinary cycles. It reads
the layer from x8 and the valid leaf position from x9. It leaves the
compact position in x19 and the number of sibling merges in x20.

Only x5, x6, x19 and x20 may change. The current node in x10–x12, the
packet pointer in x18, the input registers and all memory are preserved.
The fragment does not load a sibling or perform a merge.

## Where each path stops

[TreeDirections.lean](../src/TreeDirections.lean) relates
[leaf counts](../src/Alt131.lean), [deep pairs](../src/Alias29Cycles.lean)
and [serialized slots](../src/VerificationPathSlots.lean). Positions are
zero-based.

| Layer | Leaves | Deep pairs | First shallow leaf | Deep merges | Shallow merges | Top bits left |
|---|---|---|---|---|---|---|
| HT0 | 512 | 256 | — | 8 | — | 1 |
| HT1 | 992 | 480 | 960 | 9 | 8 | 1 |
| HT2 | 512 | 256 | — | 8 | — | 1 |
| HT3 | 412 | 156 | 312 | 7 | 6 | 2 |

Let d be the number of deep pairs and h the height of the complete row.
The tree has d + 2^h leaves. For p < 2d, the initial position is p
and the first merge reaches position ⌊p/2⌋ in the complete row.
For p ≥ 2d, the leaf already sits in that row at d + (p − 2d) = p − d.
In both cases, parity of the initial position agrees with parity of p.

Each merge consumes the low bit of the position and shifts right once.
`after_first` identifies every subsequent position with a quotient of
the complete-row index. `slots` proves that the number of merges agrees
with the slot count when the HT1 column and HT3 row flags come from the
corresponding leaf positions. `Output.bit` and `Output.remaining` connect
these facts to the resulting register values. The top index occupies
the [remaining edges](../src/VerificationPathStages.lean).

For example, HT3 leaf 311 has initial position 311 and takes seven
merges, leaving 2. Leaf 312 starts at 156 and takes six merges, also
leaving 2. Leaf 411 starts at 255 and leaves 3. Keeping two bits at
this layer is necessary.

## Instruction constants and checks

The low-to-high bytes of 0x27407840 are 64, 120, 64 and 39. The code
selects the layer's byte q and recovers d = 4q. The quotient
⌊(q + 464)/64⌋ gives the deep merge count. `parameters` checks both
quantities for all four layers. An unsigned comparison with 2d and
an addition of −1 produce a mask that is all ones for shallow leaves
and zero for deep leaves. This subtracts d from the shallow position
and one from its merge count.

Run `lake build +TreeDirectionsSteps` to check the relocatable execution
and the example at 0x1000. `Example.boundaries` checks the last leaf of
each layer and both sides of each deep-to-shallow transition. A caller
still needs to establish the valid layer and position, the packet and
node inputs, the merge loop, and the final top work on its image.
