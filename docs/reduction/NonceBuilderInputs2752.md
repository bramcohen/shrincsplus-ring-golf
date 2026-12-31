# Inputs of the reached lower builders

This discharges the two seed equations, tree equality and range in
[NonceBuilder2752](NonceBuilder2752.md) for StageReturn on each side.
All references are at 16bdc0301. Use the A5 namespace of
[StageReturn](../../src/SignLogA5History2752.lean), with the opens of
[Entry.physicalTree](../../src/SignLogLowerReturnBuild2752.lean), plus
Alias29.Images.Tree.seed128 and Uniform2752.Reader.PlaceLayers.treesL.

~~~lean
theorem StageReturn.builderInputs {x : Paid} {d s t : MachineState}
    {l : Layer} (a : StageReturn x d l s t) :
    seedWords s = seed128 x.sk ∧
    (s.getReg .x11).toNat = treeNumber x.p l ∧
    treeNumber x.p l < treesL (LowerLeaf.layer l)
~~~

## Seed

For q = 16 or 24, with hq the disjunction in that order, compose

    a.req.extra q (.inl (.inr (.inl hq)))
    x.scan.carry.seed q hq

as in [Entry.seed](../../src/SignLogA5TreeEntry2752.lean). The
result is s.getMem q = x.entry.getMem q. Stop there. This is the
initialState of the signing image at (x.sk,x.m). Apply

    (Alias29.Images.StartupGuard.initial_inputs sub x.sk x.m rfl rfl
      layout_ok size_lt_limit).key

using the layout and size witnesses of
[CapIssue.signing](../../src/SignLogCapIssueLoop2752.lean).
Specialize at 3 and 2. The concatenation in seedWords becomes
the 64-bit extracts at 192 and 128, in that order. Apply
BitVec.eq_of_getLsbD_eq at i < 128. For i < 64 the bit is
x.sk[128+i]. Otherwise it is x.sk[192+(i−64)], also x.sk[128+i].
This is seed128 by [its definition](../../src/Alias29TreeField.lean).
In particular this proof never equates key words across runs.

## Tree

The proof of Entry.physicalTree uses only entry.req. Substitute
a.req throughout. More explicitly rewrite by treeIndex, fields at
4320 and packed_pos applied to coords. Use BitVec.toNat_ushiftRight
and Nat.shiftRight_eq_div_pow. Unfold Keys.pos and Attached.Route.shift
in the three cases. With p = x.p write a₀,a₁,a₂,a₃ for its four
natural indices. They are bounded by 512, 992, 512 and 412 respectively
by [S0](../../src/Alias29Masks.lean) and the definition of Digest.Place.
Discarding the lower fields gives exactly the following integers.

| layer | register as a natural | maximum | exclusive treesL bound |
|---|---|---|---|
| ht2 | a₃ | 411 | 412 |
| ht1 | a₂ + 512 a₃ | 210943 | 210944 |
| ht0 | a₁ + 1024 (a₂ + 512 a₃) | 216006623 | 216006656 |

Each bound follows by substitution of the individual maxima into
the increasing affine function. The padding at ht0 leaves 32 unused
values at the high end. These are exactly the three treeNumber
expressions in [A5Packets](../../src/SignLogA5Packets2752.lean) and
the bounds in [PlaceLayers](../../src/Uniform2752ReaderPlaceLayers.lean).

## Using the comparison

For two KeptHead witnesses apply KeptHead.stageAt at the common l
on each side. Unpack each stage.archive as in
[bufferAt](../../src/SignLogRetainedBuffer2752.lean), retaining the
Builder and Shared for its own I. Apply builderInputs twice. Rewrite
by equality of places and use BitVec.eq_of_toNat_eq for x11.
Substitute into builderAcross, with the two CoeffAt and Scheduled
witnesses at the fixed member. For each f < leaves l and k < 9,
compose the inverse of the first Shared.2.1 equation with this
result and the second Shared.2.1 equation. The triples agree on
the whole valid domain. The two Shared.1 equations and Builder.tree
also give equal I.tree. Do not conclude equality of Inputs outside
the valid domain. This specialization presupposes that both stages
were reached. Transporting success to obtain a second stage still
needs a separate argument.
