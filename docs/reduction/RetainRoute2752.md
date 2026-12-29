# Retain without Current at 2,752 bytes

## 1. Statement

Use [Radius.naturalRetain](../../src/Uniform2754ChainRadiusProofJointShiftDeck.lean)
at unit 2^500. Let Y k q d = PhysicalSum.ChainRim.PackedRow.directWord q d.
Sufficient numerical inputs in µG are

    directPrice (2^500) Y ≤ 1328.286
    dutyPrice (naturalDeck gridUnit) ≤ 103.714.

Then the sum of retainedAt over Fin 26 is at most 1432 + 123/1000.
The natural deck already has Due by naturalChecked. This is the
retain field itself. It requires neither Current nor an estimate
of the posted table. The numerical inputs remain obligations.

Here directPrice is [ChainRim.directPrice](../../src/Uniform2754ChainRimForecast.lean)
on the original Tables. The repaired warm witnesses estimate a
different price on Offset.Tables. They cannot supply the first
inequality without a comparison. With the sharper terminal cap
103.713903664, the exact direct allowance is 1328.286096336.
