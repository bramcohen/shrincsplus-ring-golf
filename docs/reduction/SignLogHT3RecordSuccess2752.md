# Recovering the successful root pair at 2752

## Approach

Keep the concrete return state of the checked execution. Decode the two
children from x12, x13, x15 and x16 before identifying the abstract pair.
Use the accepted root to relate these registers to the selected heap records.

## Estimate of the truth

Each child has two 64-bit limbs. The signer reads these as a 129-bit
node with zero high bit. The boot range lies entirely inside the caller
frame, and the root return changes no memory. The extra facts cost no steps.

## Math for the proof

The four register equalities of the accepted return identify the two
little-endian memory records behind x17 and x18. The return preserves
these pointers and the memory contents. This determines the actual pair,
even when two different pairs induce the same mark. The selected-mark
equality transports the chosen proof to that pair. The caller frame
supplies the boot range and the accepted return supplies log and seed
preservation. For an abstract pair fitting in 128 bits per child, the
two-limb reconstruction lemma identifies each child separately.
