# Keygen HT3 triples at the caller

[HT3Triple.keygen](../src/HT3KeygenTriples2752.lean) starts the keygen
image for the 2,752-byte signature format on an arbitrary secret key
and fixed HASH function.
It uses the key's high 128 bits as the PRF seed. After **29,215,308
instructions, 87,035,337 cycles and 380,723 HASH blocks**, the machine
has returned from all 35 groups and set up the first packet after the
loop. The run includes the loader and the caller's nine setup instructions.

For every `f < 412`, the three consecutive nodes at `0x80000 + 72*f`
are entry `f` of `Top.triples` applied to the evaluated `Top.leaves`.
These are the endpoints of chains 19, 20 and 21. The
[signer proof](HT3Coeff2752.md) uses the same list.

## From the image to the list

1. [converted_for and Table.follow](../src/HT3CoeffTable.lean) cover
   the two images. The actual PRF answer words determine the
   coefficients, which survive each leaf in the group.
2. [HT3Triple.from_part](../src/HT3KeygenGroup.lean) executes every
   [keygen leaf](HT3KeygenLeaf.md) from that table. The last dispatch adds two
   instructions in groups 0–33 and three in the short group 34.
   Evaluating both traces with zero remaining fuel identifies the
   actual return state.
3. [HT3Triple.returned and at_ports](../src/HT3KeygenGroups.lean)
   keep each earlier triple through all later groups and the caller's
   writes. Leaf `f` uses group `f / 12` and position `f % 12`.
   [HT3Coeff.leaf_eq](../src/HT3CoeffWalk.lean) identifies this entry
   with the ideal leaf walk for the supplied key.

The result ends at PC `0x117c`. The subsequent HT3 traversal and
selection of the public-key root are separate obligations.

[The branchwise leaf walk](HT3LeafSim.md) stops earlier at `0x1158`.
It proves the same triple layout on every branch of `Top.leaves sk`
before packet setup and the first scan tip.
