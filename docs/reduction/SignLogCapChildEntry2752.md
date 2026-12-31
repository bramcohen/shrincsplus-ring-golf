# Initial owner credit, carry and callback inputs at 2,752

## Approach and estimate

This specializes the installation in SignLogRingComparison2752 and the
two visits in sections 5.1 and 5.2 of SignLogAtRequest2752 to the
premises of physicalPrepared in SignLogCapChildPhysicalPrepared2752.
Use the existing execution witness from Start.installed. The additional
proof work is one symbolic evaluation of the 19 prologue words, the row
induction of SignLogCapChildHeaderExit2752 and projections of existing
frames. These checks add zero instructions and zero hashes.

## Credit and carry

Let s be the state before the ring search and t the first owner seek.
For slots use the entry w and execution in Start.installed. In the
prologue, LUI followed by ADDI puts 0x119000 − 976 = 1150000 in x8.
The store to 0x100010 replaces the low 32 bits. Extract this half
with extractWord32_replaceWord32_same, leaving the high half arbitrary.
The row run preserves the word by Fixed.mem. The clear preserves it
by Cleared.other and the slot ranges at nodes 2 and 3. The concatenated
run has length and cost 19 + rowsCost + 396 = h.cost + 390. Steps.det
identifies the final state with t. Thus slots t = 1150000 even though
the projection Ready alone does not record this word.

For the carry use Start.search.ready.saved at 0x18f0. This word lies
in [0x18d0,0x1920] and differs from the refusal word 0x18f8. Taking
toNat gives readTarget t = readTarget s. Supply readTarget s = c.val
for the intended c in Fin (newCT 0), or the corresponding strict bound
to form c. Preservation alone cannot give a range for the incoming
word. At a normalized ownerStart, install writes the target as a
64-bit word, so a target below 2^64 reads back unchanged.

## Context

The two fields of Context are the prepared path inputs and the bounds
RingFields on the guard and 44 sibling triples. For an initial Primed
state use Primed.seek with SearchStart.ready and SearchStart.storage.
For a Source and Start the table already follows from sourceFields.
Use Header.of_seek with the table, Buffers.seek with the saved buffers,
and SaltWords.seek with the incoming salt words. In this version the
initial buffers and salt remain inputs. In particular the omitted
fields of the normalized visit cannot be set to zero merely by citing
an installation of the physical tree.

For the second field, Earlier on this seek restricts directly to index
1 and indices 4 through 47. A second route uses the pre-copy state r
and the corresponding Row2.Output. Require that the triple at 8192
is below capacity k 1, and the triple at Row2.src 8288 i below
capacity k (4+i) for i < 44, with k = profile p. Apply guard_triple
and sibling_triple to the three copied lanes. AtSelect.inputs preserves
each destination. Dispatched.tree preserves them via Ready.frame and
the dispatch memory equality since the addresses lie below 0x80000
and avoid 0x18f8 and 0x2008. Hence fixed_triples transfers the bounds
to the seek. The copy and its bounds must refer to the same state.
A bare existential copy supplies no numeric bounds on its inputs.

Use these results in physicalPrepared. The entry proof replaces credit,
carry at the seek and Context by the corresponding upstream facts.
The successful model, unique tip packets, Choices and stopped-prefix
cost conditions of that theorem remain in force.
