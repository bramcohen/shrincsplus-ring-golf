# Keygen HT3 leaf outputs

[HT3Triple.leaf](../src/HT3KeygenLeaf.lean) starts the 2,752-byte
submission's keygen image at PC 6204. It takes the register and port
conditions in [LeafAll.Entry](../src/LeafAllRun.lean), a valid offset
`j` in group `g`, and the [coefficient table](../src/HT3CoeffTable.lean).
The table records the zero tree word at `0x2008` and the base-`P_F`
digits of `X` at `0x5000`. The group uses 25 coefficients, or 9 for
the short final group.

Let `f = 12*g+j`. Under any fixed HASH the keygen program exports the
endpoints of chains 19, 20 and 21 at `0x80000 + 72*f`. All nine words
agree with the three nodes of `Top.triple` applied to the evaluated
`Top.leafMarks f (coefsOf (LeafAll.digits g) X)`. The same final state
satisfies `LeafAll.Outcome` with the exact keygen `leafSteps` and
`leafCycles` costs and **923 one-block calls**.

## How the two images agree

* [Packet selection](../src/HT3MarksRoute.lean) and
  [one-block evaluation](../src/HT3MarksRound.lean) work in both modes.
  Keygen takes a single instruction at the mark test. The signer
  additionally stores each retained mark.
* [Keygen rounds](../src/HT3KeygenRound.lean) follow the same plain
  and absorbing inputs as the signer. At the terminal test keygen
  writes the three live limbs to the endpoint array.
* [Chain induction](../src/HT3KeygenChain.lean) starts from the actual
  Horner evaluation and keeps the earlier endpoints needed by later
  rounds. The step counts identify the resulting state with the
  execution used by the existing cost proof.

Connecting `X` to the PRF answers and carrying all 412 triples through
the remaining groups and return are separate steps. This leaf result
does not require a prior correspondence between the two machines.

## Branchwise keygen execution

[LeafSim.leaf](../src/HT3KeygenSimLeaf.lean) proves a `SimRun` against
`Top.leafMarks` from the same entry and coefficient table. On each
answer branch the returned leaf determines the triple in memory.
The proof retains the state at export, the actual dispatch, the
register and memory frame, and the exact `leafSteps` and `leafCycles`
costs with 923 blocks and 923 calls.

* The [round](../src/HT3KeygenSimRound.lean) matches the image's
  query to `Top.stepQuery` before taking an arbitrary answer. It
  accounts for the extra selector and loads on absorbing chains.
* The [chain](../src/HT3KeygenSimChain.lean) threads each answer
  through the next mark and writes the final endpoint.
* The [Horner setup](../src/HT3KeygenSimOne.lean) reads the current
  coefficients. The [22-chain loop](../src/HT3KeygenSimLoop.lean)
  passes each completed endpoint to the remaining chains and
  preserves the coefficient table.

The scope is one leaf after any group refresh. The group PRF and
iteration over the 412 leaves belong to the enclosing walk.

[LeafSim.leafStep](../src/HT3KeygenSimStep.lean) packages this result
as the [single-leaf interface](../src/HT3LeafSimBody.lean) for that
walk. It records the next PC, destination, leaf number and group offset
alongside the stored triple and the same exact price.
