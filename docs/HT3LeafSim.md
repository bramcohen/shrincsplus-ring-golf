# The keygen leaf walk before the first scan tip

[LeafSim.keygen](../src/HT3LeafSimKeygen.lean) simulates the keygen
image against `Top.leaves sk`. It starts at the leaf routine's entry
at `0x1744` and stops on return at `0x1158`. It uses the invocation
and leaf entry supplied by [TopCall.keygen_leaves](../src/TopCall2752.lean).

[LeafStep](../src/HT3LeafSimBody.lean) specifies the work between
coefficient conversion and dispatch. [leafStep](../src/HT3KeygenSimStep.lean)
proves it for the actual image, including the three exported endpoints,
the register and memory frame, and the exact cost. A `SimRun` matches
each query and continues on every possible reply. The caller of
`LeafSim.keygen` supplies no HASH function or coefficient table.

## Which facts hold on each branch

1. [refresh](../src/HT3LeafSimRefresh.lean) proves the simulation of
   `Top.refresh sk i co` independently of `LeafStep`. At leaf indices
   divisible by 12 the real PRF runs. Its replies determine both the
   coefficient list returned to the oracle computation and the digits
   in memory at `0x5000`. Other leaves reuse the table at zero cost.
2. [visit_sim](../src/HT3LeafSimAdvance.lean) uses `LeafStep` on that
   list. The dispatcher either keeps the current table, reaches the
   next PRF with the seed intact, or returns through x1 after leaf 411.
3. [walk](../src/HT3LeafSimWalk.lean) binds those visits in the order
   of `Top.walk`. Every later visit preserves each completed triple.
   For every index `i < 412`, the three nodes starting at
   `0x80000 + 72*i` equal entry `i` of `Top.triples ls` for the
   very list `ls` returned on that branch.
4. [leaves](../src/HT3LeafSimKeygen.lean) adds the seven prologue
   instructions. The stack and return register survive. `keygen`
   specializes the result to the saved caller link `0x1020` at
   `0xb2000` and the zero tree index at `0xb2008`.

## Cost at the return

The 34 full groups make 13 PRF queries each. The last four leaves
share five PRF queries. Each leaf uses another 923 one-block queries.
That gives `34*13 + 5 + 412*923 = 380723` calls and blocks. The
instruction total is 29,215,287. The 87,035,316 cycles already include
the 130 cycles per block, leaving 37,541,326 other cycles.

[LeafSim.initial](../src/HT3LeafSimKeygen.lean) starts from the loaded
secret key with no invocation premises. It adds 12 ordinary instructions
and cycles before the leaf phase.

The [fixed-HASH run through packet setup](HT3KeygenTriples2752.md)
also includes 12 instructions before the leaf routine and nine more
after it. The branchwise results stop before those nine instructions.
No scan tip is consumed.
