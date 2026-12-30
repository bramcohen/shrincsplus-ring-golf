# Applying the sliced simulation at 0x5808

Use the suffix of SignLogHT3AbstractRoot2752 with p = 0x5808 and the
conversion of SignLogHT3SliceTrace2752. The precise interface to the
batch proof is a simulation for J = window image 0x5808, beginning
at any state s and returning to 0x1010 on all outcomes within the
simulation allowance. The postcondition may depend on the actual cost.

## Code and stop conditions

Project the original Matched.Blocks certificate to its five code
premises at instruction offsets 206, 283, 141, 300, and 318. Their
addresses are 0x5b40, 0x5c74, 0x5a3c, 0x5cb8, and 0x5d00.
Project TopCall.Code to its two premises at 0x5808 and 0x5dc8.
All seven addresses are at least p. Apply window_code independently
and reassemble the certificates on J. Only the seven inequalities are
closed computations. Keep the code lists as parameters of window_code.

The code length 8006 gives 0x5808 + 4 · 8006 < 2^64. Hence suffix_at
provides the source CodeAt. Every successful fetch on J has PC at least
0x5808, which excludes 0x1010 and both stop addresses 0x11cc and
0x1238. Apply path_of_sim under this cut. The result carries the original
postcondition at the evaluated ideal answer, along with a live path,
Prefix and TracePrefix with query list exactly the ideal calls.

## Prefix composition

Allow a preceding path from u to s with length d and calls L. Compose
it with the converted path of length n to obtain a path from u of
length d+n and calls L ++ calls h A. Apply Path.priced once at u,
using any fixed price at 609051 blocks and 4408522852 ordinary cycles
whose postcondition implies PC 0x1010. This proves d+n ≤ 4416094483
without arithmetic on the simulation allowance. Preserve the ideal
postcondition and its own cost bound separately. If the simulation
starts at tree entry, use an empty path. For a separate leaf stage
use its actual calls and rewrite the concatenation by calls_bind.

The specialization has constant proof size apart from the imported
lemmas. No source code comparison, normalization of a hash program or
expansion of either step budget is needed.
