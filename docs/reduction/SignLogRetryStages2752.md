# Stage-local comparisons for the retry branch

## Approach

Use the same representative and selected place programs as the
successful-exit proof. Strengthen each successful transfer with
the shared lower frame. On a representative miss require the real
segment to reach its failure handler with that frame and the stack
restored. The owner comparison is needed only on a missing result.

## Estimate

Allow separate instruction caps for HT2, HT1, HT0 and the owner.
Their sum plus 45 must fit the paid allowance. The proof drops
the caps for stages after the first failure.

## Proof

A false selectLeaf flag means precisely that the representative
program did not return at the success PC. This step needs no
query coverage for the selected leaf. A true flag uses the
successful transfer, including its already required query coverage.
Accumulate the memory frames and step bounds only along the
reached prefix. Convert the resulting lower frame to a retry
frame and the saved path equality at the failure address.
