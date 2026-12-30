# Capped signer assembly at 2,752

## Approach

For each input and fixed hash, choose the tree state and marks
produced during startup. Use the same witnesses in the entry
postcondition and all four paid row obligations.

## Estimate

Use 609,052 blocks and 4,408,578,386 ordinary cycles at entry.
Each scan has one block and up to 425 ordinary cycles. Each paid
attempt is bounded by the sum of the four row budgets. The exit
cost is three ordinary cycles. These are the premises of the
weighted termination theorem.

## Proof

The entry establishes Ready at zero. Both Ready and Pay imply
activity. Apply the scan theorem with the installed restore
window. A skip goes directly to the next cut. For a paid scan
compose the four row segments. A closed segment needs no
continuation. An inactive cut reaches the shared reject. Apply
the key evidence and verifier termination theorems to close
the other two modes.

The six code windows are supplied by the installed image lemma.
The entry and paid rows remain hypotheses of this interface.

The entry allowance leaves 6,921,614 ordinary cycles before the
local bound of 4,415,500,000. It includes the four launch steps,
the tree segment and the 55,530-cycle return path.
