# Lower leaf imports for triple agreement

## Approach

Triple agreement uses the log builder's group cuts and the join's
batch agreement. The two caller libraries each declare a different
LowerCall.Loaded. The agreement proof only needs the resulting leaf
witness, so put that witness in SignLogLeafWitness2752.

## Estimate

The proof uses two group cuts and equality of the two seed words,
tree register and input index. It reads nine output words for the
first triple. The split changes no instruction count or bound.

## Proof and elaboration cost

Move the definitions of Trace, Segment and Built verbatim from
SignLogLeafBuild2752 to SignLogLeafWitness2752. They use group
specifications, memory ranges and relinking, with no reference to
a caller. The builder keeps its original trace lemmas and construction
proof and imports LowerLeafBridge. Triple agreement imports the
witness and the join's batch agreement. Only the join's caller is
reachable on this second path. Neither caller library changes.

This introduces no new arithmetic or induction. Compare all declarations
with the previous source. Check the builder and the three agreement
theorems in separate import environments.
