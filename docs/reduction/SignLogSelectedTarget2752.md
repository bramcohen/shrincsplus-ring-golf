# Selected target at the first reveal

## Approach

Compare the physical caller state with the selected model caller state
at the same layer and row. Their cursors and physical prefix lengths
may differ. Match the two root registers and relevant heap cells.

## Estimate

Each ordinary caller path uses at most 684 times its depth plus 682.
Require the physical path to fit the limit and the model path plus its
initial prefix to fit the same limit.

## Proof

Use the two root registers to identify the root pair. Equal heap words
give equal selected sibling labels by descent. Follow both ordinary paths
to their first reveal and use the output targets. Uniqueness of a stopped
endpoint within fuel identifies the physical endpoint with any other
bounded prefix to that reveal. On the model side prepend the model prefix
and recover the state at the end of the selected run.
