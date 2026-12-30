# Checking short ordinary paths with a step limit

## Approach

Use the previously verified state transitions on the installed signer
for short ordinary paths. Check the code placement of the words used
by those paths in both images. Count down a local fuel value so that
only the instructions before the end of the path require placement.

## Estimate

The additional packet uses fifteen ordinary instructions. Parsing takes
thirteen. The first vacant-slot insertion uses at most 23 instructions.
From the insertion PC the 23-step control flow reaches thirty distinct
source addresses per layer even when both sides of each branch are
included. The proof excludes all indirect jumps from these paths.

## Proof

A lookup in a list of placed blocks gives a word fetched at the
current PC in both images. Use the decoded microinstruction to check
the next address. For branches require both successors to pass the
remaining check. Each fetch must be in the lower tree interval, away
from all layer stops. Induct on the ordinary execution with its step
count bounded by the check fuel. The result includes the stopped
prefix, unchanged final state and unchanged ordinary cycle count.
