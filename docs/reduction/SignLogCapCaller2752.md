# Caller exits at 2,752

## Approach

Work at the caller after the tree has returned. Distinguish the
status here from the value at an earlier internal callback.

## Estimate

For status zero the caller takes four ordinary steps into its
failure handler. Status four reaches the shared reject after three
ordinary steps. Neither path uses a hash or changes the stack.

## Proof

Check each of the six caller windows. The first instruction sets
the comparison register to four. At equality the next jump goes to
0x136c. Otherwise the second comparison tests against zero and at
equality jumps to the row's handler. Use the actual jump words and
preserve all memory through the transfer.
