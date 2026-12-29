# Startup cut at the HT3 return for 2,752

## Approach

Take a fixed segment from the first tree instruction to the
return PC at 0x1010. Require the chosen tree and its mark only
on a nonzero return. Allow an early closed execution.

## Estimate

Four ordinary instructions launch the tree. Allocate 609,051
blocks and 4,408,522,852 ordinary cycles for the tree itself.
A nonzero return uses one branch and then at most 55,529 ordinary
cycles and one block. The zero return uses two steps followed by
three instructions at reject. Both fit the entry budget.

## Proof

At zero, branch to the next instruction and take the jump into
the shared reject. At nonzero, branch directly to the selected
copy code. The latter frame supplies the chosen data and two
seed words, while the failure log remains empty. Bind either
continuation to the tree execution and prepend the four steps
from the initial PC.
