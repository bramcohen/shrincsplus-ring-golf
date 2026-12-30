# Carry the identity in the boot frame

Refine the placement of the equality in SignLogRetainedRoot.
Store chosenPair tree = p in BootFrame itself. The sole construction
from_counts takes this equality from from_choice, which already
has it when rewriting the selected token input. None of the seed
or narrow steps changes tree or p. Thus BootFrame.front uses the
new projection, and BootPaths keeps its original list of conjuncts.

This eliminates a second equality parameter in each user of front.
At the separate banked scan, floor, physical result and both row
startup constructors the frame provides exactly the same equality
for StoredRoot. No proof about injectivity of mark is needed.
