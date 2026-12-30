# Entering a saved HT3 row at 2,752

## Approach

Strengthen the preparation step with the identity of the
selected child and the bound on the initial cursor shortfall.
Use the same rule for frame two and the two higher scans.

## Estimate

Preparation still takes at most 26 steps. A fresh cursor has no
shortfall. A live cursor inherits exactly the preceding reserve.

## Proof

The seek and join keep memory unchanged. The join chooses the
partner from the low bit of STEP. In the live branch the pointer
is the saved cursor. In the fresh branch the draw instruction
loads the first entry of that partner. Transfer the start and
counter through the preserved memory on each branch.

The preparation result also carries the memory equality so the
caller can reuse it for any saved word.
