# Selected top to the first capped scan at 2,752

## Approach

Use the selected branch of the top tree. Run the existing copy,
token and count code windows independently of the old resume
routine. Keep only the saved path, log zero, seed words and
counted state needed for the new startup continuation.

## Estimate

The selected branch spends at most 51,878 ordinary cycles through
the count calls. Adding 3,651 for narrowing, the seed and resume
gives 55,529 ordinary cycles and one block from 0x1018.

## Proof

The chosen state supplies all source bounds and the initial
count workspace. The copy, token and count frames preserve the log,
low seed words and selected records. The high memory agrees with
the original image, so the path table is still loaded. Transfer
these facts to the counted state, use its capped continuation and
weaken to the common bound.

The table and seed lemmas refer to the submission carrying the
original signer. Name that submission explicitly. Its data agrees
with the log signer's data, so the initial states agree by the
code-independent definition of initialization. This use of initial
memory leaves all executed steps on the log signer.
