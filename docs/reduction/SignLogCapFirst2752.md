# First capped scan at 2,752

## Approach

Start from FirstResume at 0x11cc with an empty failure log,
the selected path, unchanged high memory and the two seed words.
Run the same helper used by later retries.

## Estimate

With both counters zero the guard is active. The sequence takes
4 + 5 + 17 + 7 = 33 ordinary cycles and no additional hash.

## Proof

The bitmap and zero log give the empty physical history. Combine
the saved message, seed, marks, path and tables into Carry. The
resume stores change only header words. Reuse the retry invariant
for the scan fields, checking the live registers and memory at the
actual first entry. No retry slot test runs on this path.
