# From the selected top return to the scan

## Approach

Instantiate the copy loop, token extraction and count-table runs on
the 2,752 failure-log image. Use the existing symbolic block results
and image-independent output predicates. The program counter at the
start of the copy is 0x1018. The failure-log count must survive the
same high-memory frame as the loaded lookup tables.

## Estimate

The 822 visits cost 4 + 410·21 + 412·14 = 14382 instructions
including setup. Two divisions and the token stores take at most
1324 instructions. Setup and both count calls take at most
16517 + 19637 = 36154 more. This gives 51860 through 0x1114 and
55507 through the first scan including SignLogBootSeed2752. With a
2^30 startup allowance the prefix to 0x1018 has 1073686317 steps.

## Proof

Check the actual instruction windows, then apply the symbolic
execution results with those code witnesses. Track the original
source address at every pending entry. An internal visit installs
its two source pointers into pending slots and writes the relocated
links in the processed slot. A leaf only copies its record. No
destination reaches 0x58000. In particular all words at and above
that address, including 0x58200, keep their values.

The copied pair determines the tokens. Both divisions use divisor
5·75723 and leave the pointer words untouched. The count calls
operate on the zero workspace below the copied tree. Their frame
therefore preserves both tokens, the saved records, the log count
and the seven path tables. Apply the loaded path-table theorem
with the frame above 0xff6000. Use the empty initial log word and
the top return's preservation of that word. Combine with the
3647-step suffix previously established.

## Lean

The local runs in SignLogBootCopyStep2752, SignLogBootCopy2752,
SignLogBootTokens2752 and SignLogBootCounts2752 instantiate the
proofs from SignSaveTopStep, SignSaveTop, SignTopTokens and
SignCounts2752. SignLogBootSelected2752 connects them to the scan.
The top search itself is an input.
