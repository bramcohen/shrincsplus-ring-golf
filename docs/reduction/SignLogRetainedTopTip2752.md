# The selected top tip, including the first insertion

Use f, r, t, d for the selected leaf number, first seek, HT3 return,
and saved path. Define topWords r f n from the nine words at
0x80000 + 72*f in r. Put the high words in bits 40,41,42 of
0x3100 + f*2^16 with n shifted by 33. Word one is zero. The six
remaining payload words are the low and middle words in order.
The nonce n is the zero-extended low half of the saved leaf link.

Claim that the saved cell at HT3.leaf f is PathMerge.parent of the
reply to this packet. For the ordinary tip case, TopOrigin provides
the actual request v with the same frame, the Saved insertion and
SlotEq through the return. The immutable header is 0x3100 + f*2^16
and the triple pointer equals 0x80000 + 72*f by the two branches of
the leaf numbering. StaticCopy gives the nine words and the zero
tree field. Saved.entry.left stores the low half of the request
nonce. SlotEq.links and SavedPath.Data.leaf transport this half
to d. Shifting a 64-bit word left by 33 depends only on its low
31 bits, so the saved half suffices even without an upper bound on
the original register. The value follows from savedTipValue.

In the first case HT3.leaf f = 512 forces f = 0, and Loaded.nonce
gives n = 0. Retain at startup the actual first query state u with
u[0xb2008] = 0, its nine words equal to r's, and the numeric reply
identity in r for FirstEntry.words u. Use exact_run_index and
Stored.value before projecting to Loaded. Parent.keep and BelowHeap
give the needed memory equalities. This is necessary because
Loaded.readback alone does not relate the source states to the
triple words in r. FirstEntry.words u now equals topWords r 0 0.
Use PathMerge.parent_value and the low 120-bit slice to convert
the numeric equation. The pair case is excluded by the leaf bound.

For a verifier packet P of layer 3, tree 0, leaf f and nonce n,
assume each group of three array words is the low, middle and high
word of P.x, P.y or P.z. The header agrees by insertField at 33,
40, 41 and 42 (nonce below 8 and each high part below 2).
The other words agree by projection, including the zero tail. Layer
3 has a single query and its reply reduction is PathMerge.parent by
LeafAnswer.parts with gap 8. KeptHead.nonce supplies the nonce
identity. Thus a common array of endpoints identifying these nine
words supplies the remaining leaf equality in TopRun.firstMerge.
