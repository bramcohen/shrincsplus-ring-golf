# Exact deltas for paired width-run masks

RS-20 concerns the explicit masks in the `Uniform2754PairedLowWidthRun*`
family. Each mask describes 729 sites, with one six-bit field per site.
The proposal changes the representation of the natural number used by
`MaskColumns`, leaving its coefficients and slice boundaries fixed.

Order the source file names. For each mask choose either zero or an
earlier mask as a reference. To encode the difference, take the set
of positions of one bits in their exclusive-or, in increasing order.
A position is below 4,374, so it fits in two base-85 digits. Decode
the pair `(a,b)` as `85*a+b` and toggle that position in the reference.
For every position `i`, the decoded mask's bit is the reference bit
exclusive-or the indicator that `i` is in the decoded list, since a
toggle changes just one bit. The list contains a position exactly when
the old mask differs from its reference there. Thus the decoded mask
and the old mask have equal bits everywhere and are equal as natural
numbers. Earlier-reference ordering gives the induction that this
holds for all decoded masks, even if the reference is itself encoded.
Evaluating each decoded natural number before the existing `decide
+kernel` checks keeps the large slice computations split as before.

The exact standalone replay at `561069c34d` reconstructed all 198
distinct literal masks. The input has 206,016 hex digits, or 128,904
base-85 characters if each mask is encoded in whole bytes. Greedy
nearest-reference selection uses 22,378 delta characters and 1,961
characters of source names before declaration and decoder overhead.
The maximum reference depth in this screen is 22. The ordered output
digest is
`8c660fcb0238049f780a06d673a5422a22d852cafd2a67b0551e8a255ac34cc5`.
These are source-level counts. The submission reduction depends on
whether the pinned S2 root retains the masks.
