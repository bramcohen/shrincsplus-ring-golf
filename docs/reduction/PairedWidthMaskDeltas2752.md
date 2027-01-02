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

## Pinned S2 measurement of the integrated candidate

The final R4 stage at `561069c34d` retains 364 WidthRun modules
and all 198 explicit masks. The earlier scan of a flattened
venue was not sufficient to determine source retention.

The independently implemented candidate at
`7bf6c202a29a3010760c2eb7cb601f5d60ee3f98` uses cube
compression and shares slice proofs. Apply exactly the
223-file source patch from that commit to the pinned
`561069c34d` source. Repack the baseline and the trial with
packer `3bcb09729`, root `Uniform2752CertificateReduced`,
and the same venue export `Uniform2752Certificate2752.certificate_reduced`.

| S2 venue | Regular-file bytes | Venue entries | Largest file |
|:--|--:|--:|--:|
| Reference | 54,093,672 | 681 | 2,095,740 |
| WidthRun candidate | 53,959,523 | 681 | 2,095,740 |

The measured saving is **134,149 bytes**. The candidate remains
20,405,091 bytes above the 32 MiB cap. The directory byte sums
agree with the packer JSON, and the claim file is byte-identical.
The source-time delta codec above is a separate candidate and
earns no additional savings.

The package fingerprints are
`77f999e73014f22530d7f140e109e5b237a8aa9973993fca0ddf652757e7ed34`
and
`42d5e16e642db8bf278ffadd0a6381fabdc81552ad2148a839dea4fe8958ac7c`.
This is the pinned packer's size measurement. Kernel acceptance by
the venue checker is still to be verified.
