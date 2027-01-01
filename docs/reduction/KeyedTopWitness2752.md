# Keyed signer top witness transcription

CERT.3.2.K2 uses the worked argument in Carbon3KeygenTopK2.md at
`9e71c9011491216d7d34c06fe5426cf94c64873a`. The common base is
`ee2bdc1617550945d7e3c8b5abb1aba9bc4a39a5`.

First transcribe §2.1–2.2 in SignLogCapMomentWitness2752.
Use TraceData's keyView for the actual Top.root computation.
For a queried coordinate in D, keyView holds the actual sample value.
For a queried coordinate outside D, both extended hashes give zero.
This checks agreement on every query of the original run directly.
Use Asked.eval_on_calls and Price.calls_on_calls for equality of the
result and of the ordered query list. The same agreement transfers
to another run once its original query list is included in keyRead.

The worked proof's §2.5 requires a top-price segment and a paid
owner continuation. In the integration base, paths_of_price takes
the segment as an input and OwnerStart.owner takes OwnerStart.Walk.
Offers.lower_supply provides the lower rows for arbitrary tree and
mark. These are the supplier interfaces to verify when assembling
the exact keyed Witness. Mark the leaf open until all suppliers are
linked to established leaves and the bundle is built and audited.

For §2.3, the common base already packages each path with both
`Prefix` and `TracePrefix` for `topCut`. Induct on its `LivePath`.
At every positive length, `Prefix.split` supplies the original
no-cut condition. Cancel the first step from both original prefixes
and reinsert that same step on the return-PC prefix. In the hash
case retain the original singleton query head. At length zero use
`TracePrefix.zero`. This implements the stop change in Lemma 2.4
using the existing cancellation lemmas. It works on both hit and
miss paths, independently of the top price and paid continuation.

Use `signer_seek` (keeping its prefix-length bound), `walk` and
`top_path` to obtain the two composable paths. The resulting
length is at most 31226211 plus `walkBudget`. Check that closed
number against CYCLE_LIMIT. `calls_root` identifies the concatenated
queries, and the two `finish` lemmas identify the exact return state
and query list of `topCall` at its original fuel.

For keygen inclusion, use `Keygen.Local.sim` from the closed
`KeygenTie.tie` with its step and cycle bounds. Its ordered trace is
the trace of `KeygenTie.plan.tagged`, by `Ordered.simCalls`. Unfold
`tagged` and use `Asked.calls_bind`. The first factor is the trace
of `plan.tree`, with `Option.map narrow` adding no queries. Thus the
ordered top-tree list is a prefix of actual complete keygen queries.
This is the §2.1 remark of the worked argument, on the precise
`Local.sim` interface at the common base.

## Supplier integration

Carbon-3's follow-up at `c81da63030ed496a9f483a0be8a6a289fb89fd97`
identifies `BootProof.common_price` on opus-b1's walk branch at
`96227071a89aaa1d1d9a8da492ea6725ae28c081`. Its allowance is
609051 blocks and 7299987591 ordinary cycles. The keyed theorem uses
that exact allowance. The retargeted segment is then passed to
`Reserve.WalkAtTop`, the statement of CERT.8.2.ASM. The counted
lower producer comes from `lower_supply`. The owner proof follows by
`OwnerStart.owner` from the walk for the same tree, mark and slot.

The merge keeps the common-base 206-cycle OfferLoop bound. It
incorporates the shared `Status` and `LivePath.until_return` proofs.
The two Status constructors now carry the existing `pair_tree`
field. The miss case proves the field vacuously. The hit case takes
the original proof from the same heap walk, as in `walk`.

The companion `keyed_top_const` specializes TraceData's
`keyedView_const` twice to the tree and mark. For equal transcripts
at the same message, both values agree.
