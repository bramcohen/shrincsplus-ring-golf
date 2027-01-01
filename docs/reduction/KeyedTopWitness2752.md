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
