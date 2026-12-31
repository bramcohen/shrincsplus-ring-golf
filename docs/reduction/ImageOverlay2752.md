# Charge the image streams at their two consumers

Retain the independent equality roots at a50a432a3. In the reference
checkout the six equalities in ImageStreamAudit2752 and both equalities
in ImageStreamSignerAudit2752 must compare with literal providers.
Running those proofs after swapping their references for the new
suppliers would be circular as an audit.

For a separate packaging measurement start with Alias29Images and
SignImage2752 at e8da4100f. In the former replace just the six hex
arguments following unpack by (Alias29.Streams.fields.getD j 0) with
j in declaration order. In the latter preserve the private blocks
definition, payload, layout and the declarations

```lean
def code : List (BitVec 32) :=
  blocks 32 64 (Alias29.Streams.chunks.take 124) ++
  blocks 32 28 (Alias29.Streams.chunks.drop 124)
theorem code_length : image.code.length = 7964
```

The first 124 blocks have 64 words each. The last has 28 words.
Thus 124 × 64 + 28 = 7964 and the original blocks_length reduction
applies. By unfolding blocks the expression is the right side of
signer_eq. For each of the other six declarations the right side is
exactly its audited expression. Replacing these definitions preserves
their values by congruence at every use. Demand the original literal
hashes and the original independent kernel comparisons before using
this reasoning. Preserve all payload checks from PayloadBlocks2752.

The planning debit is 51858 for Alias29Images and 68504 for the
already substituted signer including SignerPayloadBlocks2752.
Retain that helper. Charge the whole fields and chunks modules
including the auxiliary words and block counts. Charge the codec
only if FrontReplayPrice2752 has not already charged it. Exclude
reference audits, which would reintroduce the original providers
if linked as separate literal witnesses. No Alphabet credit here.
