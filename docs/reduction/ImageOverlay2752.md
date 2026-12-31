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

## Ordered alphabet overlay

At ee4770113 the consumers cost 11821 and 2571 B. Add 1666 for
the payload helper, 19907 for fields and 15700 for chunks. This is
51665 against 120362, saving 68697 with the decoder in Front.
Keep the original reference branch for the alphabet equality tests.

For each of top, second, middle, last and guard replace just the
right side of its Nat declaration in Alias29.Alphabet by the same
name in Alias29.Alphabet.Runs. Keep the original valid and validGuard
statements, five checks and total unchanged. The equality proofs in
AlphabetAudit2752 on the reference branch establish substitution
under every word index. Equal lengths and digit validity alone would
allow a permutation and do not suffice. In the data image the five
byte intervals have lengths 510, 510, 2890, 4050 and 510. The ordered
concatenation therefore occupies precisely [24576,33046).

Run python3 -I -B docs/reduction/scripts/ImageOverlay2752.py. It
checks both streams against the pinned input, expands all five
multiplicity words, compares each packed value and rebuilds every
payload byte in the six disjoint intervals with zero fill elsewhere.
The 40960 B payload matches the literal input and its SHA-256
e7bd7fd10419f30a8eaf81206573ab6ff5a2d9e343ee070a1e657e538db42e6b.
No original literal needs to enter the packaging closure for this
test. Do not apply the separate alphabet saving until charging its
consumer and the full enumeration helper against 12481 B.
