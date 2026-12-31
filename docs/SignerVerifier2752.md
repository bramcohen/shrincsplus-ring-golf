# From a selected signer output to the 2,752-byte verifier

[Emitted.round_trip](../src/SignEmittedVerifier2752.lean) connects the
signer at a winning owner offer to the verifier running on the actual
2,752 bytes it emits. The theorem is in
`Alias29.U2752.Signer.Scan.Attached.Route.Records`.

The signer segment starts at the [owner offer](SignerOwnerEmitted.md).
It succeeds with one HASH block and at most 97,339 cycles. For any
public key the [submitted verifier](Images2752.md) on that buffer
accepts exactly when the candidate computed from the original digest
and all 180 emitted fields equals that key. On acceptance the
verifier uses exactly 2,257 blocks.

## Why the two profiles agree

1. [Emitted.field_zero](../src/SignEmittedSalt2752.lean) identifies
   field zero with the triple at `0x70000` before the winning offer.
   The replacements for the selected owner leave this field alone.
   Its 92-bit bound and the two saved words determine the full value.
2. [Wire.pack_salt and Locate.answer_pack](../src/WirePackSalt.lean)
   recover those 92 bits from the packed bytes and identify the first
   verifier HASH with the message query for that salt. Field zero
   precedes all profile-dependent fields.
3. The original [message query](../src/Uniform2752LoopTape.lean)
   uses that salt. The verifier reads the same answer under the
   fixed HASH function. Selection identifies its place and token.
   `profile_eq` checks that the two profile functions agree at the
   chosen place.
4. [Emitted.typed](../src/SignEmittedVerifier2752.lean) supplies a
   typed record whose encoding is the final output buffer. Its
   digest is the original answer and its fields are exactly the
   signer's `emittedFields`.

## Acceptance for arbitrary inputs

[Reference.Decoded](../src/VerifierTyped2752.lean) bundles a passing
digest, a signature of the corresponding profile and the equality
between the digest and the message answer for the signature's salt.
For each fixed HASH and message, `Decoded.injective` proves that
two such records with the same bytes are equal. The salt fixes the
digest, which fixes the profile, so the single-profile codec's
injectivity applies.

`Reference.accepted_iff` characterizes success for any byte string
by the existence of exactly one such record encoding those bytes
and yielding the supplied key. [Reference.verify](VerifierReference2752.md)
already establishes the machine correspondence for all inputs.

## Remaining premises

`Emitted.round_trip` uses an actual `Emitted` result and the
`AttachedEntry` for the same paid attempt. The loaded message,
the index bound, the answer to that indexed query and a successful
selection are inputs. The words at `0x70000` and `0x70008` must
be preserved between the attachment and owner offer. The theorem
does not assume a profile, salt or parser equality between programs.

[The winning callback](SignerWinningVerifier2752.md) constructs the
emission and tracks the salt from a paid visit, given the intervening
execution and packing conditions. It remains to prove these conditions
from startup and to show that the computed candidate equals the key
returned by keygen on honest inputs.
