# Venue verification and packed submission identity at 2,752 bytes

The landing check has two inputs: the accepted venue replay for the exact
packed artifact and a reference for the project-approved submission. The
venue replay fixes the meaning of the certificate. The reference fixes which
program images the project is delivering.

## What the venue verifies

The [source-policy check][policy] checks the layout, source rules, and claim
before compilation. The [full verifier][verify] copies the trusted contract
and pinned dependencies, renders the challenge from the submitted claim,
and launches the comparator. It requires the comparator's success result.

At the [pinned comparator revision][pin], [`compareAt`][compare] compares the
exported statements of `signature_bytes`, `layout_offsets`, `algorithm_bytes`,
and `certificate`. It walks referenced constants from their types and from
the primitive roots. Ordinary constants must have equal exported
`ConstantInfo` in the challenge and solution. The specified theorem and
definition targets have their own comparison rules. The [driver][driver]
also checks the permitted axioms and replays the candidate's exported
declarations in a fresh Lean kernel. An ordinary Lean build can be used for
debugging. Acceptance requires the full verifier.

The [challenge template][challenge] designates
`ShrincsGolf.Challenge.submission` as a definition to fill. The comparator
checks its constant header, including its type, and safety, and follows its
type dependencies. Its value is the candidate's choice. In particular, an
`algorithm_bytes` proof compares a sum of lengths. Equal sums can describe
different code or data. The other three approved statements still refer to
the candidate's actual `submission`.

## Identity lemma for the project gate

Let `reference packed : ShrincsGolf.Submission`. Define `manifest` using the
trusted projections, in this order:

1. `sizes.signature`.
2. `layout.message`, `layout.secretKey`, `layout.publicKey`, and
   `layout.signature`.
3. The pair `(code, data)` from `image .keygen`, `image .sign`, and
   `image .verify`, in that order. Keep each `List (BitVec 32)` and each
   byte list intact.

The exact statement is `manifest reference = manifest packed ↔ reference =
packed`. The reverse direction is congruence. For the forward direction,
project equality of the five scalars and of the six lists from the manifest
equality. The sole `Sizes` field gives equality of the size structures, and
the four `Layout` fields give equality of the layouts. The two lists give
equality of each `Riscv.Image` by its two-field constructor. Apply function
extensionality to `Program → Riscv.Image`, then eliminate `Program` into
its three constructors and use the three image equalities. The three
`Submission` fields are now equal, which gives the conclusion by its
constructor. The respective field lists are fixed by the trusted
[parameters][parameters], [machine][machine], and [programs][programs].

Given such a manifest match, the full venue replay checks the four final
obligations on `packed`. Substituting the proven `reference = packed`
gives the very same obligations on `reference`, including
`ShrincsGolf.Certificate reference C` from `certificate`. Use the expected
contract commit and claim, including `C`, as separate gate inputs. `C` is a
theorem parameter outside the submission structure.

## Making the check mechanical

- Compute the reference manifest from an approved source commit using
  trusted projections. Record the commit, toolchain, venue contract, and
  expected claim. Use the candidate's elaborated venue definition as the
  packed input. Both sides must identify the exact artifacts checked.
- Compare the manifest as a typed value or with an injective serialization.
  A serializer can use length-prefixed natural numbers, a length prefix for
  each ordered list, 32-bit words in a fixed byte order, and one byte per
  data element. Explicit list boundaries distinguish the three programs and
  separate code from data. Byte equality of those records implies the
  manifest equality above. Human-readable source, pretty-printed terms,
  image lengths, and the total claim `A` are insufficient equality checks.
- Perform extraction in a trusted harness with the same elaborated
  definition that passed replay. An equality check in Lean can reify the
  approved lists, use trusted projections, and prove equality per field in
  a fresh kernel. If an evaluator proposes values for reification, check
  them against the logical definition in the kernel. Treat reduction
  resource use as an open implementation check. Test the
  harness on one identical pair and one pair with a single byte changed at
  the same length. The equality check is a project-side validation step
  and does not need to increase the submission source size.

This gate applies to the packed artifact regardless of which R1, R3, or R5c
rewrites produced it. Local rewrite tests help diagnose build breakage.
The full verifier checks the pinned statement and its trusted dependency
cone, and the manifest equality covers the candidate's definition hole.

## Reference for this project

The [project checklist][checklist] selects `Alias29.U2752.images2752` at
`C = 502029`. The expected signature size is 2,752 and the total algorithm
size is 190,832. The [layout][layout] gives message, secret key, public key,
and signature offsets of 48, 0, 32, and 80. The expected image sizes are
2,856 bytes for key generation, 72,984 for signing, and 114,992 for
verification. These values are input checks for the reference extraction.

The [existing exporter][export] already writes the six byte streams in
separate files, with little-endian 32-bit words. Its packed-side counterpart
must target `ShrincsGolf.Challenge.submission`. Extract a fresh reference
from the approved image commit. The last [legacy checksum update][legacy]
used `Signer.image`, the 72,816-byte signer. The current
[`images2752`][current] uses `SignerLog.image` instead.

[policy]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/verifier/check_submission.py
[verify]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/verifier/verify.py#L173-L237
[pin]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/verifier/setup_tools.sh
[compare]: https://github.com/leanprover/comparator/blob/c0c5a52d2aff92b457c3e5ed4a68c1ebc5795809/Comparator/Compare.lean#L34-L108
[driver]: https://github.com/leanprover/comparator/blob/c0c5a52d2aff92b457c3e5ed4a68c1ebc5795809/Main.lean#L257-L287
[challenge]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/verifier/Challenge.lean.in
[parameters]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/ShrincsGolf/Parameters.lean#L85-L95
[machine]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/ShrincsGolf/Riscv.lean#L20-L24
[programs]: https://github.com/Layr-Labs/shrincs.golf/blob/1803805f94703c83f68110b5fda3eb326ce41557/ShrincsGolf/Programs.lean#L7-L16
[checklist]: ../CHECKLIST.md
[layout]: ../../src/Admission2752.lean
[export]: ../../tools/export_images2752.lean
[legacy]: https://github.com/bramcohen/shrincsplus-ring-golf/blob/20f7c28df/src/Images2752.lean#L13-L19
[current]: ../../src/Images2752.lean
