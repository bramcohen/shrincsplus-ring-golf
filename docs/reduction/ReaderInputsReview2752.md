# Reader input review at 2,752 bytes

Reviewed at 7a725de666. PASS means the mathematical construction supplies
the indicated field given its stated prerequisites. It does not certify
the machine invariants used as inputs, the probability law of the
preparation, or a Lean implementation. The row definitions here use
[SignerLog.sub](../../src/SignLogImage2752.lean).

| Input | Verdict | Scope |
|---|---|---|
| loss 3 (HT2) | PASS | exponent 52 |
| loss 2 (HT1) | PASS | exponent 46, 247 charged nodes |
| loss 1 (HT0) | PASS | exponent 41 |
| loss 0 (owner) | PASS | all three widths |
| Printed old-width overflow estimates | FAIL | all four strict exponents corrected below |
| K, keyRec | PASS | constant row factors |
| Ut | PASS | fixed cells |
| Us | PASS | fixed and top cells |
| Ub | PASS | fixed, top and suffix cells |
| Uo | PASS | higher carry and local block |
| ft | PASS | HT2, incoming carry below 55304 |
| fs | PASS | HT1, incoming carry below 55713 |
| fb | PASS | HT0, incoming carry below 55563 |
| fo | PASS | owner, incoming carry below 54398 |
| panels | PASS | annotated history with empty coordinates |
| lastWriter | PASS | matched log image, mask, issuance and placement |
| lastWriter for the original images2752 from this argument | FAIL | missing identification with the original signer |

## Probability and the exponent correction

For [ShortLists §3](ReaderShortListsLog2752.md) fix the exterior and enumerate
all potential nondraw calls in postorder, including a second call for
each HT1 and HT2 tip entry. Both headers of a double tip carry the nonce
([input and again](../../src/VerifierLeafPacket.lean)). Earlier successful
distinctness checks separate the operands of unary requests and the
ordered operand pairs emitted by discovery. This uses the high bits
of the 129-bit menu operands. Across sites use the header, including
degree and stage. Thus on each unstopped transcript the next queried
coordinate is fresh. A specified stopped transcript of length k fixes
exactly k words and has mass 2^(−256k) on either space. Sum over these
disjoint transcripts. There is no conditioning on successful completion
of either root child.

Each retained collision forces a low-119 collision. The 119-bit tip
projection only feeds modulus-one joins. Charged joins see the full
low 120 bits. The root child slots on each side are fixed by the
schedule, so for a fixed bucket the moment at base two is at most
(1 + 1/m + 2^−120)^c by multiplying the c single-slot expectations.
The union factor is 2m and the first excluded count is 257.

The [independent check](scripts/ReaderInputsReview2752.py) brackets the
resulting expression by rounding down and up at every multiplication
on a 192-bit fractional grid. The table gives k such that the old
expression is strictly between 2^(−k−1) and 2^(−k).

| Tree | Slots | Within-list pairs | k | Safe exponent at enlarged width |
|---|---:|---:|---:|---:|
| Owner 16 | 56890 | 112897970 | 140 | 111 |
| Owner 32 | 63258 | 111270690 | 140 | 111 |
| Owner 64 | 82234 | 111633538 | 140 | 111 |
| HT0 | 95406 | 134653466 | 126 | 112 |
| HT1 | 104496 | 108604602 | 79 | 79 |
| HT2 | 105160 | 144008104 | 74 | 74 |

The [original checker](scripts/ReaderRowsShortLog2752.py) subtracts
denominator bit length from numerator bit length for display. For these
dyadic values this gives the floor of the binary logarithm. Add one to
that displayed exponent for a strict upper bound. The rational assertions
against deltaCap remain valid.

For HT1 the 128 width-81 lists include eight uncharged joins. The
remaining lists below them have multiplicities 240, 496 and 992 at
widths 69, 9 and 3 respectively. Use the complete-block residue
implication and [any_short_le](../../src/Uniform2752JoinTails.lean)
on the low-word projection, which is uniform by equal fibre sizes.
For each e the sum 255·1023/2^(e+10) + 2^−74 + 2^−87 is below
2^(8−e). The last term covers all incomplete blocks since
105160·512 < 2^27. Repeats cost less than 2^−91.
For owners, [the individual bounds](../../src/Uniform2754Shortage.lean)
weighted by the number of joins cost 39, 17 and 27 units of
1023/2^46 respectively. There is no remainder. Repeats and overflow
together cost less than 2^−80. These prove the four
[loss targets](../../src/Uniform2753ScreenRates.lean).

## Row inputs and first facts

Use the enlarged domain of [Rows §§1–4](ReaderRowsLog2752.md).
The normalized endpoint replies are coordinates of y even when the
physical operands will depend on a secret. Each row ignores both
outer arguments, so [fixedFactors](../../src/Uniform2752ReaderRecord.lean)
works with Unit and representative zero. The full key used to weight
the preparation is a different object.

For Ut, agreement on fixed coordinates fixes the HT3 record and
the endpoint triples. For Us the additional top block fixes the
selected HT2 record at d. For Ub the additional suffix block fixes
the HT1 record at (c,d). In each step equal selector arguments give
equal options, hence equal enabled flags and mapped tags including
the carry. In Uo add the branch block for the last HT0 selection.
The default carry zero on absence is still a valid input. The sigma
pair of address and block restriction is determined by the owner's
own cells. The address check in exitOne is reflexive after installing
the draw at that same address.

For the [four facts](../../src/Uniform2752MaskFirstFacts.lean) use the
[offer packet](../../src/Uniform2752OfferClass.lean) with fixed header,
four arbitrary data words and two zero words. In ShortLists §1 the
converse should read q = j.1.1, then q.1 = 0 and the payload is q.2.
The two subtype projections already return a query. Re-encoding the
four data words proves the inverse and the complement supplies all
remaining coordinates. A disabled upper tag has empty zero fibre, so
a constant false short test and an initial segment embedding suffice.
Otherwise distinct discovered index pairs give distinct ordered
128-bit operand pairs by child distinctness. Taking the reference
number of offers preserves injectivity. All four carry ranges use
[CountScreen.data](../../src/Uniform2752ScreenCensus.lean).

For issue this review uses [the prefix simulation](ReaderIssueBuckets2752.md)
as a prerequisite. On false exhaustion, skipping consumes an offer,
refusing consumes an offer and one refusal, and neither empty counter
can be reached before acceptance. Thus that simulation forces a one
on any alleged completed upper zero witness. For fo it forces a one
on the isolated zero-base run itself, including when the incoming
carry defaulted. Installation reads back exactly the sampled block.
This checks the interface independently of the instruction-level
proof of the simulation.

## Physical panels

For each supported pair in [Preparation §2](ReaderPreparation2752.md)
take the leaf's carry, player coins and public key. Use the background
at padding and the whole selector from the pair. In the
[desk](../../src/Uniform2752ReaderEmpty.lean) fold past annotated issues
as in [ServiceRule §§1–2](ReaderServiceRule2752.md), adding the supplied
current lookup for payload only. Retain tickets even on absent signatures.
The closure is monotone, so the recomputed sets contain every prior
release. This implements the current grant with an empty coordinate
type. Use the partial rule for unframed reads and the past-only bid.
[Panel](../../src/Uniform2752ReaderPanel.lean) already strips the four
padding entries and routes framed reads. Do not strip again in the desk.
The classifier handles seed forms before calling the bid.
[ReaderLeaf.physical](../../src/Uniform2752ReaderPanels.lean) now supplies
every field, with no access to future lookups or realized starts.

## Active sign agreement

Read [R9 §2.3](ReaderR9Proof2752.md) with the hypotheses of
[installedPath2752_place](../../src/ReaderGridP2752.lean). Active
supplies an actual winning index at a kept place. No assumption
that all earlier sign commands were active is available or needed.
The index bound and common low salt start allow first-present replay
as in [LaunchWitness §2](ReaderLaunchWitness2752.md).

For an earlier bare pass with a paid failure, replay through the first
failed stage using the common incoming carry. On inactive owners use
all five quarter nonces and the fixed remainder including middle
requests, as specified in [PhysicalPlaces §§4–5](ReaderPhysicalPlaces2752.md).
On a logged skip use the earlier failure sharing that stage. Both
cases exclude a decoded opening. Framed message cells are retained
in background by [Mixture](ReaderMixture2752.md), so the winning
answer agrees before applying the decoder. This avoids assuming
first presence to prove equality of that answer.

The current ticket exposes the demanded cuts even with the empty
grant implementation above. The deep and menu fields occupy 1…47,
the four chain vectors occupy 48…133, and nonce and special slots
occupy 134…143. Salt is field 0. The check enumerates both irregular
leaf indices, deriving ordinary counts from heap depths using
[HT3](../../src/SignHT3Select.lean) and [HT1](../../src/SignLowerPick.lean).
With [owner height](../../src/SignMenuRoute2752.lean) the sum is always
36. Predecrement from 0x710e0 by 24 per ordinary store ends at
0x70d80. Special stores leave this cursor alone. Given the reached
writer and triple preservation, all fields and range tests agree,
so packing gives the sign equality required by the step.

Keep the image fixed throughout. The 26-payment image maps local
refusal to zero. On the 15-payment image status four rejects and
cannot precede a retained success. The latter argument requires the
corresponding capped projections and issuance invariant throughout.
Neither changes the signing program in [images2752](../../src/Images2752.lean).
Equal wire sizes alone supply no baseline lastWriter.
