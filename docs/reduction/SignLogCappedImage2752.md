# The capped failure-log image at 2,752

## Approach

Keep a single definition of `SignerLog.image` in SignLogCode2752.
SignLogImage2752 imports that definition and uses it for the sign field
of `SignerLog.sub`. Keygen and verification keep the same programs.
The interface needs only the three projections and equality of the
wire sizes. Installing the image in `images2752` is a separate step.

## Estimate

The 80 substitutions relative to the first failure-log image preserve
all instruction addresses. The list has 8,006 words and reuses the
40,960-byte data block. The sign field therefore uses 72,984 bytes.
Relative to the original 7,964-word signer, 134 words differ within
the common prefix and 42 more words follow. The HT3 windows of 77
and 17 words agree at 0x5b40 and 0x5c74.

## Proof

The code length follows by summing the packed block lengths. The byte
count follows by multiplying this sum by four and adding the payload.
For agreement, use the linear comparison in SignLogAgree2752 once.
The six placements in SignLogCapInstalled2752.md use 42 words in total.
Check each with its own slice equality. The saved payload gives the
same data base, so startup uses the same loaded state. The projections
of the submission and the wire sizes follow by definition.

## Elaboration cost

Keep the long arrays out of projection proofs. Check the lengths through
block lemmas and reuse the existing agreement result for unchanged code.
The largest retry slice has 17 words. The independent check in
scripts/SignLogSwitch2752.py unpacks each image once.
