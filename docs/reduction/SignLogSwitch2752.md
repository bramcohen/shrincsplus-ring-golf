# Installing the capped 2,752-byte signer

## Approach

Keep the original three-image submission under `legacy2752`. Use
that term for proofs whose hypotheses or conclusions execute the
original signer. In particular, the leaf split identifies an actual
execution suffix. Its signer is the one in `LeafMark.image`, so the
split, the retained launch states that start from it and the earlier
live instance must use the original submission. The earlier live
instance alone gives no live instance on the capped image.

Separate the instruction array into `SignLogCode2752`, which imports
only the original signer for its payload. Install it in `Images2752`.
Keep `SignLogImage2752` as the submission interface. No code module
may import the submission that it defines.

## Estimate

The old list has 7,964 words. The capped list has 8,006. Both load a
40,960-byte payload. Hence the two sign images cost 72,816 and
72,984 bytes respectively. The new total is
2,856 + 72,984 + 114,992 = 190,832 bytes, below 32 MiB.
Of the shared prefix, 134 positions differ. The two HT3 windows at
0x5b40 and 0x5c74 contain 77 and 17 unchanged words respectively.
Check the lengths, changed indices, and windows with
`scripts/SignLogSwitch2752.py`.

## Proof

In a submission made by the common constructor, the keygen and
verification projections are independent of the sign image. The sign
input sizes also agree. The initial sign memory depends on the input
and payload alone. Quantify over the two instruction lists before
instantiating this equality. For a table proved loaded on the old
image use that equality with the original signer. A statement about
the installed submission uses its sign field. Instantiate the keygen
finish theorem with that field too.

For the two HT3 code windows the callers require the original image.
Name it directly in the two code placement lemmas. This preserves
their proofs and the callers' types. The capped transport uses the
shared-word result at the same addresses. For the head loop, use
the projection of the symbolic result at the program counter. The
heap row size and live predicate are the lower frame size and the
top seek predicate. These qualifications preserve the local
instruction statements.

## Lean cost

Count blocks by their lengths using the existing block-length lemma,
then add the three constant byte counts. Share the loaded-state
equality and the two placement lemmas. No consumer needs to compare
the two instruction lists by reduction. Resolve the eight keygen
finish applications through one image projection each. Check changed
indices in the existing agreement theorem once. The additional check
script performs a single linear comparison outside the kernel.
The legacy substitutions require no new case splits. Keep the old
and capped code declarations in separate modules so callers import
only one definition of each constant.
