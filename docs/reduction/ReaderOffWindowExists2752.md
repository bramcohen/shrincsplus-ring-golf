# A canonical salt window leaves unused frames

Fix any placed source and any message. Its canonical signing window is
indexed by natural numbers below 2^25. Map each index to sourceSaltAt
for that message. The image has at most 2^25 members. Salt is
ZMod (2^92), which has 2^92 members. Since 2^25 < 2^92, the image is
a proper subset. Choose a salt outside it and pair that salt with the
fixed message. Equality of message/salt pairs would force the salt into
the image, a contradiction. This constructs the off-window frame
required by ReaderOffWindowFrameObstruction2752 for every source and
message, without assuming that canonical salts are distinct.

The off-window mismatch still requires a live seed and a word accepted
by its decoder. The finite counting argument does not supply either.
