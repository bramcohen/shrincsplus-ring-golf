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

If a live measured seed accepts a chosen word, apply the frame mismatch
construction at the frame supplied here. Its source salt component is
the same before and after message splicing because the payload and
message are fixed. Thus the existential frame has an accepting decoder
reply while the placed signing digest returns none. The two normalized
top pairs of the spliced snapshot equal their original values. This is
still conditional on the live accepting instance and concerns arbitrary
Snapshot records.
