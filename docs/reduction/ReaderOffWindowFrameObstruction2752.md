# An off-window frame does not force a signing win

Fix a snapshot, payload and live measured choice of seed whose
decoder accepts an observed word (w). Choose a message/salt frame
(k_0) outside the canonical source windows for the payload's salt
starts. Fix a word (b) rejected by the digest's initial validity
test. Keep the snapshot's raw coefficients and private coin.

Use the message-frame splice to make the retained reply at (k_0)
equal to (w), and the replies at every other message frame equal
to (b). Keep all non-message retained cells. This is a construction
on the Snapshot record with the same domain. Its completed ordinary
table is exactly the existing message splice, so
`rowDecisions_splice` and `frameDecoder_splice` preserve the
live measured choice and the decoder as a function of the word.
The decoder still accepts at (k_0).

The source's canonical salts depend on the same payload salts,
so no canonical frame is (k_0). Their replies are all (b).
The placed source reads those replies exactly because the message
queries are unclassified. Every canonical source pick is none,
independently of the source mark. The necessary canonical-pick
condition for Wins therefore rules out every signing win. The
placed signing digest returns none at (k_0), while the preserved
posterior decoder returns the accepted word.

This is a conditional construction of a mismatching frame from
one live accepting instance and an off-window frame. It applies
to the general Snapshot record. It does not claim that the
modified retained record was emitted by a particular freeze
policy or that the original experiment samples it with a
specified mass.
