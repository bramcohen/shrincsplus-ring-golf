# Direct owner calls

Transcription of the classification in ReaderPhysicalPublic2752
at 62e02bb5d. In Installed.DirectGate the common target is

~~~lean
theorem ownerDirect {q : Query} (one : q.1 = 0)
    (tag : w0 q % 256 = 4 ∨ w0 q % 4096 = 1280 ∨ w0 q % 4096 = 1536) :
    Direct q
~~~

Use offer for the first case. Otherwise the low byte is zero and
the next nibble is five or six respectively. Physical.word_zero
and reduction of 2^64 modulo 256 give the same low byte for the
full payload. In particular w0 q differs from three, so apply
classify_of in cls. Expand classifyWords. The first three tests
fail and tag zero succeeds. Both special words have different
residues modulo 4096. The remaining two possible kinds are
bgsOwnerRoot and bgsMerkle. Both have clsK equal to none.

This claim establishes only Direct. In particular permitted alone
does not provide a positive row equality, since its row clause
is conditional. A positive row must use the actual constructor's
position and class.
