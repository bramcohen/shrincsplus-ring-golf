# The zero witness at the actual caller return

In R3uIssue2752 the internal PaidMiss form uses the miss endpoint and the source words. Both can be derived at the actual return, without asking the record producer to prove the issue implication.

For a caller return at resultPC l with x10 = 0, use Refusal.Row.stopped_zero on lowerRow l. Its four ordinary steps have cut TargetStages.stop l and land at TargetStages.missPC l by cases. This distinction matters at HT0. The capped log label is 0x8cd8, whereas the earlier Attached.missPC .ht0 is 0x1450. Compose this prefix with the recorded prefix from the installed seek.

For a source state v after the leaf builder, define its triple entry at j, a as the natural number

    v[source j (3a)] + 2^64 · v[source j (3a+1)] + 2^128 · v[source j (3a+2)].

Require equality to the corresponding entry of the tagged Tri, for every live leaf j and a in {0,1,2}. Each word is a 64-bit value. Quotient by 2^(64·d) followed by reduction modulo 2^64 returns word d for d in {0,1,2}. Apply this to a = b/3 and d = b%3 for b < 9. This gives every Source.triple equation, with no statement about unused memory. Conversely equality to the tagged limbs gives back the natural number since the entry is below 131·2^121 < 2^192.

For the saved tree word, the leaf builder preserves 0xb2008 after LowerFrames.Leaf stores the tree register. Request.treeIndex identifies that register with the shifted packed position. OfferWire.shifted at (layerNumber l).castSucc gives the tree number. The paid address fixes this number by cases on l, regardless of all lower coordinates.

Thus a full restriction together with Request, valid count banks, target, actual built leaf state, tagged triples, First and a completed zero from that seek supplies recordedZero. This is the one-way projection used at all three rows. The call that produced the zero supplies its own hash, request and installation. No extension to a successful replacement run is assumed.
