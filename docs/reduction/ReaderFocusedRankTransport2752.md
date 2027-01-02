# Ring replies of the reached owner at the measured entry

Let src be an exact fitted source with hash equal to the measured reference.
Fix one actual reached paid receipt r and a seed for the posterior shift.
Assume the seed agrees with src.seed at locations of form seed, and the
shifted measured carry is the same paid HT0 result. Assume also that src
provides ActiveObservation for r.x.p and this exact result: an ordinary
observation at its supplied LocalSeek, with High and ExaminedRank for every
present rank. These hypotheses specify the alignment of the fitted source,
the shift seed and the source's census. They are separate from the upper
packet and endpoint compatibilities.

## The shifted oracle on owner packets

At any deep query, mask_deep_query shows the table quarter mask makes no
change. The deep query is in the bank and its low byte is 231. The coefficient
request has low byte 1 by request_low, so the reference extension and untouched
give exactly the same reply as posteriorOrdinary. Use labels_eq on the deep
packets and seed_congr on seed locations to get equality of the deep recursion,
hence deepZeros for the posterior shift equals ordinaryZeros for src. No claim
about equality of seed values used outside seed locations is needed.

For a canonical quarter packet packets p 0 j, packetRow puts both it and the
translated packet in the leaf block. Focus keeps the canonical coordinate.
phiShift_at_zero gives the posterior table's reply at the packet built with
deepZeros, now known to equal ordinaryZeros, and reference_on_row gives the
same reply as src.hash. Ordered.focusedQuarter identifies this reply with the
ordinary-source focused oracle at the canonical packet.

For a ring packet of the same place with row zero or degree below seven,
the ring packet's row and degree make it disjoint from every quarter packet
by ring_inj. The same-place ring classification places it in the leaf block.
Focus keeps it, phiShift_off_quarter fixes its coordinate, and reference_on_row
identifies the reply with src.hash, which is Ordered.focusedSame on this
packet. For each Ordered.dependency the merge and step cases are in this
middle class and the degree-seven quarter case is the canonical packet above.
This proves equality of the candidate and ordinary-source focused oracles
at every dependency of the ordinary source vector.

## Align the present ranks and transport their replies

At the source observation start, specialize the fit to the receipt's actual
key and hash using Receipt.At. activeObserved transports the ordinary
observation e to the physical-focused oracle at that same start. Extract
one actual snapshot from the same ReturnedOffer using snapshotOfReturned.
Apply mixedAlignment at the source start and at the measured focusedEntry.
The measured start has LocalSeek from focusedEntry_localSeek and the carried
value equality. For any measured physical observation e', both present
predicates equal the original actual snapshot's present predicate. In
particular every rank present in e' is present in e, where its ExaminedRank
certificate is available.

For such a rank, examinedVector equates the two label vectors on present
ranks of e (including present branch ranks by dependencyEq). Therefore the
dependency computed from the physical vector is the same query as the
dependency computed from the ordinary vector. The existing focusedRank
lemma gives equality of physical and ordinary focused replies at that query.
Compose with the shifted oracle equality above to obtain all the premises
of ownerExitOne_of_fitted_observed_offer. It concludes the exact paid owner
first exit at the measured entry for this receipt. This does not assume the
source observation's machine state is the same as focusedEntry, nor any
agreement on unseen words in the physical vector.
