# From a physically reached signature to the shifted paid success test

Fix a measured snapshot, an exact fitted source and a reached signing call
`src.Reached D trial m sig`. Assume the reference hash, fixed direct gate,
upper packet table, selected upper endpoint and deep seed compatibilities of
the preceding notes. Assume the source's `ReachedObservation D` contract.

The paid trace construction supplies an actual receipt for this call at the
exact key `issuedKey trial m sig`. The HT3 and lower paid cascade uses that
receipt to obtain upper clearance and the exact HT0 carry at the place of the
call. Retain the exact key in the cascade's result. The proof already has that
key from `producePaid`, so this requires no extra claim about a key that only
matches the two decoded receipt fields.

Use the same receipt, its trace, `PaidKept` proof and the reached call's
activity to apply `ReachedObservation D` at the exact key. This yields the
ordinary owner observation at the receipt's actual HT0 result. Move the
shifted carry equality to the receipt place using `Receipt.At.place`.
Apply `ownerExitOne_of_active_observation` with the receipt's own returned
offer, key and hash equalities and the seed compatibility. Move the conclusion
back to the trial place. Together with upper clearance it gives the two
conjuncts of `mem_keep_decisions_iff` for the shifted paid base.

Thus each reached signature supplies a place retained by the actual shifted
paid decisions, under the stated source compatibilities. This is the forward
implication only. A retained place does not by itself exhibit a physically
reached signature for a particular message. The source construction must still
supply the reference, packet, endpoint and observation compatibilities.
