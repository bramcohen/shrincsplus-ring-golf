# Supplying R2 from the two fitted subtrees

This records the specialization of R2Enlarged2752 and R2Payload2752 to the signer tree inputs. The reader needs only the old part of the fitted-tree proofs, even when the trees have enlarged capacities.

For M : RootModel Q V i assume M.T ≤ 2^20. Since allRepPairs is a set of pairs of slots, cardinality at most M.T² gives the 2^40 premise of reader_upper and reader_owner. There is no need to classify the pairs. For the concrete models the sum of the two slot counts is at most 89220 for Owner and at most 2·65536 for HT. These are the existing side_slots and slot_bound estimates with Fits.slots substituted.

For Owner, assume u ∈ {16,32,64} and for each side an Orders.Owner 9667 (profile u).tail proof of that side's oldShort after projecting the tape with eL or eR. Then

    Owner 722181 (profile u) M.rootOldShortSlot

holds. Use the old join part of RootModel.capEvents_owner in isolation. The first node of profile u is (7,9667). By label_mod_left and label_mod_right the root equality test on decoded labels agrees with equality of the low 7 bits, since 128 divides 2^120. The two old slot images have size 9667 and are disjoint. On successful child evaluations slot_spec supplies both old lengths and slot_entry identifies each of their first 9667 values with the decoded slot. Hence disc_length_eq_cntS turns the last root shortage into a shortage of the fixed join. Apply slot_join and Owner.node with the two given subtree bounds. This uses no enlarged shortage estimate. The two hypotheses are exactly Fits.base transported by side_base.

For HT use root_upper from the signer model with the Tracked proof of each child furnished by Fits.base. This yields Upper k M.rootOldShortSlot. No extra scan probability is required on either side.

Feed these proofs to reader_owner or reader_upper and then wireLists for the reader split or readerLists for the signer split. The remaining obligations for a concrete realization are its embedding of ports into nondraw queries and the pointwise execution claim. The bounds hold for every such embedding, without an independence hypothesis on the path through the tree.
