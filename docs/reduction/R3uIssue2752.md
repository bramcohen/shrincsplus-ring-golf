# R3u. Excluding a completed lower zero

This is the upper issue field of Uniform2752MaskFirstFacts for ReaderRowsLog2752 §3.2. Number the three paid trees by k = 0, 1, 2 so the judge layer is i = k + 1. Work on the capped image. The only claim about elapsed time is local first-exit agreement.

## What a zero must record

A zero in Step.row is witnessed by t, c, tag = some (a,t,c), and s.zero a t c v. The concrete definition in ReaderRowsLog2752 records **the full restriction** v = H restricted to J(a) of an actual completed zero call under hash H. Its examined map can be smaller. Keep the actual state, including all stale records. This distinction avoids having to construct an independent global sign reaching the same input under a different hash.

The abstract Paid structure alone cannot suffice. For example take success constantly false and zero constantly true. Both common and separate hold trivially. At an enabled tag the zero predicate then includes even every replacement on which the scan wins. Thus one needs the physical meaning of zero. No theorem for arbitrary Paid without a link to a run is intended.

## Reader calculation

Choose the model from the address and the tagged triples, independently of v. On a disabled tag use inactive and eliminate a zero by the impossible tag equality. On a live tag use wireLists with the reader split, its carry c and the R2 bound. Step.carry_active gives precisely c even if the row's parent was never reached in the actual sign. For z = (sp.equiv v).1 put r = M.rootOf z and

    f j = BitVec.ofFin ((sp.equiv v).2 (toSigner.symm j)).

Unflagged implies r.Good i and absence of M.ovfOf z. By construction wireLists.pairs enumerates the take of (data i.val).offers entries from r.order i, relabelled by toSigner.symm. Apply DirectRows.refusal to the take, with f as the answer function and fourteen refusals. If lost on the full order were true then failed_take gives true on this take, contradicting exhausted = false. Hence

    lost (strictHit c) (matchOffer c) f (r.order i) 14 = false.

The R2 permutation is necessary here. For the canonical split, decode_reindex and q_draw_reindex identify f at packed pairs with H at the actual judge packets. This uses the full restriction in the zero witness. The old-width enum and physical order may differ after the priced prefix.

## Deterministic charged traversal on the zero state

Fix that witness and its actual installed first seek w. The lower call supplies Request at entry o, allCounts, target c, zero initial PAD, the leaf frame, built leaves at v₀ and LogHeap.First l v₀ w, plus the actual prefix from w to the miss endpoint. The saved tree number and the nine source words per leaf are Source l I v₀ for the tagged inputs I. Split the three 129-bit entries into low and high 64-bit words and a one-bit flag. Only live leaves are read. The saved header and the choice of address determine the same packet header as the decoder. Use the actual hash H throughout.

Each nondraw atom of the model maps injectively to the corresponding block cell. Its tip or pair query is distinct from a judge packet. Therefore z supplies H at all atom queries, including adaptive second requests. Apply Upper.model_lists with Loaded, this read equation, Good and the no-overflow flag. It supplies a Catalog for H and a prefix of the ordered root pairs. ReadsRoot follows from the preserved header words and root_limbs, as in request_read. Catalog.start supplies a Predicts relation and Walk.initial for this order.

Use the installed instance of orderedAfter_of_predicts. Its initial configuration is blank with active frame cut l, an empty ledger and the leftmost tip requested. The proof tip_entry uses the cleared heads and descriptors and Source. It makes no assertion that earlier record storage is empty. The carried fields are preserved from o to w. The invariant for a remaining list xs includes this walk, the heap realization and links, the saved tree word and the remaining budget, initially potential l H₀ + 59·length xs. Predicts.ordered advances to the next root hit, with veto clear, the same target, correct packet and unchanged PAD. This is the charged lower traversal. The callback either returns one, skips, or consumes one of the fourteen refusals. On continuation it reduces the offer counter by one and supplies the invariant for the tail. The above lost = false excludes a final refusal and excludes an empty tail without a hit. With length bounded by the installed credit, Offers.ordered_win gives a finite successful prefix and End with x10 = 1. No common-request induction is needed for two distinct hashes here. The traversal and the alleged miss use the same hash and the same state.

The caller branches on x10. To compare endpoints under TargetStages.stop, follow the success branch through PathWindow.cut using the selected pair and the preserved request fields. Follow the alleged zero through the refusal branch to missPC. For prefixes of lengths m and n ending at endpoints, evaluate both at fuel m + n using Prefix.finish. The resulting states coincide. Their PCs are successPC and missPC, distinct by cases on l. This is impossible. In particular this comparison never equates the caller return PC itself with a stopping PC.

If a zero were instead defined by matching only its examined map, first replay its prefix under a hash extended by v on the block, retaining the old answers elsewhere. Agreement on its recorded reads, including the callback, suffices by Issue.replay. Start after the leaf builder so the triples remain fixed. R1's two-hash round argument is needed for comparisons with different installed states, not this same-state replay.

## Lean boundary

The first modules expose the deterministic implication from wireLists nonexhaustion to full-order success and construct UpperFacts for top, suffix and branch from a root model, the R2 estimates and the completed-zero traversal implication. Further machine modules discharge the traversal implication using the installed-state data above. The physical zero record and the fixed block embedding must be supplied by the concrete reader construction. In particular neither a universal termination assumption nor existence of a matching successful sign is a premise.
