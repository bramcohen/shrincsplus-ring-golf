# Audit of worker 17 notes, second batch

Sources only. Notes read at the commits primary gave, all on bramcohen/astra-w17-r2-indicators: R3uIssue2752.md (79b6251093), R3uReturn2752.md (6a83294608), R3uCut2752.md (ec51837343), R3uEntry2752.md (6450332b1e), R2Enlarged2752.md (be1fd80966), R2Models2752.md (c6e9e117e1), R2Payload2752.md (e1742cc02f). Lean read at the branch tip 29014e53fe. No build was run. A text scan of src/R3u*.lean and src/R2*.lean found no sorry, axiom, admit or native_decide. R9aOwner2752.md is in AuditR9aOwner_2752.md.

## 0. Verdict

All seven notes match the Lean statements. No mismatch found. The chain from the R2 bound to the three upper issue fields is closed in Lean down to one exported hypothesis, PaidVisits (R3uVisits2752 52), which has no instance on the branch. The endpoint cancellation in R3uCut is correct and is proved as cut_endpoint.

The chain, as stated in Lean:

PaidVisits C → RecordedZeros C (PaidVisits.records) → UpperFacts for top, suffix, branch (R3uFacts2752 recordedTop, recordedSuffix, recordedBranch), through taggedLive and machineLive (LiveRow), stepFacts (R3uStep2752), reader_upper and wireLists (R2).

## 1. R3uCut2752.md: the endpoint cancellation

R3uCut2752.cut_endpoint (34): from Prefix image h cut s w n, Prefix image h cut s u m and Endpoint image cut u, conclude Prefix image h cut w u (m − n). Same oracle h and same cut in all three. MATCHES the note.

Proof body read in full (38 to 47). It is the note's argument step for step:

- full.finish at budget m + n gives the observation (u, m).
- start m rewrites the same observation as n plus the run from w at budget m. Equating step counts gives n ≤ m.
- For any residual b, full b at budget b + m is rewritten as b + (m − n) + n and start (b + (m − n)) is applied. The state components agree, and the counts differ by n, which omega removes.

Nothing about the run after u is used, and no lower bound on runtime. The only place a true endpoint is needed is finish, as the note says.

recorded_cut (49): hypotheses are fullBlock block h, the paid address equality, Request LogCap.extra, allCounts, the carry at 0x18f0 equal to c, Builder h l o v qs, storesTri l v t, a Prefix from o to u under stop l, u.pc = resultPC l and x10 = 0. Conclusion recordedZero p l t c block. MATCHES the note's input list. The body uses extend_zero, Builder.cut, after_builder, begin_search (which supplies First), Builder.path, and cut_endpoint on the composite o → v → w against the extended path, with the miss PC as the endpoint. The First seek is produced inside the proof and is not an input. MATCHES "the first seek need not be present in that record".

Not confirmed from source: that Entry.req's retryExtra is definitionally LogCap.extra. recorded_of_visit passes entry.req where Request LogCap.extra is expected, which would fail to elaborate otherwise, but I did not build.

## 2. R3uReturn2752.md

- extend_zero (29): a Prefix to u with u.pc = resultPC l and x10 = 0 extends by exactly 4 steps to some z with z.pc = missPC l. MATCHES.
- missPC (SignLogSegments2752 58) is 0x142c, 0x143c, 0x8cd8 for ht2, ht1, ht0. The note's 0x8cd8 at HT0 MATCHES. I did not look up the older Attached.missPC value 0x1450.
- returnedZero (43) is the record listed in the note's last paragraph, with First and the prefix from the installed seek. recorded_of_return, ReturnedZeros and ReturnedZeros.records exist. This is the earlier form; R3uCut and R3uEntry replace it.
- Limb argument: R3uWords2752 has threeWords, limb_div, limb_mod, words_inverse (w b recovered as word b mod 3 of threeWords w (b / 3)), words_tagged, word_of_triple (for b < 9). R3uSource2752 has storesTri and tagged_source (Source l (taggedInputs ...) v from the address equality, Request, Leaf, Built and storesTri) and tree_at_row for the tree number. MATCHES. 131·2^121 < 2^192 is true.

## 3. R3uEntry2752.md

- Entry.zero_report (25): from Entry x d w l y u o, Launch x d w and (treeRun x.h u l).1.pc ≠ successPC l, a Prefix from o to some r under stop l with r.pc = resultPC l and x10 = 0. MATCHES.
- Body read. It uses entryProduct, MatchReport in both directions, PathWindow.cut on the selected pair, the bound j ≤ 684·depth + 682, allowance l ≤ CYCLE_LIMIT by cases, and TreePath.result to contradict the observed non-success. MATCHES the note.
- TaggedLeaf (44) records only a leaf frame, a Built state and storesTri. Entry.tagged_builder (47) reruns buildOne at the same request, equates the seed words at 16 and 24 and x11, and uses agreement for the nine words per live leaf. MATCHES.
- paidVisit (R3uVisits2752 35) is: Launch, Entry, fullBlock block x.h, the address equality with x.p, readTarget o = c, TaggedLeaf, and treeRun non-success. It contains no win implication, scan outcome, heap model or probability bound. MATCHES the last paragraph. The target is read from o, not from the stage parameter, which is the note's point about HT2.
- recorded_of_visit and PaidVisits.records are proved.

## 4. R3uIssue2752.md

- R3uOrder2752.wire_success (31): if the scan on wireLists is not exhausted then lost on the full r.order i with the wire answer and 14 refusals is false. MATCHES "Reader calculation".
- R3uBlock2752: paidCell, not_drawn, paidEmbedding (Atom ↪ split.N), fullBlock, block_atoms (z at an embedded atom equals h at the atom query), block_replies (h at the judge packet equals wireAnswer). MATCHES "each nondraw atom maps injectively to the corresponding block cell" and the use of the full restriction.
- R3uMiss2752: PaidMiss (37) keeps the actual place y, the installed states, Source, First, and a Prefix from w to a state at missPC. catalog_no_miss (46) and model_no_miss (62: Loaded, the read equation, Good, no overflow and lost = false exclude PaidMiss). MATCHES.
- R3uExit2752: distinct_exit (31) evaluates both prefixes at fuel n + m with Prefix.finish and gets successPC l = missPC l, refuted by cases on l. installed_no_miss (41). MATCHES "evaluate both at fuel m + n". Same hash and same state on both sides, as the note says.
- R3uHeader2752: paid_packet, paid_header, paid_read (ReadsRoot from Request, address equality and replies). MATCHES.
- R3uLive2752: sides_ready and model_ready (T ≤ 2^20 and Upper k rootOldShortSlot for the upper model, for any embedding of ports), machineLive (LiveRow from record : zero v → ∃ h, fullBlock v h ∧ PaidMiss). R3uStep2752: LiveRow, ofLists, stepFacts, with the disabled-tag branch using inactive. R3uRows2752: topFacts, suffixFacts, branchFacts. MATCHES "Lean boundary".
- The abstract counterexample (success constantly false, zero constantly true) is prose. It is consistent with the Lean: the issue field is only obtained through PaidVisits or RecordedZeros, never for an arbitrary Paid.
- The last prose paragraph (a zero defined by its examined map only, replay by Issue.replay) has no statement in these files. It is described as an alternative, not used.

## 5. R2Enlarged2752.md

Covered in AuditR2_2752.md section 4. flagged, tapeBad, fullCoupling and flagged_bound (R2Enlarged2752.lean) and upper_sharp, owner_sharp, reader_upper, reader_owner (R2Price2752.lean) MATCH the note. upper_sharp uses Fixed.cover with the other event False and then any_short_le and remainder_le, as stated. Arithmetic rechecked: the HT sum 255·1023/2^(e+10) + 2^-87 + 2^-79 + 2^-74 is below 2^-(e-8) for e = 41, 46, 52. Owner coefficients 1 + 2 + 4 + 32 = 39. 17/2^36 and 27/2^36 are below 39·1023/2^46. The slack 39/2^46 exceeds 2^-79 + 2^-111.

## 6. R2Models2752.md

- reader_pair_count (24): M.T ≤ 2^20 gives at most 2^40 repeat pairs. MATCHES.
- reader_owner_join (31): from the two side hypotheses Owner 9667 (profile u).tail on oldShort after eL, eR, conclude Owner 722181 (profile u) M.rootOldShortSlot. reader_owner_sides (73) gives pr flagged ≤ loss 0. MATCHES.
- HT: sides_ready (R3uLive2752 31) takes Fits for both children of an upper model and returns T ≤ 2^20 and Upper k. root_upper is at SignLogUpperRoot2752 47. MATCHES.
- 89220 ≤ 2^20 and 2·65536 ≤ 2^20 hold. slot_bound (65536) is at SignLogUpperTrees2752 101 and side_slots at SignLogOwnerShape2752 55; I did not read the 89220 figure in source.
- The note's remaining obligations, the embedding of ports and the pointwise execution claim, are what paidEmbedding and PaidVisits now carry for the upper rows. For the owner row I located no corresponding closure in these files.

## 7. R2Payload2752.md

R2Payload2752.lean: payloadWords_injective, toSigner (the note's e, as an Equiv.Perm Index), payload_reindex (payloadWords (toSigner.symm j) = payload j), q_draw_reindex (the displayed packet identity), decode_reindex (rfl), wireLists and wireLists_order (the pairs are the first offers of the root draws mapped by toSigner.symm). MATCHES. The statement is pointwise; short, bound and carry are kept, so no probability changes.

## Not checked

- Build, axiom report, time and memory.
- Proof bodies other than cut_endpoint, recorded_cut, Entry.zero_report, Entry.tagged_builder, machineLive, distinct_exit and recorded_of_visit.
- entryProduct, PathWindow.cut, TreePath.result, buildOne, agreement, after_builder, begin_search, Upper.model_lists, orderedAfter_of_predicts and Offers.ordered_win: used as cited, not audited.
- R3uStep2752 beyond its statements; UpperFacts and the Step structure.
- Whether a PaidVisits instance can be built from the reader's Calls; none is on the branch.
- R2Packets2752 (lean and md), R2Lists2752 bodies, and the revised R2Indicators2752.md text after 56cf52d86 beyond its diff.
