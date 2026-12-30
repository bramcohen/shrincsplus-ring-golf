# Audit of R2OldWidth2752.md (worker 20)

Sources only. Note read at 88413de4d3 on bramcohen/astra-w20-oldwidth (the branch adds only this note to main 0bc29f3e1). Lean read at 29014e53fe (astra-w17-r2-indicators), the revision the note reviews. No build was run.

## 0. Verdict

The HT0 counterexample counts are correct and the example does what the note says: the row is unflagged while the priced stream needs a depth-two record at index 2430, which is the old cap there. So the implication "unflagged implies every requested nonroot index is below oldCap" is false. I found no Lean statement of that shape in the consumer files, which supports the 0 µG conclusion. The image hash and the six jump words in the note also check.

## 1. The counterexample counts

Source values: Uniform2752JoinTails.widths 0 is [898520, 10611, 2430, 1214, 448, 293, 129, 74, 64] and moduli 0 is [124, 512, 512, 128, 128, 32, 16, 16]. The enlarged HT0 limits are 11800 and 2540 (SignLogRowLimits2752 22; SignLogOrderExtra2752.extraHT is [(9,2540),(9,1214)]). So at depth two the old cap is 2430, the new cap is 2540, the tag modulus above it is 512, and the root modulus is 124. MATCHES the note's setup.

- Root square at width n = 124q + r with root-child value j at index j: the number of pairs with equal residue is r(q+1)² + (124 − r)q² = 124q² + r(2q+1). Checked by direct enumeration as well.
- n = 9720 = 124·78 + 48 gives 761952. n = 10611 = 124·85 + 71 gives 908041. The priced count is 898520. So 761952 < 898520 ≤ 908041. MATCHES.
- Depth two under each root child: left has zeros at indices 0 to 3 and at 2430, right is all zeros. Old square (first 2430 on each side): 4·2430 = 9720 hits, below 10611. Enlarged (2540 each side): 5·2540 = 12700, at least 11800. MATCHES.
- Each root tag occurs at most ⌈11800/124⌉ = 96 times per side, far below 257, so no overflow.
- The chain 64, 74, 129, 293, 448, 1214, 2540 has each term at most the square of the one before, so constant tags below depth two supply every cap.

Why the row is unflagged: each root child returns 11800 distinct values, which is at least oldCap 10611, so joinNode succeeds; the root old square on the first 10611 of each side has 908041 ≥ 898520 hits, so Good holds; no bucket exceeds 96. Why the demand crosses the old cap: with only the first 9720 root-child records per side the root has 761952 hits, so a further root-child record is needed, and every hit of the depth-one join beyond the 9720 of the old square uses index 2430 or more on one side at depth two.

The miniature example (old width 1, new width 2, left tags [1,0], right [0,0]) is also correct.

I did not check that the assigned answers are realisable by the installed packet functions (the note's consistency paragraph), nor Good's exact definition beyond the root count and duplicates.

## 2. The rejected implication is unused

The rejected statement is: ¬ flagged M z → every index requested at a nonroot node is below that node's oldCap.

- Pattern search at 29014e53fe over SignLogOrders2752, SignLogCap*, R2*, R3u*, SignLogUpper*, SignLogOwner*, SignLogInstalled* for a strict inequality with oldCap, oldWidth or oldChild on the right. The only hits are four length tests of the form length < oldCap in SignLogCapNondraw2752 (987, 1093, 1181, 1185), which are shortage events, not index bounds. No statement bounds a requested index by an old cap.
- SignLogCapDescendant2752 statements read: unchanged_evalPhys_length needs oldCap = newCap; unaryStep_descendant and joinNode_evalPhys_eq_some give oldCap ≤ length ≤ newCap and the stopped scan. MATCHES the table row.
- Consumers I had already read for AuditW17Batch2_2752 and AuditR2_2752 agree with the table: upper_sharp takes only Upper k E; flagged_bound uses old_transfer and ovf_transfer in the forward direction; readerLists_order is the priced prefix on the same root; wire_success passes false exhaustion on the priced prefix to the full order; LiveRow.completed and machineLive use Good, no raw overflow and the full stopped order; model_no_miss and installed_no_miss finish by the two exits.
- Names in the table located: rootOf_order_eq_stopped (SignLogCapNondraw2752 1481), good_no_twins (1456), joinNode_mod_one_no_oldShort (1029), unchanged_extraShort_empty (1182), joinNode_fixed_short (1214), joinNode_lazy_demand_decomp (SignLogCapDescendant2752 645), not_ovf_prefix_bucket_le (704), good_descendants (737), tracked_join (SignLogUpperRoot2752 17), parts_root (SignLogUpperNodes2752 77), root_lists (SignLogUpperRootLists2752 49), failed_take (SignLogRowLimits2752 49), fits_credit (SignLogCapMachine2752 25).

So the price statement holds on what I could check: the bound in Lean is on flagged, with the raw overflow and repeat allowances, and none of it depends on the old-square request bound. 0 µG. The note's warning stands: LiveRow.completed needs the full stopped order, so its premise must not be weakened to the first B offers without changing its caller.

Not every row of the two tables was checked name by name. Rows not opened: SignLogCapOrders, SignLogCapPriced, SignLogOwnerFits, Recode, Shape, SignLogUpperShape, SignLogCapMachine and SignLogCapOwnerMachine structures, SignLogInstalledUpper and Owner.

## 3. Image checks

From SignLogCode2752.lean at 29014e53fe I expanded 125 blocks of 64 words and the last 6 words, low word first, to 8006 little-endian words, 32024 bytes. SHA-256 is eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3. MATCHES the note and the hash printed in the file header.

- The word at 0x3bd0, 0x46e4, 0x51e8, 0x79f0, 0x81d4 and 0x8a38 (base 0x1000) is 0x22c0006f in all six places. It decodes as JAL x0 with offset +0x22c, an unconditional jump. MATCHES. I did not confirm that the six targets are the Miss labels.
- The same expansion confirms the words quoted in NonceRisk2752.md: 0x334000ef at 0x718c, 0x1e5000ef at 0x7244, 0x110010ef at 0x72fc, and 0x00f00393 at 0x1454. That closes the "image not checked" item of AuditNonceRisk_2752.md.

## 4. The traversal lemma and "From offers to issue"

These two sections are a paper proof of a machine invariant. I read them and found no step that contradicts the Lean I have seen, and the two instantiations (r = oldCap for Definition 2.1; actual evalPhys lengths for unflagged) are consistent with joinNode's definition. I did not verify them: they depend on the code at the listed PCs, the link invariant at slot + 28, and the menu slot layout. No Lean statement of the traversal lemma was located.

## Not checked

- Build, axiom report, time and memory.
- The traversal lemma, its proof and the owner menu base case.
- That the counterexample's answers are realisable through the installed packet functions.
- ShortLists Definition 2.1 itself and the claim that the old-square bound holds for it.
- Table rows listed at the end of section 2.
