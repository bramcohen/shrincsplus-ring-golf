# Requirements for a 2,752 sign image

Status, 25 December: a list compiled by a second reader, reading only; nothing built or run. No sign
image for the candidate exists on main. Each row is something a design must supply or satisfy because
a statement on main consumes it. The page proposes no design. In the last column, *supplied* means a
declaration on main proves it for a concrete image, *conditional* means it is proved from other rows,
and *none* means it is only a hypothesis. Lean names are written without module qualification; line
numbers are as read at the time. Linked from [CHECKLIST.md](CHECKLIST.md).


## A. Code

| Id | Requirement | Where stated | Consumer | Supplied on main |
|---|---|---|---|---|
| A1 | The digest gate: 19 words testing the four HASH words at 4160, constants in x18 to x23 (17 setup words), then two branch words for the mark | checklist line of PR 167 (the actual code match, mark computation and signing history filter remain open) | CodeAt hypotheses of Alias29DigestGateSteps and Alias29DigestGateDispatch | routine proved; placement in an image: none |
| A2 | Mark computation into x24 from the packet | SignerSpec.compute, mark_spec (Uniform2752ImageAbstract2 31-34), listed there as a gap | gap_of_spec | none |
| A3 | History scan over stored failures equal to Digest.blocked | SignerSpec.scan, scan_spec (36-37), gap | gap_of_spec; Digest.select | none |
| A4 | From the loop head the machine reaches the issue pc with the selected place or the skip pc | SignerSpec.run, run_eq (40-44) | gap_of_spec | none |
| A5 | Draw divider: 26 words, code, reciprocal and modulus in place | checklist line of PR 170 (loading the constants, screening the result and matching the candidate image remain separate) | CodeAt and register hypotheses of DrawArithmetic | routine proved; constants and placement: none |
| A6 | Rank decoder: 45 setup words plus the 28-word digit caller; layer in x23, quotient in x29, remainder in x6:x5 | checklist lines of PRs 166 and 172 (executing the gate and matching the candidate image remain open; invalid-rank paths open) | SplitDecoderDraw.InputWords and CodeAt; RankFront.Loaded | proved for the verification layout only (see C7) |
| A7 | Every visit block issues exactly the queries of the abstract visit within the priced budgets | CandidateImage.bodies (Uniform2752ImageAbstract 62-70) | Counter.BodiesT; the trace bridge of Uniform2752TraceImage | none |
| A8 | Setup reaches the first visit with counters zeroed, outside the key event | CandidateImage.head (57-61) | Counter.Prefix | none |
| A9 | The start-table routine builds the count tables for sums 434 and 397 and one digit of width 42 at the top layer (the constant 396 becomes 397) | checklist 244 (sign image change); Uniform2752SignerTables header (Alias29StartTables 11, 21 and Alias29StartMarks 31 hard-code 43, 396 and 54, 435) | DpInMem, dpCall; Uniform2752StartCounts side conditions at (43, 397) and (54, 434) | counts and side conditions proved; the image change: none |
| A10 | The tree search program (ms_search) for trees that are not perfect heaps | Uniform2752Tab1 header: about 45 program-side lemmas consume TabOK.tip0 at most 512 or the heap shape (Alias29SrBatch*, SrCall, SrChain, SrLazy*, SrMore, SrRead, SrUse, SrWalk, SrTop*, SrTabs, SrShared, SrContext, SrAll) | TabOK, Tab.Nd, Fits, MsSpec3, msT | none for the candidate trees; all are proved for the 2,754 shape only |

## B. Tables and data

| Id | Requirement | Where stated | Consumer | Supplied on main |
|---|---|---|---|---|
| B1 | Per-layer rows: sums 435, 396, 434, 397; carries 54398, 55563, 55713, 55304; widths 54, 43, 54 and 43 with first width 42 at the top layer; word counts and offers from the census rows | Uniform2752SignerTables header and 50-74 | judgeAll, unrankWots2752, Draw.decode | defined and tied to the census (htV_eq_newV 76, carryT_eq_newCT 90, nHtx_card 99); the older definitions that still carry 435, 396, 435, 396, the old carries, uniform width and the old offer 1,064,219 are listed in that header and are not changed |
| B2 | Root offers per layer: 722,181, 898,520, 1,090,041, 1,328,199 | checklist 244; Uniform2752SignerShapes (mTop2752) and Uniform2752SignerTree.signerTree_offers | OffersCount in Uniform2752Loop2752 | supplied as shapes (no hypothesis); not as program tables |
| B3 | Tree shapes: trees 0 and 2 with nine join levels and tips of 8; tree 1 with ten, tips 9 then 3 and a short branch; 1,023, 1,983, 1,023 nodes | Uniform2752SignerTree header (capsLeft, capsPath_one_short, heights) | TreeCost2752 (ht0, ht1, ht2); Uniform2752Tab1.TrTable | shapes supplied; a table for them: none (see C1, C2) |
| B4 | Child list capacity at least the join width at every node | checklist 244 (holds at 1 of 24 places of the old profiles); docs/LowerTreePrices2752.md (both input lists of the advertised length available at each join) | calls_le, lower_limit, weighted_lower (TreePriceLower 81, 91) | none: needs new profiles |
| B5 | Match bits per node | Uniform2752SignerTree header (bitsOf is a chosen stand-in, not derived); Uniform2752Layout notes (in tree 1 one heap depth spans two width layers, so one value per depth is a model) | Tr.join; bucketBytes; Alias29.Cycles.bits | none |
| B6 | Rank decoder data: four 32-byte locators, four 352-byte descriptor streams, the suffix bank (85,248 bytes) | RankFrontData 17-63 | RankFront.Loaded (66-68) | supplied for the verification loader (RankFrontLayout); for a sign image: none |
| B7 | Digest constants: divisors, the bounds 12896, 16773, 33546, the cutoff 5713 x 75723, the radix 75723 | Alias29DigestGateInit; Uniform2752DigestLayout 20-28 | Digest.good, Digest.pick | supplied by the setup routine A1 once placed |
| B8 | The four visit rows at the selected place (address embeddings, policies, shortage ceilings) | SignerSpec.v (51) | FreshRetry.Visit; exit_fails | none |

## C. Memory regions

| Id | Requirement | Where stated | Consumer | Supplied on main |
|---|---|---|---|---|
| C1 | Entries for the three trees: 4,481,184, 4,801,536, 4,752,768 bytes | Uniform2752SignerTree (entryBytes_zero, _one, _two) | TabOK.eb and sep; Layout.sum_room_le; Tab1.TrTable | CONFLICT K1: the region on main is 0x190000 to 0x58c000 = 4,177,920 bytes; no_table_zero, _one, _two prove no table exists there |
| C2 | Node states and heap inputs for tree 1: indices to 1983 and 992 tips, against 1024 nodes (MS_STATE 32768) and hp + 128 x tip0 at most 0x110000 | Uniform2752Layout notes (heapNeed 65536, 126976, 65536); Uniform2752Tab1 header | TabOK.tip0, TabOK.hp, sa j = 0x110000 + 32 j | none; CONFLICT K2 with the perfect-heap model |
| C3 | Buckets: need A + 16 c 2^x per tree in 8,499,200 bytes; largest x that fits is 10 | Uniform2752Layout (bucket theorems) | TabOK.lb, ub, bt | arithmetic supplied with x as a parameter; the value of x: none |
| C4 | Per-level limits: room at most 6144 from depth 2 (MS_HL, MS_MARK), cap at most 11264 (MS_ES, MS_HN), at most 22528 pointers (MS_SA, MS_SB) | Uniform2752Layout regions; checklist 244 (depth 1 at most 10,988; deeper at most 2,482 against 3,072) | Lim.kid, Lim.cap, sort_geo in Alias29SrCall 96 | holds for profiles equal to the join widths by the checklist's reading; not a theorem for an image |
| C5 | The 640 bytes of TabOK.tb outside 0x110000 to 0xdd3000 | Uniform2752Layout regions (its place is not fixed on main) | TabOK.tb | none |
| C6 | Leaf cache 0xde0000 to 0xfcfb00 (2,030,336 bytes) and top zone 0xfcfb00 to 2^24 (197,888 bytes: stack frame, meta, image data) | Uniform2752Layout regions | as on main | unchanged from the 2,754 image |
| C7 | Rank decoder addresses: control table at 0xfeb300, bank at 0xfeb900 through 2^24, output at 0x4000 | RankFrontData 17-19, 60-63; RankFrontCode 22, 26 | RankFront.Loaded; SplitDecoderRows.separated | supplied for the verification image. CONFLICT K3 if the same decoder is used in the sign image: the data lies inside the top zone of C6, which is sized for other contents |
| C8 | HASH buffer at 4160; message words at 48, 56, 64, 72; key offset 0 | Alias29DigestGateSteps 39; Uniform2752LoadedOfImage header (message offset 48, layout valid for the sign image, sign image small, key offset 0) | Loop.Loaded; loaded_of_layout | conditional on those four facts about the submission |
| C9 | Total: 0x110000 plus the needs plus 640 plus leaf cache plus top zone | Uniform2752Layout.totalNeed (a sum, not a fit) | the 2^24 bytes of memory | not shown to fit |

## D. Loop and judge

| Id | Requirement | Where stated | Consumer | Supplied on main |
|---|---|---|---|---|
| D1 | The layer search runs the judge judgeAll (Screened rule, 2,752 rows) | checklist 166 and 244 (the loop on main still runs the old judge) | fullUP2752 in Uniform2752Loop2752; decoderLink, rankLink in Uniform2752SearchJudge | judge defined and tied to the census with no hypothesis; the 2,752 loop instance runs it by definition (`fullUP2752_judge`, added after this read); a program image running that loop: none |
| D2 | The decoder's acceptance (Draw.accept with the Screened test) equals judgeAll | by reading; both equal membership in selectedDraws (Draw.selected_iff; judgeAll_ok_iff with mem_selectedDraws_iff) | any proof that uses the RV64 decoder for the loop judge | supplied (`accept_strict_eq_ok` in `Uniform2752DrawJudge`, added after this read) |
| D3 | Skip budget: the loop ends at the 14th refusal | Uniform2752Loop2752 (skipBudget: SKIP_K + 1 = 14) | LoopModel.miss_le (the 14 in its last term) | supplied |
| D4 | Independent draws: the answers to the offers of one scan are fresh | Uniform2752SearchLink 37-48 (LoopModel; its field fresh is a placeholder and miss_le is the real field); checklist 166 (no probability-over-oracle definition for this loop) | search_link; OracleLemma and AttemptUnion in Loop2752; the experiment of IssuedOfferMoment | none |
| D5 | Visit exit with a stage means that row's scan was short or stopped | SignerSpec.exit_fails (54-55), retry_exit (58), gaps | the fresh-visit average | none |
| D6 | Reads of a visit outside the message family lie in footQ or okQ; message-family reads only at salts already revealed | CandidateImage.fail_reads, ok_reads, window (Uniform2752ImageAbstract 78-102) | RunReach; VisitReads (Signing.reads) | none |
| D7 | The key event reads no message query and lies in the base | CandidateImage.key_sep, key_in_base (104-106) | Signing.sep; Gate.inBase | none |
| D8 | The statistical frame for one message: domain, pool_in, covers, access, ready, keep, moves, and rates at 1 - 1/120000 and 1/10^10 | Signing (SignRetryPrefix2752 53-70); checklist line of PR 171 (the concrete signer still needs to meet the read, refresh, rate and execution assumptions) | Signing.joint; RetryH.tail | none; covers and reads are conditional on a CandidateImage |
| D9 | The averaged fresh-visit rate at the ceiling of the history length | Avg2.FreshVisitAvg in Uniform2752FreshVisitAvg2 | gives_up_joint_of_image | none; an earlier read found the pointwise form unsatisfiable for visits that read the key |
| D10 | Counters: fuel and slots positive, slots below 2^64, fuel at most 2^64; fuel 2^25 and 26 slots | CandidateImage (49-53); RetryH.tail | stream_index; Signing.joint | arithmetic only |

## E. Costs

| Id | Requirement | Where stated | Consumer | Supplied on main |
|---|---|---|---|---|
| E1 | Cycle and compression plan with room: plan.cycles fuel slots below CYCLE_LIMIT, reserve of four cycles | CandidateImage.plan, reserve, room (44-56); SignerSpec.finish_le, checked25, checked26 (60-64), the cost plan Checked listed as a gap | SignLoop.Checked; reference_limits | none. By an earlier read, with CYCLE_LIMIT 2^36 and 2^25 attempts the room is about 2^11 cycles per scan |
| E2 | Lower-tree calls: 236,675 in the moment for one traversal of each tree, 297,750 always | docs/LowerTreePrices2752.md; checklist line of PR 168 (the signing image still needs to supply the lists, justify the split and pay extra compression blocks) | weighted_lower hypotheses: raw draws of range at least 2^119, a product split e, a prefix weight stable under replacement of later tapes, demands within the root widths | price supplied on those hypotheses; the hypotheses: none |
| E3 | Search cost rows for the candidate trees: C + 384 x 2^x, C + 720 x 2^x, C + 384 x 2^x against the old 78,818,400, 96,467,182, 94,139,314 | Uniform2752Layout (auxNew) | Alias29.Cycles.aux, tables | formula supplied with x a parameter; no bound for an image |
| E4 | Strict offer scans: one block per draw at the four multipliers | docs/CountScreen2752.md; checklist line of PR 169 (the sampling law, reward comparison and charge bounds still need to be shown for the signer) | IssuedOfferStrict.strict_bound (Valid, the experiment over a tape) | conditional on D4 |
| E5 | Decoder cycles: at most 11,928, 10,968, 11,903, 10,993 per layer; divider 31 to 38; gate 37 plus 17 | checklist lines of PRs 167, 170, 172 | Segment allowances | supplied for the routines |
| E6 | Signing failure budget: separate key and signing cost bounds | SignRetryEvidence2752.averageOfRuns | AverageEvidence | none |

## Conflicts between requirements

- **K1** (B4, E2 against C1). The call price assumes full lists at every join. Those lists need 4.48, 4.80 and 4.75 MB of entries; the entries region is 4.18 MB. The price cannot be quoted for a signer inside the present region.
- **K2** (B3 against A10, C2). Tree 1 is not a perfect heap (1,983 indices, tips at two depths); the table model and about 45 program lemmas require one, and the node-state and heap-input windows hold 1,024 nodes.
- **K3** (A6, B6, C7 against C6). The rank decoder is proved at absolute addresses of a verification image; in a sign image its 85,248 bytes fall in the top zone.
- **K4** (A9, B1 against the definitions listed in the Uniform2752SignerTables header). The loop's older definitions still carry sums 435 and 396 at layers 2 and 3, the old carries, uniform width and the old offer at one layer; D1 needs the rows of B1.
- **K5** (D1 against the image statements on main). Resolved for the loop itself after this read: the 2,752 loop instance runs judgeAll. Every statement on main that says a program image runs a loop still uses the old judge or none.
- **K6** (B5 against C3, E3). Match bits are keyed by heap depth in the bucket and cost formulas; in tree 1 one depth spans two width layers, so a single parameter per depth does not describe it.
- **K7** (D8 against D9). Signing asks one retry constant 1/10^10 on every slot; the available rate is an average at a ceiling that grows with the history. The constant form follows at 26 slots by arithmetic, not by a stated lemma.
Not requirements of the sign image and left out: keygen (the HT3 root price of PR 173) and the verifier.

Added after this read, from a refereed paper note: the attempt counter in oracle queries is 0 on main, so D4 must be read per position, and leaf reads shared between retry stages must lie in the base set of D7 for the give-up conditions to be satisfiable (see the checklist's paragraph on the loop).

## Order of decisions

Added 25 December by the same reader, reading only. Each of the 43 rows appears once, under what still has to happen to it. No design is proposed; a choice is named only by what has to be decided.


### 1. Rows that need no layout decision (14)

| Row | What it is | State |
|---|---|---|
| B1 | per-layer rows | on main, tied to the census |
| B2 | root offers | on main as shapes |
| B3 | tree shapes | on main (Uniform2752SignerTree) |
| B7 | digest constants | fixed by Uniform2752DigestLayout 20-28 |
| C4 | per-level limits at capacities equal to the join widths | arithmetic on the shapes; stated in the checklist, not yet a theorem |
| D1 | the loop runs judgeAll | on main (fullUP2752_judge) |
| D2 | decoder acceptance equals judgeAll | on main (accept_strict_eq_ok) |
| D3 | skip budget 14 | on main |
| D4 | independent draws | paper argument on the loop definition; no layout enters |
| D9 | averaged fresh-visit rate | a statement about the visit's reads and the hash, no layout |
| D10 | counters | arithmetic |
| E2 | lower-tree call price | proved on its hypotheses; its use is limited by choice P and choice R below |
| E4 | strict offer scans | conditional on D4 only |
| E5 | routine cycle counts | on main |

### 2. Rows fixed by one choice (13)

- **Choice P**, the capacity of each child list (profiles). Determines: B4. Then feeds R (entry bytes are 24 times the room of every node) and X. Hypotheses: Lim.kid, Lim.cap; calls_le, lower_limit, weighted_lower (lists of the advertised length). Would change: Alias29.Cycles.profiles and mCap (Alias29SrContext 17); cap i 0 at most 11264 inside Cycles.memoryOK (Alias29Cycles 28). Constraint from main: capacity at least width at all 24 places.
- **Choice R**, the size and place of the entries region and of what is packed after it. Determines: C1, C5, C6, C9. Hypotheses: TabOK.eb (Alias29SrShared 113: 0x190000 at most eb and eb + 24 room at most srEntHi), TabOK.tb (111), Layout.sum_room_le, Tab1.TrTable lo hi. Would change: MS_ENT 0x190000, MS_SB and MS_ENT_END 0x58c000, MS_TAB 0x5b8000, MS_TAB_END 0xdd3000 (Alias29SrSpec 37-47); srEntHi, srTabLo, srTabHi (Alias29SrShared 35-38); the bounds e0, e1, l0 in Alias29SrTabs 53-55 and 68; Cycles.memoryOK (Alias29Cycles 27: the literals 0x58c000 - 0x190000 and 0xdd3000 - 0x5b8000); sort_geo (Alias29SrCall 96: MS_SB = srEntHi and MS_SB + 8 x 22528 = srTabLo, which ties the second sort array to the end of the entries) with the rfl facts at 98-100 and 115-117. Constraint from main: every table of the 2,754 image places its entries from 0x190000 and is proved to fit the region alone (`msT_ok`, `Cycles.tables`), each search owning the whole work window 0x110000 to 0xdd3000 and leaving its result outside it, so the region has to hold the largest candidate tree, 4,801,536 bytes for tree 1, and not the total of 14,035,488. This one-at-a-time use is a property of the table data (all seven tables start their entries at the same address, by decoding the table words) and of the top-tree search specification (`MsSpec3`); it is not a named theorem. The same holds for buckets (the top tree's buckets fill the bucket region exactly), node states (0x110000 + 32 j for every table) and heap inputs (placed by the caller; the page's C2 should also count what the caller keeps below 0x110000 between searches).
- **Choice T**, the table model for a tree that is not a perfect heap. Determines: A10, C2. Hypotheses: Tab and Tab.Nd (Alias29SrShared 66-78, 85), TabOK.tip0 (108: at most 512), TabOK.hp (112: hp + 128 tip0 at most 0x110000), TabOK.sep (120: indices below 2 tip0), Fits, MsSpec3 (Alias29SrContext 164: heap + 128 tip0 at most MS_STATE). Would change: msT (Alias29SrTabs 90-102: eb, lb, ub computed from i.log2 as the depth), msT_ok (253), MS_STATE and its 1024 nodes (Alias29SrSpec 25), and the lemmas listed in the Uniform2752Tab1 header. Uniform2752Tab1.NodeTable and TrTable are the predicate on main that does not assume the heap. Constraint from main: 1,983 indices and 992 tips for tree 1.
- **Choice X**, the match bits of each node. Determines: B5, C3, E3. Hypotheses: TabOK.bt (Alias29SrShared 115: at most 20, equal for siblings, mask word 2^bt - 1), TabOK.lb and ub (117-118: bucket intervals from srTabLo), Tr.join's bit field. Would change: Alias29.Cycles.bits (Alias29Cycles 12) and mBit (Alias29SrContext 16), msT.bt (Alias29SrTabs 98: by depth), Cycles.aux and tables (Alias29Cycles 47, 55); on the candidate side the parameter x of btWith, bucketBytes and auxNew in Uniform2752Layout. Constraints from main: x at most 10 in the present bucket region for all three trees; in tree 1 one heap depth spans two width layers. Depends on T (bits are keyed by depth in the present model) and on R if the bucket region moves.
- **Choice D**, where the rank decoder's data and output go in a sign image. Determines: A6, B6, C7. Hypotheses: RankFront.Loaded (RankFrontData 66-68), SplitDecoderRows.separated, SplitDecoderDraw.InputWords. Would change: start 0xfeb300, bank 0xfeb900, output 0x4000 (RankFrontData 17-19), the identity start + length = MEMORY_BYTES (60-63), the two immediates inside the code words (RankFrontCode 22 and 26: li x19, 0xfeb300 and li x20, 0x4000), and RankFrontLayout, which derives the pointers from the verification loader. Constraint from main: 85,248 bytes of data and 21 or 22 output words; the top zone of the sign layout is 197,888 bytes with other contents. Independent of P, R, T, X unless the top zone is resized under R.
Order among the choices, from the dependencies above: P before R; T before X; R before X only if the bucket region moves; D last or in parallel.

### 3. Rows only an image can supply (16)

- A1, A5: placing the gate and the divider, with their constants, at a pc of the image (the routines are proved).
- A2, A3, A4: mark computation, history scan, the run from the loop head (SignerSpec fields).
- A7, A8: visit blocks and the setup (CandidateImage.bodies, head).
- A9: the start-table routine with 397 and the width-42 digit.
- B8: the four visit rows at a place (SignerSpec.v).
- C8: the four loader facts for Loaded (message offset 48, valid layout, small image, key offset 0) and the HASH buffer.
- D5, D6, D7: exit means a short or stopped scan; the reads of a visit; the key event's reads.
- D8: the Signing frame, from D6, D7 and the rates.
- E1: the cycle and compression plan with room under CYCLE_LIMIT.
- E6: the key and signing cost bounds for the failure budget.
These depend on all five choices only through the program text; none of them can be discharged by a statement about shapes.

### 4. Conflicts against choices

K1 is resolved or kept by P and R together. K2 by T. K3 by D. K6 by X after T. K4 and K5 need no layout choice (K5 is closed on main for the 2,752 loop instance). K7 needs one arithmetic lemma.
Count check: 14 + 13 + 16 = 43; choice rows B4; C1, C5, C6, C9; A10, C2; B5, C3, E3; A6, B6, C7.

Added to Choice X from a later read: the match rule itself differs between the lines. The 2,754 search compares the low b bits (`Sr.agree`, `Alias29SrSpec` 91; `agree_eq` in `Alias29ColumnModelScan` ties it to the cost model), while the 2,752 certificates are stated for residues modulo 124, 78, 90 (the three root joins), 131, 120 and 17. A 2,752 search has to compare the residue label: the computation and its machine cost are proved (`JoinLabelWords.compute_val`, `JoinLabelSteps.Registers.run`: six instructions, 15 cycles, operands preloaded) and unused. Rounding a root modulus up to 128 puts the expected pair count below the threshold; rounding down to 64 clears it with room but about doubles the root's pairs and has no certificate.

### 5. A row the list above lacks

The joint search of the three lower trees has no specification on main. `MsSpec3` has the top tree (table 3, the one without offers) as a hypothesis, and it is what both images' search engines are proved against. For the three lower tables the program enters the joint search by another entry point; a comment in `Alias29SrContext` (159-160) refers to `MsUSpec` and `MsUFSpec` for it, and neither name is declared anywhere under `src` on public main. So no theorem on main says what a lower-tree search leaves in memory, or that two in succession preserve anything. That was the state when this was read. Both specifications existed, with proofs for the 2,754 image, in modules that had been written but never published; they are now on main: `MsUSpec` and `MsUFSpec` in [Alias29JointContract.lean](../src/Alias29JointContract.lean), proved as `msU` in [Alias29JointTree.lean](../src/Alias29JointTree.lean) and `msUF` in [Alias29JointFts.lean](../src/Alias29JointFts.lean), with the image assembly itself in [Alias29Images.lean](../src/Alias29Images.lean). What remains for a 2,752 image is reading their hypotheses for the ones that fix the old table shapes. A first read found that they also fix the old judge: `MsUSpec`, `MsUFSpec`, the two offer specifications, the rest specification and the try specification all state the loop with `accU (skipOK ..)`, where the loop definitions take the judge as a parameter. Only `restUP_eq` (`Alias29JointLast` 198) is judge-generic. The usable lists of the second phase are free in-range index lists in these contracts; that the program's lists are the once-occurring entries is stated only in the loop definition. This belongs under A10 and is needed by a 2,752 image whatever table model is chosen.

### 6. The lower-tree search contract, read against a 2,752 image

Added 25 December after the joint-search modules were published, by the same reader, reading only.

**What a caller provides and gets** (from `MsUSpec`, [Alias29JointContract.lean](../src/Alias29JointContract.lean); `msU` has no consumer on main, so the caller's side is not specified anywhere). At the search entry: the table address, the heap and the tree number in three registers; 192 bytes of stack; the 640 bytes of table words; a control block at 0x4900 with header, tree, carry, metadata row address, the offer count and the refusal count; the metadata row of the layer above and its count table in memory (at 0x10000 or 0x28000); the heap aligned to 32, at least 0x5000, with heap + 128 x tips at most 0x110000, holding the two inputs of every nonce node. It gets either a found pair at the heap and the digits of the accepted word in memory, or a failure flag. Unchanged: registers outside the caller-clobbered set, and all memory outside the hash buffer, the digits, the control block, the heap inputs, the work window and the stack frame.

**An addition to C2.** Between the three searches the region below 0x110000 holds the control block, the heap inputs, the two count tables (read by every search, written by none), the scratch at 0x50040 to 0x53380 and the 412 leaves from 0x53380. For candidate tree 1 the heap inputs alone are 126,976 bytes; started at 0x5000 they would run to 0x24000, across the count table at 0x10000. So the heap address needs 128 x tips contiguous bytes in 0x5000 to 0x110000 disjoint from the count tables, the scratch and the leaves.

**Hypotheses that would have to be restated for the 2,752 trees.** In the statement of `MsUSpec`: the 2,754 shapes and heights; the tip count in three places (heap bound, range of nonce nodes, frame), which is the perfect heap with a deep band; the level of a node read from the binary logarithm of its index; the old window constants; the 560 table words; the old offer counts (1,064,219 at tree 1 against 1,090,041) in the control block and the cost; three literal cycle counts; the old metadata rows and count tables (sums 435, 396 and a uniform width); the old carry rule; the old decoder. In its proof: `msT_ok` for the seven old tables, giving every `TabOK` field including tips at most 512; root cap at most 11,264; two bounds on the offer count by evaluation on the old shapes. `U2Spec` is as general as `TabOK` is: the shape enters only through the table and `Fits`, so it holds for any table model satisfying `TabOK`, and is closed to tree 1 for the same reason as the rest. Further consumers of the heap shape, to add to the list in the `Uniform2752Tab1` header: `Alias29JointTree` 52, 71, 78; `Alias29JointFts` 41, 60, 67; `Alias29JointOffer` `U2Spec`, `U1Spec`, `OneSpec`; `Alias29JointLoopSpec` 33, 36-37, 45-46, 80. These use the numeric bound or the index range, not the logarithm, except the level function in the two contract statements.

**The judge.** Every program-side statement from `OneSpec` up to `MsUSpec` states the old judge, with the code that performs the test. The model side is ready for another judge. One point matters for the restatement: the old judge has the form "decode, then test the word" with a fixed decoder, and the 2,752 judge at layers 2 and 3 uses its own decoder, so it is not the old form with a different word test.

**Rows A1 to A10 against the routines of the 2,754 sign image** ([Alias29Images.lean](../src/Alias29Images.lean); by label name and by the specifications that cite the label, not by disassembly; image 54,248 bytes).

| Row | Routines it would be adapted from |
|---|---|
| A1 digest gate | `check_hmsg`, `decode_hmsg_fields` and their boxes |
| A2 mark, A3 history scan, A4 loop head | the hot block (`hot_entry` to `hot_live`) and `salt_tail`; which label does which is not settled by name |
| A5 draw divider | `u_word` in the joint loop, with `divmod_128_64` and `muladd_limbs32` |
| A6 rank decoder | `unrank_wots`, `unrank_half` |
| A7 visit blocks | `ht_sign`, `hs_path`, `hs_pad`, `hs_again`, `hs_pre0`, `ht_open3`, `bgs_sign`, the ring labels, `pack_sig` |
| A8 setup | `sg_start` |
| A9 start tables | `build_dp0_only` |
| A10 tree search | `ms_go`, `ms_search` and its blocks; for the joint search `u1_offers`, `u_stop`, `u_offer`, `u_word`, `u_hit`, `u2_root` |

With the contracts on main, the one-at-a-time use of the tables rests on a theorem for the lower trees as well. Still missing is any statement about the caller: two searches in succession.

### 7. The 2,754 sign image as a whole: what is proved and what is assumed

Read from the sources by a second reader; no proof bodies were checked.

**Top statement.** `Startup.run` ([Alias29SignPhysical.lean](../src/Alias29SignPhysical.lean) 29) gives the output, compression count and cycle bound of the whole sign run from one hypothesis, `Links` ([Alias29SignExec.lean](../src/Alias29SignExec.lean) 27), which has three fields. Nothing on main applies `Startup.run`.

| Field of `Links` | What it covers | Status |
| --- | --- | --- |
| `tree` | the top tree build including its search | proved from a proved search contract (`engines`, `sharedPhysical`, `RetainFull.physical`) |
| `attempts` | one whole attempt: hot block, `hs_pre0`, the ring, `ht_sign`, `pack_sig` | not supplied by any declaration |
| `guard` | the loop invariant at the start | hypothesis |

**Inside one attempt.** The only route to `attempts` is `Contracts.implements`, and `Contracts` has three fields: `first` (the ring), `second` (all of `ht_sign` to its return, for all three lower trees, as one hypothesis), `last` (`PackOk`, the packing routine). No `Contracts` value is constructed.

- `first`: the ring chain is proved end to end given the layer-0 search contract and `Ring.Conditions` (`Ring.remainingWith`, [Alias29RingBridge.lean](../src/Alias29RingBridge.lean) 19). The search contract is proved (`msUF`) but nothing applies `remainingWith` to it, and no proof of `Conditions` for a particular invariant was found. `Conditions` includes the layer-0 count table being in memory, as a hypothesis.
- `second`: the lower-tree search contract `msU` is proved and has no consumer. Following the ring chain as the worked example, a lower-tree caller needs eleven statements; one exists.

| # | Statement needed for a lower-tree caller | On main |
| --- | --- | --- |
| 1 | entry state for layer l (pc, stack, seed, layer word, rodata) | no |
| 2 | run from `ht_sign` to the search call, writing the control block (`UBAt`, `UpAt` as conclusions) | no; both are only premises |
| 3 | count table of layer l+1 in memory at the call | no; the ring assumes layer 0 only |
| 4 | tree data for tree l at its heap before the call | no; defined for ring heights only |
| 5 | call and support structures at the search entry | no |
| 6 | numeric limits for l in 0 to 2 | no |
| 7 | the search itself | yes (`msU`), unused |
| 8 | return, register restore, path selection, frame | no |
| 9 | `hs_path`, `hs_pad`, `hs_again`, `ht_open3` | no; labels only |
| 10 | the layer loop joining three runs and its exit | no |
| 11 | `pack_sig` | no; `PackOk` is a definition used as a hypothesis |

So the 2,754 line does not have a hypothesis-free sign theorem either: the top tree, the hot block, `hs_pre0`, the ring given its conditions, and all three search contracts are proved; `ht_sign` around its searches and the packing are assumed. For 2,752 this bounds what can be ported: the eleven rows above have to be written for either image, and rows 3 and 4 are where the 2,752 layout choices (table model, entries region) enter.

**Sizes (a later read, sources only; the jump lists come from the reader's own decoding of the packed words, not from a Lean statement).** The sign image is 3,322 words (13,288 bytes). The sections with no statement used anywhere: `ht_sign` 980 bytes, `hs_path` 92, `hs_pad` 20, `hs_again` 92, `ht_open3` 36, `pack_sig` 968: 2,188 bytes, 16.5% of the image. `ht_sign` reaches a search only through its call of `ht_tree`; it has no inner labels. For scale only: the ring's 1,080 bytes took 57 files and 211 theorems; at that rate the `ht_sign` group would be about 240 theorems and `pack_sig` about 190, but the code differs in kind (one system call against three, straight-line storing in the packing) and the count is bytes against declarations, not an estimate of work.

**The ring's conditions.** The retry loop fixes no invariant: every statement takes it as a variable, and no value of the guard type is defined for the signing loop. So `Ring.Conditions` is proved for nothing, and none of its five fields separately. For the count-table field the pieces exist but are not joined: the start-up run leaves two tables in memory with the same arguments as the layer-0 and layer-1 tables (and, by parity, layers 2 and 3), but no declaration states the ring's table fact from that, or carries it through the hot block. That join is now proved for the 2,754 image ([Uniform2752TablesAtAttempt.lean](../src/Uniform2752TablesAtAttempt.lean)): the table fact at all four layers from the start-up tables (the table arguments depend only on the layer's parity), carried across any run that leaves the table range unchanged, across the loop's own guard step, and across the layer-0 preparation run. What is missing is the hot block: its landed statement has no memory clause, so the strengthened form that keeps the tables is stated there and not proved. It is now proved ([Uniform2752HotKeepsTables.lean](../src/Uniform2752HotKeepsTables.lean), `full_keeps`, with no landed file edited), and `dp_at_entry` gives the table fact at the attempt's entry state from the start-up run through the hot block and the preparation run, with one hypothesis left (stack room, which the ring's own lower-bound condition supplies). So the first of the five conditions holds for the 2,754 image for any guard that carries the table fact as a conjunct; the other four are untouched. All five now hold for a concrete guard, the first defined for the signing loop ([Uniform2752RingConditions2754.lean](../src/Uniform2752RingConditions2754.lean), `conditions_2754`, no hypotheses): the guard is the conjunction of the table fact, the signer's input facts and the two stack bounds, and it is kept because each conjunct lies in the range the loop's step leaves alone. `P2754_of_loaded` gives the guard after the start-up run from one named statement about the signer's entry state (seed words, stack shape, stack bounds), which nothing on main supplies for a caller. So the ring's proved field of the 2,754 sign contract now has its conditions; it is still not applied to produce that field. That application is now made ([Uniform2752RingField2754.lean](../src/Uniform2752RingField2754.lean)): `first_2754` proves the ring field of the 2,754 sign contract for the concrete guard with no hypotheses (the layer-0 search contract is a theorem on main), and `contracts_2754` gives the whole contract with the other two fields as its only hypotheses: the lower-tree run (what `second_of_three` reduces to its entry hypothesis) and the packing run. Beyond the contract, the sign theorem's links still need the guard at the first attempt, which rests on the entry-state statement and on the guard surviving the loop's response step (stated there, not proved). Both are now handled ([Uniform2752GuardAtAttempt.lean](../src/Uniform2752GuardAtAttempt.lean)): the guard survives the response step (`keepsGuard_done`), and `guard_2754` with `entry_2754` gives the sign theorem's guard link from two named facts that nothing on main supplies: the signer's entry-state statement at the start state, and that the top-tree run exits at the expected program counter with the stack pointer unchanged (the top-tree postcondition carries no register fact). Both are now reduced further ([Uniform2752TopExit.lean](../src/Uniform2752TopExit.lean)): the top-tree run's exit facts are proved for the submission's real initial state, by carrying through a stack-pointer fact the landed top-tree statement had proved and dropped (primed copies; no landed file edited); the boot block is shown to keep the stack pointer; and the entry-state statement is proved at the real initial state from one named hypothesis, that the two seed words in memory are the seed (the link from the secret-key bytes to those words is not made). Independent read pending. For the 2,752 candidate the parity sharing fails (four distinct digit sums), so this is a 2,754 fact and a template.

**Portability.** No theorem in the 57 ring files is stated for an arbitrary image. Of 211 theorems, 66 name the 2,754 image, a run or a program counter in the statement; 75 are about machine states through structures that fix this image's addresses; 70 are arithmetic or data lemmas with no machine state. Only the last kind carries over to another image unchanged. The table-building routine, by contrast, is stated for an arbitrary image.

**Leaf calls differ between the two images.** The 2,754 signer makes a second hash call for the leaf node at all four layers (mask word 15; 119-bit leaf values), and its statements fix that: the layer-0 preparation run and its counts (1115 and 1128), the layer-3 sparse-leaf and retained-node statements, and the call count of the leaf finisher. The 2,752 candidate plan is single at layers 0 and 3 (mask 6; 120-bit leaf values there), which is where two of its saved blocks come from. None of those statements is stated with the mask as a parameter, so each needs a 2,752 form.

**A closer read narrows that (sources and hand decoding of the packed words; nothing run).** The single-call leaf is already machine code in the keygen and sign images: the leaf stub loads the mask as an immediate (`li t0, 15`), shifts by the layer, and when the bit is clear jumps straight to the routine that returns the 120-bit node. So the 2,752 leaf is the same stub with the immediate 6, and the path it then takes at layers 0 and 3 exists but has no machine statement: no code-at clause covers the jump word and the doubled-leaf theorem takes the other edge of the branch by `rfl`. The verifier's stub already reads the flag from memory. What is pinned to the doubled form is small: the doubled-leaf theorem (doubled branch only), the theorem tying the mask word to the per-layer count (same proof at 6), the layer-0 count 1115 (becomes 1114), and three call-count equalities at layer 3 (926 becomes 925, and the whole-key count with it). Every other leaf cost statement is an upper bound and stays true, one block slack. The generic chain from the leaf finisher up to the leaf routine is already parametric in the layer's count, and no join-side statement assumes the 119-bit bound (joins carry the 120-bit bound, and the bridge from a leaf is proved for both cases).

**Open, flagged by the same read.** Main's block arithmetic shows both saved blocks come from the two single-call leaves (digit sums are 1,662 in both plans; the 434/397 split is worth zero blocks), and nothing on main turns the plan into a signature size: no statement names 2,752 or 2,754 as a size. The one leaf wire encoder on main has a single 131 x 2^119 field for all four layers, into which a 120-bit leaf does not fit; it has no consumer. Where the candidate's byte count is carried, and whether a 120-bit leaf at layers 0 and 3 costs wire capacity, is being read next.

**That read (sources and hand arithmetic).** The two single-call leaves are the verification-block price of the smaller size, not a byte saving: the block allowance scales with the size (2,259 at 2,754 bytes, 2,258 at 2,753, 2,257 at 2,752), and the count model reaches 2,257 only with layers 0 and 3 single. The frozen 2,753 design note already used single calls there with 120-bit low fields. In Lean the question is undetermined: main has an exact field list for the 2,755 and 2,754 wires (the step between them is the last nonce radix, two bits of path stream and the top digit; no leaf width enters) and none for 2,753 or 2,752, whose Lean takes the layout as a parameter. The one constraint that looks incompatible is the 2,755 wire's leaf encoder: a per-layer field of 2^104 times 79 or 78, against a count modulus, sized for 131 x 2^119 with 0.002 and 0.014 bits to spare; a 120-bit value misses it by about one bit at each of layers 0 and 3 (the high digit would need to be about 158 and 155). That encoder has no consumer and the 2,754 format does not mention it, so it reads as stale; but a 2,752 layout that keeps per-layer fields of that shape must carry those two bits, and whether the candidate's byte count (computed outside main) includes them is not visible on main. Also not stated anywhere on main: what the signer writes into those four fields (the packing routine has no specification).

**The routines the lower-tree code calls (a later read; sources and the reader's own decoding).** Corrected sizes: the code with no statement is 1,460 bytes for the `ht_sign` group (with `sg_pad`) and 1,104 for the packing routine with its three helpers. Of the routines `ht_sign` calls, four have statements for an arbitrary image (`leaf_pos`, the leaf routine `SG_ht_leaf` for every layer, the 128-by-64 division, `fold_buf`); `restore` and the constant loader are stated for the 2,754 image at one entry each, and the entries `ht_sign` actually uses (`restore` +0, the loader at +64) have no statement. The lower-tree search is entered only through `ht_tree` (the search is its callee at word 73 of 87), and the search contract's premises are stated at the search's own entry, not at `ht_tree`'s. `ht_tree` is assembled only for layer 3 (the top tree, both images through a mode); its block lemmas and the leaf building inside it are layer-general, but no statement runs `ht_tree` at a lower layer and arrives at the search with the contract's premises. That frame, 73 words, plus the 117 words of `ht_sign` before the call, is the unstated code between the routine's entry and the search.

**Count tables at 2,752 (from the definitions only).** A table is determined by its address and width; the sum only bounds which entries are present. So layers 0 and 2 (width 54, sums 435 and 434) can share the existing table as built. Layers 1 and 3 (width 43, sums 396 and 397) can share once the build bound is 397 in place of 396, which is hard-coded in the start-up call. The width-42 first digit of layer 3 needs no third table: its counts are sums of width-43 entries at one digit fewer; what changes is the walk, not the table. What does not carry over is every statement written with one sum or one width per parity.

**Audit of the statements above (an independent read of the twelve modules landed on 25 December; sources only).** Sound as stated: the judge-parametric specification and its equivalence at the old judge, the new-judge outcome rewrite, the table and hot-block modules, `first_2754` (no hypotheses; for exactly the 2,754 sign image and the concrete guard), `three_layers`. Empty as stated: the offer-pieces composition (its frame cannot hold the decoder's output and its invariant needs tables the offer's hypotheses do not give) and `lower_layer` (its linking hypothesis fixes the return address of every state meeting the search's premises, which do not mention it). Possibly empty, not settled: `second_of_three` (entry and exit predicates fixed across starts whose results differ by retry counter). Scope notes: the table fact is the 2,754 parity one; `conditions_2754` has content only once the guard is shown at a real state, which needs the two named facts. Each empty statement gets a restated version in a new module; the landed ones stay as they are and are not to be built on.

**Premises of the lower-tree call, checked against what start-up provides (a further read).** Met from loaded data or start-up: the search table words, the metadata row, the count tables, the stack and table bounds under the guard's stack bounds. Written by the call stub itself: the control block. Not determinable on main: what writes the seven argument words (their address is a free parameter), what writes the leaf nodes at the heap before the call (no producer found), and where the heap is: the allowed heap range overlaps the count tables, and the search's frame includes the heap, so a heap placed there would break the table-keeping results above; a heap outside the tables has to be chosen. Two gaps on the ring side: the claim that the stack pointer is unchanged along the hot block needs the boot block to keep it (not found), and no theorem shows the code between start-up's exit and the hot block's entry sets the loop registers.

**What the split decoder asks of a signer (from the independent read of the offer statements; sources only).** Calling the split decoder from inside an offer, as the new judge needs, runs into four constraints that the statements on main cannot meet as written, each a fact about the existing code and data:

1. *Registers.* The decoder clobbers x8, x9 and x18 to x22, which an offer must keep (the search's callers rely on them). Saving seven registers needs seven words; the offer's frame has seven words in all and the existing offer code already uses six of them.
2. *Return address.* The decoder clobbers x1 and says nothing of its value afterwards, while the offer's invariant holds the return address in x1. It has to be kept in memory across the decoder, or the decoder's statement has to fix it.
3. *Stack against tables.* The decoder's tables occupy the top of memory from `0xfeb300`. The offer statement allows a stack frame anywhere up to just under 2^24, so a frame can sit inside the tables. The frame has to be bounded below the tables (the guard's stack range leaves room for that).
4. *Data layout.* The decoder assumes its tables end the image's data at 2^24. The 2,754 sign image's data (the lookup table, the search table, the read-only block with the metadata rows) starts at `0xff6000`, inside that range. So a signer that carries the decoder has to move that data below `0xfeb300`, and every constant tied to it moves too.

Also: the search contract's memory frame has to grow by the decoder's 22-word output window, and the loaded-tables fact has to be carried through the search and the signer. None of this is a proof gap; it is what a 2,752 signer's memory map and register plan must settle before more statements are written about the offer.

