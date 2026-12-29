# Inventory: lower-tree frame-heap traversal on `SignerLog.image`, toward `Offers.Search`

Ref read: `refs/remotes/origin/bramcohen/w10-logcap-owner` (tip `1e5f0f82f92d`).
I read the files with `git show` only. Nothing was built and no `lean` or `lake` was run. Every
"line" below is a line number in the file at that ref. All `src/` paths are relative to the repo
root.

## 0. The target and its consumers

* `Offers.Search h p l I` (`src/SignLogOfferLoop2752.lean:50`). For every `s b o` with `I s b o` and
  `Environment l s`, it must give `u c d left rest` such that:
  - `Span h l s u c d (c+d)` holds (`:29`). This is a `FixedSegment image h (=u) s c d` **and**
    `∃ n qs, Prefix image h (stop l) s u n ∧ TracePrefix … n qs ∧ n ≤ c+d`.
  - `c + left ≤ b` and `d + rest ≤ o`.
  - `Transfer s u` holds (`src/SignRouteOfferLoop.lean:24`): x2, mem 0xb2000 and mem 0xb2010 are
    unchanged, plus `Preserved s u`.
  - `pad u = pad s`, where `pad` is mem 0x18f8 (`src/SignLogOfferReserve2752.lean:32`).
  - `Stop p l u` holds (`src/SignRouteOfferStep.lean:32`).
  - `∀ t, Again h l u t → I t left rest` (`Again` is at `src/SignRouteOfferStep.lean:58`).
* `Offers.Seek h p l s` (`src/SignLogOfferStart2752.lean:94`) is `∃ I, Search h p l I ∧ ∀ t,
  LogHeap.First l s t → ∃ b o, I t b o ∧ b ≤ 2*totalRecords l ∧ 40 + setupCost l + o ≤ work l`.
  So the invariant must hold at the **first-tip state** `LogHeap.First`
  (`src/SignLogHeapTip2752.lean:106`), not at the seek entry.
* `Offers.SearchAfter` (`src/SignLogOfferReveal2752.lean:19`) is `∀ u v, LowerFrames.Leaf … s u →
  Leaf.Built l h u v → Seek h p l v`. Its consumers are `counted_report` (`:22`) and
  `counted_reveal` (`:35`), `paired_preserved`, `paired` and `search_run`
  (`src/SignLogOfferResult2752.lean:17,41,51`), and outside these files `SignLogCapCountedAssembly2752:23`,
  `SignLogIndexedReports2752:47`, `SignLogIndexedRequest2752:22,45`, `SignLogOfferBuilder2752:56` and
  `SignLogOfferSpan2752:21,43`.
* Nothing at this ref produces `Search`, `Seek` or `SearchAfter` for the log image. A grep for
  `Stop p l`, `Search h p l`, `Seek h p l` and `SearchAfter` outside the Offer* consumers finds only
  hypotheses.
* The old `src/SignRouteBatch*.lean` and `SignRouteOfferLoop.Search` (`src/SignRouteOfferLoop.lean:41`)
  belong to the two-list combine on `Signer.image`. They do not apply here. Only their shared
  definitions are reused: `Stop`, `End`, `Again`, `Environment`, `Transfer`, `slots`.

## 1. The traversal as the code implements it

### 1.1 Program-counter sites (per layer; `choose l a b c` = (HT0, HT1, HT2))

| Site | Lean name / definition | HT0 | HT1 | HT2 |
|---|---|---|---|---|
| tree entry after builder | `resumePC` `src/SignLowerStartup.lean:20` | 0x3758 | 0x41fc | 0x4d28 |
| seek (index 0) | `LowerFrames.seekPC` `src/SignLowerFrames.lean:193` = `Tree.seek` `src/SignUpperOfferCode.lean:28` | 0x3954 | 0x4428 | 0x4f2c |
| join | seek index 6 | +0x18 | | |
| resume after parent insert | seek index 18 (`open_parent`, `MatchedPair.parent`) | | | |
| partner row | seek index 24 (`seek_row`) | | | |
| scan call (changed word) | `LogHeads.scanPC` `src/SignLogHeadCalls2752.lean:16` = index 38 | 0x39ec | 0x44c0 | 0x4fc4 |
| old partner loop | index 39 (`partners_run`) | | | |
| pair return of scan | `pairPC` = scanPC+24 (index 44) `:21` | 0x3a04 | 0x44d8 | 0x4fdc |
| advance return of scan | `advancePC` = scanPC+52 (index 51) `:22` | 0x3a20 | 0x44f4 | 0x4ff8 |
| tip | `tipPC` = seek index 65 `src/SignLowerTip.lean:20` | 0x3a58 | 0x452c | 0x5030 |
| matched branch | `Tip.matched` = `matchedIndex` 99 / 115 `src/SignLowerSeek.lean:37`, `src/SignRouteTipSlot.lean:74` | 0x3ae0 | 0x45f4 | 0x50f8 |
| append call (changed word) | `LogHeads.appendPC` `src/SignLogHeadCalls2752.lean:17` = matched+42 | 0x3b88 | 0x469c | 0x51a0 |
| twins scan | matched+43 (`scan_twins`) | 0x3b8c | 0x46a0 | 0x51a4 |
| saved return of append | `tagPC` = appendPC+48 `:20` | 0x3bb8 | 0x46cc | 0x51d0 |
| full test target (changed word) | `fullPC` = appendPC+72 `:18` = `fullIndex` 159/175 `src/SignLowerSeek.lean:36` | 0x3bd0 | 0x46e4 | 0x51e8 |
| miss | `missPC` = appendPC+628 `:19` = `(parent l).pc 55` | 0x3dfc | 0x4910 | 0x5414 |
| offer callback | `(parent l).base` `src/SignUpperOfferCode.lean:19` (`parent` at `src/SignRouteOfferFrame.lean:25`) | 0x3d20 | 0x4834 | 0x5338 |
| return to caller | `resultPC l = (parent l).link` (`src/SignRouteOfferFrame.lean:30`) | 0x1f74 | 0x1e10 | 0x1c88 |

Shared routines: clear at 0x3be8 (`src/SignLogHeadLoop2752.lean`, `src/SignLogHeadClear2752.lean`),
scan at 0x3c18 (`src/SignLogHeadScan2752.lean:18`), append dispatch at 0x3c54
(`src/SignLogHeadEntry2752.lean:16`) and append walk at 0x3c78 (`src/SignLogHeadChain2752.lean:21`).

I computed these address equalities by hand. None of them is a Lean lemma:

* `missPC l = (parent l).pc 55`. This is the first disjunct of `Stop.pc`.
* `appendPC l = loc (seekPC l) (matched l + 42)`.
* `fullPC l = loc (seekPC l) (fullIndex)`.

The changed-word list `SignerLog.changed` (`src/SignLogCode2752.lean`, near the end) contains exactly
the init, scan, append and full words per tree. That list is consistent with
`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §2 (table "Init/Scan/Append/Full/Miss").

### 1.2 Control flow, as far as the lemmas and the design note reveal it

`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §2 is the intended algorithm. The Lean lemmas
show the following:

1. **Startup to the first tip.** The flow is resumePC → 10 port instructions → frame installer (which
   calls clear at 0x3be8) → seek → root join and leftmost descent → tip. The result is
   `LogHeap.First` (empty first tip).
2. **Seek dispatch** (`LowerSeek.seekPC`, `src/SignLowerSeek.lean:38`): root → index 6 (join);
   full → `fullIndex` (capped: `jal x0, miss`); tip → 65; otherwise → 6 (join or descend).
3. **Tip (index 65).** This is one or two hash draws (`drawSteps`) and parsing, then a record save
   in the save tail. That tail now contains the **append call at matched+42**. The append returns at
   once (`Append.deeper`) unless the node's parent is the root. At a root child it walks the
   indexed bucket and then either saves at tagPC or exits to the miss. After the save the flow
   returns to seek.
4. **Partner rows (index 24).** The row computes a range and then reaches index 38. Index 38 is now
   `jal scan`. For a nonroot node the scan returns to index 39 (`Scan.deeper`) and the old partner
   loop runs. It ends either back at seek (advance, STEP incremented) or at the matched branch with
   x17/x18 ordered. At the root, the scan reads the indexed bucket. It returns to pairPC (index 44)
   with CUR advanced, or to advancePC (index 51).
5. **Matched branch.** For a nonroot node (`PairReady.nonroot`, x4 ≠ x6) the flow is a one-block
   pair hash, then the save tail (again through the append call), then the twin scan and record
   insert. It lands at seek index 18, or at another destination chosen by the batch register x7
   (`HT3.Matched.destination`, `src/HT3Matched2752.lean:42`). At the root (x4 = x6) the flow goes
   to the offer callback at `(parent l).base`. This is the `Stop` offer arm. Per the
   `SignLogNonroot2752.md` wording, "the nonroot premise rules out the jump to the offer callback".
   No lemma states the root arm.
6. **Exits to `Stop` at the miss label.** These are: the full list (fullPC → missPC), a full twin or
   the 257th entry in a root-child bucket (append miss → missPC), and the deeper x26 veto (design
   note).
7. **Offer.** From `Stop` the flow is either `End` (return to resultPC) or `Again`, which resumes at
   `Tree.seek` if x7 = 0 and at `Tree.rightOut` otherwise (`src/SignUpperOfferResult.lean:47-48`).
   `rightOut` is HT0 0x3c34 (`src/SignUpperOfferCode.lean:31`). That address now lies inside the
   capped scan helper region.

## 2. Transition table (lower trees, log image)

Notation: Pfx/Tr means a `Prefix image h (stop l)` with a `TracePrefix` and the given query list.
FS means `FixedSegment`. "Steps(blk)" is a run on the slice image `LogHeap.Seek.block l`, which
needs `slice_run` (`src/SignLogSlice2752.lean:71`) or `seek_trace` (`src/SignLogSeekWrite2752.lean:20`)
to reach `image`.

| # | Transition | Lemma (file:line) | Key hypotheses → conclusion shape | Re-establishes next hypotheses? |
|---|---|---|---|---|
| A1 | resumePC → `LogHeap.First` | `begin_search` `src/SignLogOfferStart2752.lean:56` | `s.pc = resumePC l`, `Environment`, `pad s = 0` → `Span … 0 (40+setupCost l)`, `First l s t`, `Environment l t`, `pad t = 0` | Yes for `Seek` (its quantifier is over `First`). `initial_slots` `:47` gives `slots t = credit l` |
| A1a | install + first descent | `LogHeap.install` `src/SignLogHeadInstall2752.lean:89`; `Exit.descend` `src/SignLogHeapTip2752.lean:145`; `to_tip` `:94`; `first_run` `:157`; `first` `:119`; `Ready.keep` `src/SignLogHeapReady2752.lean:58` | Steps / Quiet; cycles ≤ 403+74·length; `Ready`, `Indexed`, `Fields` readback (`Heap.readback` `src/SignLogHeapRead2752.lean:71`) | Used inside A1 |
| B1 | First → first record saved | `first_save` `src/SignLogTipSave2752.lean:72` | `First l u v` → Pfx/Tr with **explicit** list `query l u :: extraCalls …`; n = 31+replySteps+k, k ≤ 23; `Tip.Landed`, `Tip.SavedAt … (headSlot l) …`, `LowerFrame` | Feeds B2. No FS |
| B1a | generic tip draw | `draw` `src/SignLogTipDraw2752.lean:33` | `pc = tipPC`, `TipReady s` → Pfx/Tr `drawSteps`, explicit `drawCalls`, `Draw.Reduced`, `LowerFrame` | Generic in node; the reply and vacancy steps are first-tip-specific |
| B1b | reply parse | `tip_reply` `src/SignLogTipReply2752.lean:75`; `land` `src/SignLogTipLanded2752.lean:54` | Pfx/Tr `replySteps`, `extraCalls` explicit | |
| B1c | generic vacant save | `save_at` `src/SignLogTipSave2752.lean:50` | `Walk.Placed im (storeBlocks l)`, `Tip.Vacant` → Steps + Quiet, k ≤ 23, `SavedAt` | **See gap G1: `storeBlocks` placement** |
| B2 | saved first → sibling tip | `to_sibling` `src/SignLogSibling2752.lean:154`; `sibling_prefix` `:135`; `next_sibling` `:95`; `draw_saved` `:23` | Pfx/Tr 45 steps, [] trace; `Tip.Second` | First instance only |
| B3 | sibling draw | `sibling_draw` `src/SignLogSiblingDraw2752.lean:79` | Pfx/Tr `drawSteps`, `drawCalls` explicit, `Tip.Sibling` | → `DrawnPair` (`src/SignLogEmpty2752.lean:23`) |
| B4 | sibling saved | `DrawnPair.insert` `src/SignLogInsert2752.lean:41` | Pfx/Tr k ≤ 23, [] → `SiblingSaved` | Inherits G1 |
| B5 | → matched site | `SiblingSaved.match_pair` `src/SignLogPair2752.lean:35`; `DrawnPair.match_prefix` `:58`; `first_pair` `:77` | Steps(blk) 25 / Pfx k ≤ 48 / Pfx n ≤ 236 with explicit list → `MatchedPair`, `AfterOne` | Uses `old_seek` (G2) |
| C1 | matched (nonroot) → parent record inserted | `nonroot` `src/SignLogNonroot2752.lean:24` | `pc = loc seekPC (matched l)`, `PairReady s` (incl. `nonroot : x4 ≠ x6`, `src/TopHashCode.lean:69`), `HT3.Matched.Table s n m` (`src/HT3Matched2752.lean:35`) → Pfx/Tr k ≤ 7n+51, list `[request s]`, `OwnerMatched.Inserted` (`src/OwnerMatchedScan2752.lean:64`) | Generic in n. Endpoint pc = `destination` by x7. Uses `new_block` (G3) |
| C1a | pieces | `pair_call` `src/SignLogPairCall2752.lean:56` (14 steps, `[request]`); `scan_twins` `src/SignLogTwins2752.lean:28` (k ≤ 7n+2+charge); `inserted_frame` `src/SignLogNonroot2752.lean:43` | | |
| C2 | first parent insert | `MatchedPair.parent` `src/SignLogParent2752.lean:79`; `open_parent` `src/SignLogOpenParent2752.lean:40` | n = 0, `parentMod`; `w.pc = loc seekPC 18`; `open_parent`: Pfx/Tr with **existential** `qs`, `qs.length = blocks l + choose l 3 5 5`, k ≤ 4+leafSteps+10+setupCost+287 | First instance only |
| C3 | index 18 → seek (grandparent) | `MatchedPair.grand_seek` `src/SignLogGrandSeek2752.lean:26` | Pfx/Tr 21, [] → `f.pc = seekPC l`, `AfterZero (grand l)` | First instance only |
| D1 | seek dispatch | `LogHeap.Seek.visit` `src/SignLogHeapSeek2752.lean:136`; `Seek.seek` `:97` | `Span x4 64` → Steps(blk) `seekCost`, pc = `loc seekPC (LowerSeek.seekPC …)`, `Kept` | Generic |
| D2 | join / first descent | `Window.join` `src/SignLogHeadSeek2752.lean:16`; `first_child` `:49`; `initial_root` `:72` | Steps(blk) `joinCost`, endpoint `loc base (joinPC s)`, `Children` | Generic for join; `first_child`/`initial_root` need STEP = CUR = 0 |
| D3 | nonroot descent to a tip | `header_descend` `src/SignLogDescent2752.lean:52`; `descent_run` `:97` | `Header`, x7 = 0, nonroot, child ≠ 0, CUR = 0 → Steps(blk) 18 per level; `Descent s p d q` → tipPC, 18d+6 | Generic. Ends at tipPC without a generic tip/save lemma (gap) |
| D4 | partner row (nonroot) | `row_run` `src/SignLogSeekRow2752.lean:47`; `seek_row` `:72`; `partners_run` `:20` | `RowInput s n` (`src/SignLogSeekWrite2752.lean:47`), pc index 24 → Steps(blk) k ≤ 4n+20; `RowResult` (`:59`): back to seek with STEP++ write, or matched with CUR write and x17/x18 ordered | Generic in n. **See G4** |
| E1 | root scan | `scan_call` `src/SignLogHeadCalls2752.lean:39`; `scan_root` `:63`; `scan_dest` `:80`; `LogHeads.Scan.scan` `src/SignLogHeadPartner2752.lean:84`; `found` `:95`; `exhausted` `:90`; `Scan.tail` `src/SignLogHeadTail2752.lean:30` | `Scan.Ready` (pc 0x3c18, x4 = x6, …), `Append.Chain s (selected s) xs d` → Steps image ≤ 14; partner 0 → advancePC with mem unchanged; partner p → pairPC, x16 = p+32, CUR := p+28; tail chain re-established | Steps only (no Pfx/Tr, no FS) |
| E2 | nonroot index 38 | `Scan.deeper` `src/SignLogHeadScan2752.lean:55` | x4 ≠ x6 → 3 steps return to x1 with x21 = label | Not composed with `scan_call`, nor used in D4 |
| E3 | save tail append | `append_call` `src/SignLogHeadCalls2752.lean:47`; `append_child` `:72`; `append_dest` `:85`; `Append.indexed` `src/SignLogHeadEntry2752.lean:62`; `Append.append`/`walk` `src/SignLogHeadAppend2752.lean:92,50` | root child (`parent s = x6`), `Chain s (bucket s) xs d` → Steps ≤ 2568, `Outcome`: Accept → tagPC with one store; ¬Accept → missPC with mem unchanged | Steps only |
| E3a | chain upkeep | `Chain.extend` `src/SignLogHeadExtend2752.lean:38`; `Outcome.extended` `:55`; `Outcome.unchanged` `:60`; `Chain.write` `src/SignLogHeadTail2752.lean:16` | needs `Pending` (new record, zero link, link ≠ end slot) | |
| E4 | append, non-root-child | `Append.deeper` `src/SignLogHeadEntry2752.lean:35` | parent ≠ x6 → 4 steps, returns to x1, x16 = START(x4) | Not composed with `append_call` or `save_at` |
| E5 | full | `LogHeads.full` `src/SignLogHeadCalls2752.lean:55` | fullPC → missPC, 1 step | Not connected to D1's full arm |
| F1 | Stop → End / Again | `priced` `src/SignLogOfferPriced2752.lean:38`; `act` `src/SignLogOfferEnd2752.lean:83`; `priced_steps` `src/SignLogIndexedOffers2752.lean:27`; `conclusion` `src/SignLogOfferEnd2752.lean:53` | `Environment`, `Stop` → Pfx/Tr with explicit `offerCalls l s` (length ≤ 1, `length_le` `src/SignLogOfferReserve2752.lean:83`), FS (len, 206+bonus), k ≤ 12244 (≤ 207+bonus in `priced_steps`); `End ∨ (Again ∧ slots t+1 = slots s)` | Consumed by `loop` |
| F2 | Again bookkeeping | `Again.env` `src/SignRouteOfferStep.lean:64`; `again_bonus` `src/SignLogOfferReserve2752.lean:50`; `again_slots` `:78`; `kept` `src/SignRouteOfferFrame.lean:79` | → `Environment t`, `pad t < 14`, `0 < slots t`, `Preserved` | The `I t` part is Search's obligation |
| F3 | outer loop | `Offers.loop` `src/SignLogOfferLoop2752.lean:55`; `loop_steps` `src/SignLogIndexedOffers2752.lean:68`; `supply` `src/SignLogOfferSupply2752.lean:65`; `from_seek` `src/SignLogOfferStart2752.lean:98` | needs `Search`, `I s b o`, `0 < slots s`, `pad s < 14` | Complete, given Search |

## 3. Gaps

### 3.1 Transitions with no lemma

* **G-root-offer.** Matched branch with x4 = x6 (root) → `(parent l).base`, establishing `Stop`
  (`ctrl` x3 = 0xb2000, `pair : Pair (regs u)` and `path : … ¬Veto → ∃ pairs, Trail p l pairs u`).
  This is also the only place where the `Trail` / `Lower.Trail` obligation (`src/SignRouteOfferFrame.lean:94`,
  `src/SignLowerPick.lean:107`) has to be met: child cells and child links down `depth p l` levels.
* **G-pair44.** pairPC (index 44, after a root scan) → matched branch (orientation test). There is
  no log-image lemma for this.
* **G-adv51.** advancePC (index 51, after a root scan returns zero) → seek. `TopSeek.Shared.advance`
  (`src/TopSeekPartner.lean:105`) exists only on the `Shared` interface. In the log modules it is
  used only inside `row_run` for the `rowPC = 51` batch case.
* **G-miss.** missPC → `Stop`. Only the address equality is needed plus x3 = 0xb2000, but no
  lemma states it. This covers the append miss (E3), the full jump (E5) and the x26 veto.
* **G-full.** Seek dispatch full arm (`fullIndex`) → E5. D1 gives the pc, and E5 gives one step.
  They are not composed.
* **G-generic-tip.** For an arbitrary nonroot tip reached by D3 (not the first leftmost tip), the
  flow is draw (B1a is generic), then parse and save into a **non-vacant** or partially filled
  list, then the append call (E3/E4), then back to seek. `save_at` needs `Tip.Vacant` and the reply
  lemmas are stated for the first and second tips (`Tip.Landed`, `Tip.Second`, `DrawnPair`). There
  is no general "tip at frame j with END < LIMIT" lemma.
* **G-generic-pair.** C1 (`nonroot`) is generic in `n` but needs `Table s n m` and `PairReady`.
  Only the first instance (`MatchedPair.table`/`.ready`, `src/SignLogParent2752.lean:69,31`)
  produces them.
* **G-row-entry.** No lemma composes seek (D1/D2) to the row start at index 24 with `RowInput`.
  `Window.join` ends at `loc base (joinPC s)`. I did not inspect `joinPC` and do not know whether
  it is 24.
* **G-resume.** `Again` → seek state. After `Again`, `Resume` gives pc = `Tree.seek` only when the
  saved `pass` (x7) is 0 (`src/SignUpperOfferResult.lean:48`), and `Done.snapshot` restores
  x4, x6, x7, x17, x18, x26–x31 (`regs`, `src/SignUpperOfferCode.lean:99`). No lemma takes this
  state back into D1 or E1 with root CUR state.
* **G-root-scan-wrap.** E1 is stated as a run from 0x3c18 (`Scan.Ready`). It is composed with the
  call only in `scan_root`. There is no Prefix/TracePrefix or FS version on `image`, and no frame
  (`LowerFrame`/`Preserved`) for the CUR store.

### 3.2 Hypotheses that no lemma produces (on the log image)

* `Scan.Ready` at the root: `accessValid` of `x20+24` and of CUR, `limit` on `x8+8`, and
  `Append.Chain s (Scan.selected s) xs d` at every root scan after the first. For the first scan
  the heads are zero (`LogHeads.Cleared` in `Indexed`, `src/SignLogHeadLayout2752.lean:44`). No
  lower-tree analog of the owner's `empty_chain` (`src/SignLogOwnerEmptyChains2752.lean:42`) exists
  in the log modules, so no lower lemma turns the cleared arrays into 128 `Chain … []` buckets.
* `Append.Chain s (Append.bucket s) xs d` with the **bucket contents** for every append at a root
  child, plus `Pending` for the new record.
* `RowInput s n` (`src/SignLogSeekWrite2752.lean:47`) and `Header`/`Descent` (D3) for arbitrary
  frames beyond those produced from `LogHeap.Ready` (`header_installed`,
  `src/SignLogDescent2752.lean:23`, which needs `same` offsets 4, 8, 16 unchanged).
* `HT3.Matched.Table s n m` and `PairReady s` at a general matched site.
* `Tip.Vacant` / `TipReady` at a general tip.
* `x7 = 0` (pass) at `Stop`. This is needed so that `Again` resumes at seek rather than `rightOut`.
  The design note says x7 stays zero in the search control. No lemma carries it.
* `Trail p l pairs u` at an offer.
* `FixedSegment` (cycle charge) for the traversal segments. Most traversal lemmas give only
  Pfx/Tr (B*, C*) or only `Steps` (D*, E*). `Span` needs both. `FixedSegment.steps`/`.hash`
  (`src/VerificationFixedHash.lean:19,21`) can be built from `Steps` plus the ECALL facts. The
  B and C lemmas hide their underlying `Steps` behind Pfx/Tr, except where `Steps(blk)` is exposed
  (`match_pair`, `row_run`, `descent_run`, `draw_saved`).

### 3.3 Placement findings that need a build check (found by reading only)

The capped image (commit 3573ac44, 29 Dec 07:51) changed the words at scanPC, appendPC, fullPC and
the init call. Several first-iteration modules were last edited before or without that change, and
by reading they still claim the **old** words:

* **G1.** `storeBlocks` (`src/SignLogTipSave2752.lean:19`) puts `0x00026803` (`lwu x16,0(x4)`) at
  index 17 of the block at 0x3b44 / 0x4658 / 0x515c. Those addresses are 0x3b88 / 0x469c / 0x51a0,
  which is `appendPC`. There `LogHeads.append_call` (`src/SignLogHeadCalls2752.lean:47`) uses the
  word `jal x1, 0x3c54` (HT0 word 0x0cc000ef). `stores_new` (`:46`) asserts both are in
  `SignerLog.image`. Both cannot hold.
* **G2.** `old_seek` (`src/SignLogPair2752.lean:24`) asserts `Signer.image` contains
  `LogHeap.Seek.words l`. That list has index 38 replaced (`src/SignLogHeapSeek2752.lean:22`), and
  index 38 (0x39ec etc.) is in `SignerLog.changed`. `old_blocks` (`src/SignLogPairCall2752.lean:28`)
  uses it.
* **G3.** `new_block` (`src/SignLogPairCall2752.lean:31`) asserts that `OwnerMatched.code (matched l)`
  sits at the matched site in `SignerLog.image`. Its index 42 is `appendPC`. That is a changed word,
  unless `OwnerMatched.code` is shorter than 43 words, which is unlikely because the twins scan
  starts at index 43.
* **G4.** `SignLogSeekRow2752` (last commit 15fb5730, 07:43) calls `(LogHeap.Seek.shared l).range`,
  `.scan`, `.partners` and `.advance`. At this ref `LogHeap.Seek.shared` returns the new
  `LogHeap.Seek.Window` (`src/SignLogHeapSeek2752.lean:32,34`). Only `Window.segment`
  (`src/SignLogHeapSeek2752.lean:36`) and `Window.join/first_child/initial_root`
  (`src/SignLogHeadSeek2752.lean:16,49,72`) exist on that type. `.scan/.range/.partners/.advance`
  are `TopSeek.Shared` lemmas (`src/TopSeekPartner.lean:31,105,277`, `src/TopSeekRows.lean:107`).
  The old `Shared.scan` is the 1-step label load at index 38, which is now `jal scan`.
* **Downstream** of G1–G4: `first_save`, `to_sibling`, `DrawnPair.insert`, `first_pair`, `nonroot`,
  `MatchedPair.parent`, `open_parent`, `grand_seek`, `row_run` and `seek_row`.
* **Build evidence.** The last queue builds I found of the probe set
  (`lead-build/buildq/done/20261229T154321-bramcohen-w8-grand1.json` at 15fb5730 and
  `…161049-…grand2.json` at 0d58e644) are at SHAs that, by `merge-base`, do not include the cap
  commit. I could not resolve 0d58e644 locally.
* **Replacement pieces that exist.** At index 38, `scan_call` + `Scan.deeper` (1 + 3 steps,
  x21 = label) replace the old 1-step label load. In the save tail, `append_call` +
  `Append.deeper` (1 + 4 steps, x16 := START(x4)) replace the old `lwu x16,0(x4)`. This matches
  `Uniform2754WorkerThreeLogCap2752.md` §2 ("restore x16 from START(x4) and return to x1"). None of
  them is composed into B, C or D4.

## 4. What the invariant `I s b o` would need to carry (read off the hypotheses)

The state must be one of: (a) `LogHeap.First l s0 s` (the `Seek` start), or (b) the state after
`Again`, at seek with the snapshot registers.

* **Environment.** x2 = 0x18d0, mem 0xb2000 = resultPC l and `allCounts` hold (it is an input).
  `Transfer` must preserve x2, 0xb2000 and the **count word 0xb2010** (so `slots` is fixed during
  search), plus `Preserved`. `Preserved` means every `Safe` word is unchanged
  (`src/SignRouteOfferFrame.lean:34`): below 0x2000 except 0x18f8, [0x10000,0x42000),
  [0x420b0,0x80000), ≥ 0xff6000. Frames at 0x92000.., lists ≥ 0xc0000 and the head arrays lie
  outside `Safe`. The packet at 0x2000 does too.
* **pad.** `pad u = pad s`. The search may not touch 0x18f8 (`loop` needs `pad < 14`, and `Seek`
  starts at `pad = 0`).
* **Registers.** x3 = 0xb2000 (`Stop.ctrl`, `Ready.control`), x5 = 0, x10/x11/x12 ports, x6 = root
  0x92040, x7 = 0 (batch/pass; needed for `Resume` → seek and in `header_descend`), x26 (veto)
  state, x27 = 131, x28 = last frame (`Ready`, `src/SignLogHeapReady2752.lean:40`;
  `Exit`, `src/SignLogHeadInstall2752.lean:19`).
* **Frame heap.** For each frame j: START, END, LIMIT, MOD, LEFT, PARENT, STEP, CUR
  (`Fields`, `src/SignLogHeapRead2752.lean:56`) with END advanced only by saves
  (`Inserted.endEq`: slot + 32) and END ≤ the list limit. Unchanged header/triple/out/used/stop
  words.
* **Records.** Valid `Node`/`Cell` records with child links (+16/+20), for `Trail`. Labels (+24).
* **Root children's 128-bucket index** (heads at LIMIT, 512 bytes, `LogHeap.heads`,
  `src/SignLogHeadLayout2752.lean:15`). Each bucket is an `Append.Chain` of the earlier entries
  with that label, in order, length ≤ 256, with distinct chain ends. The root CUR is 0 or the saved
  next-link address (`Scan.tail`). The owner side carries exactly this as `Buckets`
  (`src/SignLogOwnerBuckets2752.lean:12`); the lower side has no such structure.
* **Per-row partner progress.** STEP/CUR of the node word at offset 24 (`Write … incWord` or the
  cursor write in `RowResult`).
* **Budgets `b` (blocks) and `o` (ordinary).** `Seek` requires `b ≤ 2*totalRecords l` and
  `40+setupCost l+o ≤ work l` (`src/SignLogOfferSupply2752.lean:33,36`).
  `SignLogOfferLoop2752.md` gives the search ceilings: 2C blocks (two hashes per record) and
  11(P − c²) + 5120c + 764C ordinary. The root children are charged separately (2560 per indexed
  insert per the design note, 2560H).
* **Termination measures visible in the code.**
  - Outer loop: `slots` (mem 0xb2010), decreasing by 1 per `Again`
    (`termination_by slots s`, `src/SignLogOfferLoop2752.lean:77`).
  - Inside one `Search`: no measure is stated in Lean. The quantities that strictly advance per
    the lemmas are:
    - END per frame (+32 per save, bounded by LIMIT; `HeapRange.list_step`/`room`,
      `src/SignLogHeapRange2752.lean:69,85`);
    - STEP/CUR per row (incremented, or cursor past the chosen partner);
    - the root CUR along a bucket chain;
    - the append counter x17 (from 256 down; `Append.walk` bound 10r).
  - The block budget `b` falls by one per hash, so the existing budget pair can serve as the
    measure if each arm consumes at least one unit. That holds for arms with a hash. Whether every
    hash-free arm (advance, scan returns) is paid by `o` with a strict decrease is not shown by any
    lemma.

## 5. Owner side (paired traversal), short check

Sites are relative to `d.seek`:

| Offset | Site |
|---|---|
| +152 | scan call (`call_scan`, `src/SignLogOwnerCallSites2752.lean:38`) |
| +176 | pair return |
| +204 | advance return |
| +528 | append call (`call_append`, `:46`) |
| +576 | save/commit (`commit_step`, `src/SignLogOwnerSavedStep2752.lean:26`) |
| +600 | full (`full_exit`, `:54`; `charge_full`, `src/SignLogOwnerCallCharge2752.lean:27`) |
| `d.miss` | miss |

The owner obligation is `OwnerPass.Heap` + `Handle` (`src/SignLogCapOwnerHeap2752.lean:28,35`) →
`Traversal` (`src/SignLogOwnerOrdered2752.lean:61`) → `Ordered`. `Walks`
(`src/SignLogOwnerTraversal2752.lean:61`) is an alternative form. No lemma produces `Heap`, `Handle`,
`Traversal` or `Walks`. The note `docs/reduction/SignLogCapOwnerHeap2752.md` says "Heap and Handle
are hypotheses of this adapter".

**Covered (paired real/model runs, `Charge` = FS + ownerStop Prefix,
`src/SignLogRingCharge2752.lean:14`):**

* `InitialPair` (`src/SignLogOwnerSearchPair2752.lean:28`) from `ComparedSearch.initial` (`:40`).
  This is a paired inventory with zero counts, equal limits, divisors, zero cursors, zero heads and
  equal position/packet. `InitialPair.buckets` (`src/SignLogOwnerEmptyChains2752.lean:61`) gives
  empty paired `Buckets` for j = 2, 3. `PairedFrames.paired` (`src/SignLogOwnerPairedFrames2752.lean:50`)
  covers installation.
* Root scan:
  - `first_scan` (`src/SignLogOwnerFirstScan2752.lean:47`): from a `Supply` at +152 with CUR = 0
    and the bucket table → `AfterScan`.
  - `resume_scan` (`src/SignLogOwnerResumeScan2752.lean:40`): `AtScan` + common chains → `AfterScan`
    (`:30`). This gives `Charge 0 14` per side, pc = +204 if empty else +176, `PairedInventory`
    preserved, and the tail chains for the next scan. The tail re-establishes the chain hypothesis
    of `resume_scan`. The pc and register parts of the next `AtScan` are not re-established.
  - `both_scans` (`src/SignLogOwnerPairedSites2752.lean:27`) and `charge_scans`
    (`src/SignLogOwnerCallCharge2752.lean:45`) are the call-site forms.
* Root-child append:
  - `at_candidates` (`src/SignLogOwnerAtAppend2752.lean:38`): `AtAppend` both sides → `Candidates`.
  - `table_step` (`src/SignLogOwnerTableStep2752.lean:22`): `AtAppend` + `Buckets` → `Charge 0 2568`,
    `Appended`. On Accept the pc is +576 and the updated `Buckets` hold. On ¬Accept the pc is
    `d.miss` and `Buckets` are unchanged. This re-establishes `Buckets` for the next append.
  - `both_appends` (`src/SignLogOwnerPairedSites2752.lean:17`) and `charge_appends`
    (`src/SignLogOwnerCallCharge2752.lean:31`) are the call-site forms.
  - `Buckets.insert`/`.miss`/`.accepted` (`src/SignLogOwnerBuckets2752.lean:21,27`,
    `src/SignLogOwnerBucketInsert2752.lean:18`) maintain the table.
* Save: `both_saves` (`src/SignLogOwnerSavedPair2752.lean:63`) takes `AtSave` (+576, x7 = 0, room)
  → `Charge 0 3` each and `PairedInventory (bump c j 1)`. This re-establishes the inventory with
  the count bumped.
* Callback, single side:
  - `OwnerPass.Ready.total` (`src/SignLogOwnerLocal2752.lean:37`): `Ready l s` → Prefix j ≤ 12265
    and either a status-4 return or `Done`.
  - `Ready.body`/`.ordinary`/`.execute` (`src/SignLogOwnerOrdered2752.lean:33,44,51`).
  - `continued`/`resume_run`/`select_run` (`src/SignLogOwnerContinue2752.lean:22,74,107`).
* Final: `paired_selected` (`src/SignLogOwnerSelectedStop2752.lean:35`) goes from two `Done` with
  x10 = 1 and many record/cell premises to `PairedStop` (`src/SignLogOwnerOutcome2752.lean:40`).
  It is consumed at `src/SignLogIndexedComparison2752.lean:26`.

**Missing on the owner side:**

* **Pair return to offer entry.** +176 (pair return) → orientation → matched at the root →
  `OwnerPass.Ready`/`AtPair` at `l.base`. No paired or single lemma.
* **Advance to seek.** +204 (advance) → seek. No lemma.
* **Miss to exit.** `d.miss` → the `Stop` analog (miss exit). There is no lemma beyond the pc fact.
* **Deeper levels.** All deeper (nonroot) owner levels in paired form: seek dispatch, descent, tip
  draw and save into a root child (the route from tip to +528 with `AtAppend`, and from +576 back
  to seek), and nonroot matched pair and insert. No `SignLogOwner*` theorem covers these. The
  generic owner-height lemmas outside this set (e.g. `OwnerMatched.scan`/`insert` on
  `Signer.image`) were not checked for log-image transport.
* **Producing `AtScan`/`Supply`, `AtAppend` and `AtSave`.** The pc, frame register x4, root x6,
  index x16 = label, x8 = `record s j (c j)` and the zero link all have to come from the preceding
  segment. Only `Supply.ready` (`src/SignLogOwnerFirstScan2752.lean:32`) converts `Supply` →
  `AtScan`. Nothing produces `Supply`, `AtAppend` or `AtSave` from a run.
* **The loop.** Nothing composes these steps into `Heap … I J` with `I s b xs` and the `Wins`
  premise.
* **Paired callback.** The `Again` analog (`Resume` → `I t left xs`) is not produced. `Ready.total`
  is single-run, and nothing pairs it except `paired_selected` at the selected end.
