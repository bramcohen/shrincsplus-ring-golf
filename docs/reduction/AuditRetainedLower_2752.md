# Audit of worker 17's eleven later Retained notes (Archive, Readback, Resume, Spine, Moduli, Header, First, Tip, Triple, Batch, Ends)

Sources only. Notes and Lean read at the tip b202226de6 of bramcohen/astra-w17-retained-join (three commits after the tip 97b103b270 used in my previous note). Lean read: SignLogRetainedArchive2752, Insert, Reach, Readback, Parent, Resume, Spine, Moduli, Matched, Header, First, Tip, TipRead, Tips, Selected, Triple, LeafRun, Trees, Batch, Exports, Ends, Tables, and the current Table and Writes (same prefix and suffix). Statements of all were read. Proof bodies were not read except where stated. No Lean build was run. No sorry, axiom, admit or native_decide text in these modules.

## 0. Verdict

The eleven notes MATCH the statements of their modules. Together they discharge, from KeptHead r alone, everything about the three lower trees in the creation table: Compared and MatchedAt on groups 1 to 3 (KeptHead.lowerCompared, lowerMatched), TreeMade on groups 1 to 3 (KeptHead.lowerTree), the first lower merge (KeptHead.firstLower), and a common endpoint table with the selected tip (KeptHead.tables, KeptHead.tipTable). Joined is still not constructed from machine execution: WriteTable r has no instance in src at this tip (searched all of src for WriteTable and CreationTable; the only uses are in Table, Join and Writes).

Update to my previous note. At this tip the WriteTable field triples has been replaced by lowerTables : r.lowerTables Y (Writes 52), and KeptHead.tables (Tables 68) proves that such a Y exists with any prescribed table at index 3. The fields still to supply are therefore: A and M with rows, ownerStart, ownerCompared (Compared r 0), topCompared (Compared r 4), ring (owner PairWriteAt at each step), columns, first and later (the HT3 tree). That is, the owner group, the HT3 group, the row tables, and Columns for all four layers. The Ends note says the same about Columns and the upper layer.

## 1. Archive, Insert, Reach

- eraseLink, coreAt, Extends, tipCore, pairCore, Born, Archive, Pending (Archive 17 to 52) read in full. Born has the two cases of the note: a tip at an earlier heap H with TipAt and core tipCore, or a pair with MatchAt, equal operand tags and core pairCore whose reply is h (pairQuery l I H li ri); both carry Extends H K. Archive asks for Born at every occupied slot. Pending is the tag equality at a matched phase. MATCHES.
- stepArchive (Reach 18) is verbatim as displayed. archiveReach, Archive.search, zeroArchive; Archive.tip, matchWrite, appendWrite, restate, hitTags, row, root (Insert). MATCHES.
- The opening counterexample (h constantly zero, matchInv fed a reply of one) is a remark about the older ledger rule; no Lean statement. NOT LOCATED as a theorem, and not needed.

## 2. Readback, Parent, Resume

- Archive.parent (Parent 21) is the displayed equation with hdr l j, I.tree and the two packed children, together with a common tag at frames 2j and 2j+1, for j < count l / 2. Archive.tagValue (Readback 85): StoredTag with modulus LogHeap.modulus l (j/2). readSlot, Extends.operand (address below 2^32), pairCoreValue, archivePacket, Archive.internal. MATCHES.
- ValidTag (SignLogLowerReturnLoop2752 39) exists; ArchiveAt (Resume 15) read in full: Builder, Shared, the tree number, Archive, Links, and a RootHit with a View into t. MATCHES the retained witness described.

## 3. Spine, Moduli, Matched

- rootTags, TaggedLevel, routeBound, TaggedLevel.selected, Archive.level (Spine); Archive.selectedParent (for j < depth) and selectedTags (for 1 ≤ j ≤ depth) (Selected 25, 36). MATCHES.
- walkMod (Moduli 95) is the displayed equality LogHeap.modulus l (walk l (row p l) (m+2)) = Wire.pathMod k j. It rests on edgeRange and edgeCheck over Fin 4 × Fin 9 with thresholds lists that include 248 for HT1. Ranges recomputed: 1024/4 = 256, 1983/4 = 495, 992/4 = 248, 1023/4 = 255; 1024/8 = 128, 1983/8 = 247, 992/8 = 124, 1023/8 = 127. MATCHES the four quoted ranges. The moduli 1, 16, 17 at those ranges are inside edgeCheck and were not evaluated.
- KeptHead.lowerCompared (Matched 59) and lowerMatched (69) have no hypothesis beyond KeptHead r. MATCHES "from KeptHead alone".

## 4. Header, First, Trees

- maxDepth is 8, 9, 8; maxDepth_eq; blockStart over Fin 10; blockPosition; routeFrame (for 1 ≤ j ≤ depth + 1); walkHeader (108) gives foldHeader with level shallow + 1 + m, under m + 2 ≤ depth. MATCHES.
- firstBits (n < 4096, z < 32), firstHeader (mergeHeader with kind 2), StageReturn.firstMerge, and KeptHead.firstLower (First 108), which is verbatim as displayed. MATCHES.
- repeatDepth (Trees 74): repeats + 1 = depth. KeptHead.lowerTree (113) gives TreeMade on the lower groups; allTrees needs only the HT3 TreeMade. MATCHES.

## 5. Tip, Triple, Batch, Ends

- Archive.tipRead (Tip 37) for count l / 2 ≤ j, and selectTip (57), give the two displayed equations (packed cell and nonce equal to old occupancy). walkLeaf (28): the leaf index of walk at 0 is the row. The HT1 arithmetic: for rows 960 to 991, 512 + (row − 480) = row + 32, in 992 to 1023. Recomputed. MATCHES.
- TripleAt (Triple 48), insertField, tipBase (256 + q · 2^12 + leaf · 2^16), TripleAt.header; TripleAt.words, leafRun, TripleAt.answer, tipReduction (LeafRun); Retained.tipOfTriple (Tips 51) is verbatim as displayed. MATCHES.
- selectBatch (Batch 54), groupedLeaf, groupedAddress, Builder.result (89). The triple address step 72 = 9 · 8. MATCHES.
- EndRead, LastEnds, Retained.exports, LastEnds.packet, triplesOfExports (Exports); join129, joinRead (needs the flag below 2), tableAt, tableTransfer, commonTable (Ends); Retained.common, lowerTables, KeptHead.common, KeptHead.tables, lowerTables.exports, KeptHead.tipTable (Tables). MATCHES, including "an arbitrary table at index 3".

## Not checked

- Lean build, axiom report, time and memory.
- Proof bodies of all modules listed (only definitions in Archive and Resume and the two structures in Table and Writes were read in full).
- The finite checks inside edgeCheck and blockStart.
- The bit-field claims inside Triple (gaps 8, 9, 9) and Tip (capacities 8, 3, 8).
- via_agree and leaf_entry (they exist, Uniform2752JoinLeafDetChain 569 and Uniform2752JoinLeafDetLeaf 30) and how Ends uses them.
