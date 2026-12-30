# Audit of worker 17's eight newer Retained notes (Edges, Join, Root, Calls, Pair, Order, Last, Birth)

Sources only. Notes and Lean read at the tip 97b103b270 of bramcohen/astra-w17-retained-join: SignLogRetainedEdges2752.md, Join, Root, Calls, Pair, Order, Last, Birth (same prefix and suffix), against SignLogRetainedEdges2752.lean, Table, Join, Success, Pair, Order, Last, Birth, Tags, Writes, plus SignLogCapPads2752 (StoredRoot) and SignLogLowerReturnEnd2752 (FinishAt). Statements of all were read; proof bodies of Table, Join, Writes.records, StoredRoot.transfer and Compared.matched were read. No Lean build was run. No sorry, axiom, admit or native_decide text in the nine Retained modules read in full.

## 0. Verdict on "constructs Joined"

Joined is constructed, conditionally. CreationTable.joined (SignLogRetainedJoin2752 36) proves, for r : Retained and c : CreationTable r, with Front, Launch and Held, that there are four draw entries D with Joined at the packet key, and CreationTable.selected (58) then gives SelectedAt by selected_of_joined. Both proofs are complete terms, read in full. The hypothesis is the structure CreationTable r (SignLogRetainedTable2752 41). WriteTable.records (SignLogRetainedWrites2752 63) builds a CreationTable from a WriteTable r. Neither CreationTable nor WriteTable has an instance anywhere in src at the tip (searched all of src for both names; the only uses are in Table, Join and Writes). So the claim is accurate in the form the Join note itself gives it: "This is the introduction lemma for a history with explicit creation records. Constructing those records from machine execution remains separate." Not a closed construction from machine execution.

Fields of WriteTable still to be supplied: tables A and M with Rows, the endpoint table Y, head : KeptHead r, ownerStart, ownerCompared and topCompared (Compared r 0 and r 4), ring (a PairWriteAt for each owner step), columns, triples, first and later (PairWriteAt for the HT3 tree). The lower three trees and all handoffs are derived from KeptHead (allTrees, allMatched, firstLower, nextPair).

The branch has ten further notes after these eight (Archive, Readback, Resume, Spine, Moduli, Header, First, Tip, Triple, Batch) and about twenty further modules. They are outside this request and I have not read them; they may discharge some of the fields above.

## 1. Edges

- MatchedAt (Edges 36): for m < width and j = start + m, R m mod 2^120 mod pathMod j equals physical g m mod 2^120 mod pathMod j. MATCHES evidence 1.
- OwnerMade (46): R (m+1) is the parent of the circuit 6, 0, loc, (dir shifted by m)/2, m, 0 on rawPair. TreeMade (52): PathFold.words kind tree (dir shifted by m) (H + m). MATCHES evidence 2.
- OwnerMade.suffix (91) and TreeMade.suffix (112) have the index equation only under 0 < n. MATCHES "require the index equation only when n is positive". handoffRead (84) reads at N in the first four groups. MATCHES.
- "The first four groups have W = N+1, the last has W = N": Lean states groupCounts (repeats ≤ width, all groups) and lastCount (repeats < width, first four), both by decide +kernel. The equalities themselves are not stated. Weaker than the note, sufficient for the proofs.
- The note's last sentence (creation evidence is an input) MATCHES: both are hypotheses of suffix.

## 2. Join

The four bullets correspond to the proof of CreationTable.joined line by line: Rows.first with ownerStart; climb from OwnerMade.suffix at offset zero; handoffRead with Retained.ownerPair for the owner's last pair; KeptHead.win with columns for each layer; path from TreeMade.suffix; handoffRead with KeptHead.nextPair for the three lower trees; Retained.terminal with x.rootWords and Retained.last for the five terminal clauses; selected_of_joined with r.offer, r.reply, r.unique. MATCHES. D is chosen from CreationTable.draws.

## 3. Root

StoredRoot (SignLogCapPads2752 21) is now: there is p with (mark = TopTokens.mark p and chosenPair tree = p), Stored s p, and both quotients below 2^62 · 190214365. MATCHES the strengthened conjunction. StoredRoot.transfer (41), proof read: the conjunction e is passed through unchanged and only stored words are transported. MATCHES. 2^19 · 5 · 75723 = 198503301120 recomputed. Paid.rootWords (SignLogRetainedWords2752 35) states RootWordsAt x.roots x.old for every x : Paid with no further hypothesis, as the last bullet says, and it is the term used in CreationTable.joined. The bullets about boot constructors on the integration branch refer to code I did not read.

## 4. Calls and Pair

- SelectedUpper (SignLogRetainedSuccess2752 18): there is v with Pair (regs v), Completed (parent l) v t (h (query (parent l) v)) and Back (parent l) t 1. MATCHES Calls, with the Pair conjunct added as the Pair note says.
- FinishAt (SignLogLowerReturnEnd2752 36) takes the hash h; the none branch is the three register and PC equations; the some branch is Won and SelectedUpper. MATCHES.
- callbackPairKept (Pair 38): Completed and Pair at v give callbackPair out = callbackPair v. StageReturn.draw (84), Retained.pair (95), KeptHead.draws (102). MATCHES. The address arithmetic in the note (bases at or above 0xc0000, base + 32 at most 2^24) is inside a proof body I did not read.

## 5. Order and Last

- Retained.ownerPair (Order 106) and KeptHead.nextPair (167) are verbatim as displayed in the note. mask_zero (45, for j < 64), pack_read, pack_order, ownerDir, directionZero, directionTwo, directionOne, lowerOrder are present. MATCHES.
- Retained.last (Last 51) is verbatim as displayed. topNodeIndex (31): for r < 412 the node index is 2 below 256 and 3 otherwise. Recomputed: (u+512)/256 is 2 for u < 256 and 3 for 256 ≤ u < 312; (u+100)/128 is 3 for 312 ≤ u < 412. MATCHES.
- The profile values of repeats plus one (8, 9 minus parity, 8) are used through the hypothesis picks of lowerOrder; I did not evaluate the tables.

## 6. Birth

- mergeWords (Birth 42) and PairWriteAt (51) are as described: two states, a modulus, header, memory 0x2008, callbackPair, a Record for the actual request reply, and X the packed cell at the slot. pairParent (73) is verbatim. mergeCircuit (82) and mergeFold (100) are the two specializations. rowFit (108). MATCHES.
- Comparison paragraph: StoredTag, recordTag, cachedTag, StoredTag.value (SignLogRetainedTags2752), and Compared.matched (69), whose proof starts with the case pathMod = 1 closed by simp. MATCHES "a modulus of one needs no comparison evidence".
- The closing caveat (write lemmas consume evidence of the actual write) MATCHES: PairWriteAt and Compared are fields of WriteTable.

## Not checked

- Lean build, axiom report, time and memory.
- Proof bodies in Edges, Pair, Order, Last, Birth.
- The ten later notes and their modules; the integration-branch boot constructors named in Root.
- Joined's definition (SignLogProducerJoin2752 48) against the verifier, and selected_of_joined.
