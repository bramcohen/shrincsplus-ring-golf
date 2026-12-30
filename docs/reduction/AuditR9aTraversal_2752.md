# Audit of R9aTraversal2752.md (worker 17)

Sources only. Note read at 9b6e36c8e7 on bramcohen/astra-w17-r9a-owner. Lean read at the branch tip 87cc024891: R9aTraversal2752, R9aPresence2752, R9aDuo2752, R9aSearchInduction2752, R9aSearchBase2752 (statements, and the bodies named below). No build was run. No sorry, axiom, admit or native_decide text in src/R9a*.lean.

## 0. Verdict

The note's conclusion is now a Lean theorem on the tip. R9aTraversal2752.pickedPresence transfers owner presence between any two tickets picked at the same place, for any salts, and retainedIndexed builds the Indexed record of R9aIndexed2752 from it. The only inputs are the root equation, LogCap.BootProof.Returned, and one successful picked visit per retained place. That is exactly what the note's last paragraph claims. The projection step matches the Lean line for line. The 25 R9aSearch files that carry the paired induction were not audited beyond their headline statements.

This supersedes the status line of AuditR9aIndexed_2752.md, which said (correctly for f904999825) that transfer was not yet proved.

## 1. Headline statements

- R9aDuo2752: structure Duo (24) with common h, p, v, y and separate salts and digests. Starting x u w (46) with fields run (BothSeeks), held, offers, context, openings. startingOfReturned (56) builds a Starting at mask p h, the launch state under h, and carry ((S sk m sa a).r1 h p).2.2 from root, boot and the two picks. Traversal (72) is the proposition: every Starting gives pairBudget x.h x.p u w 666311421 (CYCLE_LIMIT − 33688580). MATCHES the note's "required comparison".
- R9aSearchInduction2752.pairedSeeksAcross (53): that budget from a Starting. R9aTraversal2752.traversal (31): Traversal, by pairedSeeksAcross.
- R9aPresence2752: Starting.present (29), ownerEval (54), Traversal.presence (63), Traversal.indexed (75).
- R9aTraversal2752: pickedPresence (37), retainedIndexed (45), planOfRetained (53), planOfRetained_failed (60, Iff.rfl, the original failed field again).

## 2. Projection to the actual visits

Body of Starting.present read (33 to 52). pairBudget (SignLogA5Budget2752 16) offers two alternatives for the pair of endpoints: both Typed, or both RetryCut at the owner.

- Both Typed: packed on the right gives a halted state within 84845 further steps; Issue.owner_result identifies it with the halt of the full run from ownerStart on the b side; issued is true. So the right owner is present.
- Both RetryCut: ownerCut on the left reaches the log PC; owner_result identifies the halt on the a side; log_not_issued contradicts the hypothesis that the left owner is present.
- The arithmetic 33688580 + 666311421 ≤ CYCLE_LIMIT is by decide. The sum is 700000001 and CYCLE_LIMIT is 2^36 = 68719476736 (ShrincsGolf/Parameters 52). Each side's own prefix from ownerStart is bounded by 33688580 in BothSeeks (R9aSeeks2752 45, 46).

MATCHES the note's third section, including the orientation (left is the witness) and that nothing outside the pair is assumed.

The point that makes this work is that pairBudget never mixes the alternatives: the two executions end in the same kind of endpoint. That synchronisation is the content of the induction in section 4.

## 3. Link to r0 and to Indexed

- ownerEval (54): r0 of S sk m sa a at h, p equals the owner evaluated under mask p h from the launch state under h with carry ((S sk m sa a).r1 h p).2.2. Proof is by restrict_eval. This is the link I listed as missing in AuditR9aIndexed_2752 section 3.
- Traversal.presence (63) rewrites both sides by ownerEval and applies present to the Starting from startingOfReturned. One detail: the Starting uses the carry of ticket (sa, a) for both sides, while ownerEval for the right side produces the carry of ticket (sb, b). The proof closes by exact, so it relies on the two carries being definitionally equal (r1 does not depend on the ticket). Consistent with the note's "independence of r1"; unbuilt here.
- Traversal.indexed (75): witness is the hypothesis live; transfer is presence applied to the witness ticket and (salt i, word i). The retained and active hypotheses of the transfer field are not used. So what is proved is the full "every picked ticket, any salt" statement, and Indexed.transfer is an instance of it. This answers primary's earlier question in the affirmative.
- root and boot are exactly the two non-ticket inputs I noted for fromReturned.

## 4. The induction (not audited)

The note's "Callback" and "Induction" sections describe a specialisation of SignLogA5Induction2752 to Duo. On the tip this is R9aSearch*.lean, 25 files, about 2000 lines, ending in progressAcross and pairedSeeksAcross, together with R9aOffer2752 and R9aReads2752. I read only the statements of R9aSearchBase2752 (startControlAcross, startBothAcross, startSeekAcross, ProgressAcross, initialBudgetAcross) and R9aSearchInduction2752 (SeekingAcross.run, progressAcross, pairedSeeksAcross). They have the shape the note describes: an empty book and zero cursors at the start, a rank, and a boundary relation carried under Held. The constants 666311421 and 33688580 are the same as in the A5 files (SignLogA5Induction2752 57, SignLogA5OwnerRank2752 68: ownerAllowance + 158869778 + 114772490 = 666311421).

Not verified: that neither the row numbers nor the saved mark bytes need to agree (the note's Callback claim), and the case analysis of the induction.

## Not checked

- Build, axiom report, time and memory.
- The bodies of all R9aSearch files, R9aOffer2752, R9aReads2752, R9aRanges2752, R9aMenu2752.
- Tickets.fromReturned, launchCounts, launchBank, admissibleAt, owner_startup, packed, ownerCut, Issue.owner_result, log_not_issued, restrict_eval.
- Whether BootProof.Returned and the root equation are available where planOfRetained would be used; no caller of planOfRetained was searched for.
