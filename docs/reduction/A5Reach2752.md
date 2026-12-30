# What the capped signer needs at a paid visit

At w2-a5-integrate 8a234639ff and its ancestor astra-w19-a5-permit cc62822f8b the A5 cover already has a Lean proof in SignLogA5Actual2752. This is a source audit. Compilation is a separate check. Fix sk, m and h throughout. Write z for initialState SignerLog.sub .sign (sk,m), F for 2^25, D for 2^21, K for 15, and P for evalWithAnswerFn h (Top.root Top.scanFull sk).

## Return and selection

If P = some p then there is a tree with LogCap.BootProof.Returned sk m h p tree (SignLogIndexedBootProof2752). Its PC is 0x1010, x10 is nonzero, Chosen holds for z and mark p, chosenPair is p, LOG is zero, words 16 and 24 agree with z and BootSpan holds. For some n ≤ 4416094483 and query list qs, Prefix and TracePrefix from Entry.treeState z to that same tree hold for n with stop either, the latter with qs, and every q in qs is common. An arbitrary later occurrence of this PC would be insufficient.

Indeed beforeTip gives the live call, leaf builder and initial seek on the installed image. sign_full simulates both passes. commonSim transports the ordered calls of the restricted simulation using scan_queries, and the return postcondition and root_narrow identify the pair. Composing these stopped prefixes gives topAgreement, whose returned theorem identifies the first return with both the priced run and the traced one. This argument already appears on both branches.

Take v = evalWithAnswerFn h (startup sk m). It is CapIssue.atScan z h by evaluation of bind and pure. For the same tree we obtain Started sk m h v, ScanB z tree h (mark p) [] 0 0 v, SelectedB z tree v h (mark p), and PaidProgressB z tree h (mark p) (visit sk m). To retain the exact state, use Returned.boot and boot_before_scan to move BootFrame to bootRun. The two root bounds give both quotient bounds. Together with the frame and BootSpan pads they give Carry. boot_front gives the scan, with empty history by length, and identifies its calls with those already proved common. The bank survives by first_mem. Apply selected with owner_startup and Started, then paidOfSelectedB.

In particular for each ScanB at fs,i,j,s and place q selected by selectPhys (mark p) fs a with Paying s u i a q, set a = answer z h i and T = (program v).S (saltAt z h i) a. Reached h T q (SignLogTargetMatch2752) asserts Clean on s3 at top q.2.2.2, s2 at suffix q.2.2 after r3 succeeds, s1 at branch q.2 after r3,r2 succeed and s0 at leaf q after all three succeed. Each later input is the preceding result's payload. Clean means every call is permitted at that address. This follows by projecting selected, which uses physicalLaunchGoal and launchVisit. Started.result transfers the outcome. Blanket startup memory equality would fail even at j=1 since ScanAt.paid reads 1 at 0x18d8 while startup reads 0. This conditional observation makes no existence claim for a retry on any particular h.

For P = none retain the flag in sign_terminal. Use liveCall.finish on its terminal and saved witnesses. The resulting PC is the return PC and the flag for none is zero. Compose commonSim with beforeTip as above and use CapIssue.top_miss on the prefix. sign_full alone drops this negative flag.

## Two continuations

ScanAt.live says j < K and i + D*j < F, hence i < F − D*j, and ScanAt.bound stores this latter limit in x26. A failure continues in ProgressB only under Active (i+1) (j+1). It prepends the actual failure and preserves ScanB. On success the conclusion is Succeeds within 2839000000. This is enough for installedActualCover. It gives no bytes on success and asks nothing of an inactive failure.

VisitsCap in SignLogCapIssuance2752.md is spelled CapIssue.Paid in SignLogCapIssueLoop2752. For n < F, k < K, i = F−(n+1), j = K−(k+1), take top tree tag, Arrived z h s, ScanAt z tree h tag fs i j s, selection of q with a = h (SaltWire.index z h i), Paying s u i a q, and Steps im (reply s a) r c u with c ≤ 413. The conclusion is

    Issued.Path h im True (fun w => ready z h top n k w ∨
      Issued.Issue sub wire (accepts h m pk) (salt z h n) a w) u.

Here ready requires Arrived and a top-related Ready at F−n,K−k. This S11 statement requires actual paths including closed failures and a verifier suffix. An exit equality cannot supply it. In particular on an inactive failure the A5 implication has false antecedent even for i=14,j=14. The successor would have 15 payments. This refutes using the A5 implication alone as the path witness.

For the exact tree above specialize top to equality with tree and mark p and pk to packetKey h p. A sufficient remaining interface consists of RowSupply and PaidHalt for that top. The former gives Rows to Cut for each Pay. The latter supplies the packed salt and successful verification only at an arrived HALT with no earlier cut. Apply PaidHalt.finalOutput with tailLoaded. In paid_rows the successor indices simplify to F−n and K−k. Take the first cut, append the prefix to the past in the live case, use rejectPath in the closed case and use FinalOutput at a successful halt without a cut. This gives Paid. The initial ScanB projects to Ready at atScan, and pair_key identifies the generated key, so issue_key_rows applies with the miss proof above. The physical row and successful output producers remain separate S11 obligations. Neither is an assumption of installedActualCover.
