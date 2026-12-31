# Audit of SourceLean2752.md (worker 23)

Sources only. Note (263 lines) and Lean read at the tip 73323cc22b of bramcohen/astra-w23-source. Lean: the fifteen modules the branch adds over 1b346f719, SourceTopLoss, SourceWalkGrid, SourceTicketSupport, SourceTicketLinear, SourceWalkArithmetic, SourceMoments, SourceWalkExact, SourceWalkReceipt, SourceWalkEquality, SourceTargets, SourceWalkSparse, SourceRowContent, SourceContentProof, SourceTicketRelation, SourceTicketFresh (suffix 2752; 1,239 lines). Statements of all fifteen were read; proof bodies of TopLoss, WalkGrid, WalkReceipt, Targets and parts of Moments and TicketSupport were read. No Lean build was run. No sorry, axiom, admit or native_decide text in the fifteen modules.

## 0. Verdict

The fifteen module descriptions in the note MATCH the statements. The numerical content is unchanged: retain_of_numerators (SourceTargets 45) proves the retained sum is at most 1136 + 123/1000 from two hypotheses, DirectNumerators (26 rows) and WalkNumerators (69 rows), and neither is proved or instantiated anywhere in src at the tip. Everything else in the chain down to those two is a complete proof term. The note says the same ("the row evaluator comparisons and the certificate checks remain distinct work"). Allowance, not a proved bound, for the retained 1136.123; A4 at capPlan is unconditional.

## 1. A4 (SourceTopLoss)

source_top_loss (11): for every sk, the probability that capPlan.lost returns true is at most 717 / 2^142. The whole proof is plan_lost_bound capPlan narrowPair sk (capPlan_model sk) (Top2752LostBound 846, SignLogCapTail2752 555). No hypothesis. MATCHES "A4 needs no additional collision hypothesis".

## 2. W3 (SourceWalkGrid, WalkExact, WalkReceipt, WalkEquality, Targets, WalkSparse)

- sourceCuts (WalkGrid 24) is settingsAt t for t.val ≤ 18 (q = 6 to 19 in the range used) and cuts20 to cuts28 above. WidthRows (37) is over t with 6 ≤ t.val+1 and i : Fin 3: 23 · 3 = 69 rows. MATCHES.
- source_joined (40), proof read: joined_eq_sum at low loads; joined_large, entire, flightUpper, check_grid, ready_grid above; then glue with widthTicks and ticks. source_walk (54), proof read: measuredBound, zero at q ≤ 2, paidThree, paidFourOnce, paidFive at 3, 4, 5 each closed by decide +kernel, and refinedSum. MATCHES step by step.
- refinedSum (RetainRefinedCapsProof2752 46) is 114847216979 / 10^9, and 114.847216979 ≤ 117.578906. MATCHES.
- WalkExact: factor (25) is the product of advanceUnit at unit 1; unit_eq (29) is H = a(b) U(b) for 1 ≤ b ≤ 7; mass (51) is the recurrence B with value 0 at b = 0 and b = 1; forward (61) proves ForwardBound; total_eq (80). MATCHES the displayed recurrence. The note says B(1,F) = 0; in Lean mass 1 F is 0 through the else branch, and mass 0 F = 0 as well.
- WalkReceipt: positive_unit (25) holds for every load, by six applications of populationUnit_step and positivity of 2^192 · rowUnit; proof read. Budget (40) is widthTotal t i z · 10^9 ≤ widthTicks · (widthDen · H). MATCHES the displayed comparison. receipts (59) gives WidthRows from 69 bounds and 69 budgets.
- WalkEquality: exact_step (26), charges (38), width_eq (78): widthCost equals widthTotal(total) / (widthDen · H) for every S. MATCHES "for every threshold function".
- Targets: firstLimit (20) is the natural quotient described as M; first_budget is Nat.div_mul_le_self, proof read, so the budget holds for M with no table. directLimit (29) is pairTicks · 2^512 / 10^6 in natural division and direct_budget proves the cap. retain_of_numerators, proof read: retainOfCommon with direct_budget and source_walk (receipts firstLimit walk first_budget). MATCHES.
- WalkSparse: multiplier_eq, sparse_mass (for q ≤ 28, b ≤ 7), sparse_total, sparse_width. MATCHES. The remark that the older exactTarget floors before multiplying and so cannot exceed firstLimit has no Lean statement here. NOT LOCATED as a theorem.

## 3. Z (TicketSupport, TicketLinear, Moments, TicketRelation, TicketFresh)

- Triangular (TicketSupport 17): x n s j = 0 when n < s or n < j. cooked (57) is for arbitrary fuel, h, k. front (121) and rear (126) cover initialRows and finalRows. MATCHES "without unrolling 521 calls". Fuel 521 is in the source as Uniform2754ChainRimGuide fuel7 and fuel8, and in WarmCook2752 and RetainRearProgram2752.
- PreservesAdd (TicketLinear 17), cooked (44), scalar (75), early and late. MATCHES.
- Moments: trim (12) and row (16) are as described; tail_read, trim_read, row_read (34, the strengthened induction over b); ledger c is row (29 − c) of the lookup of candidate78; ledger_eq proof read, it is row_read at b = 0 with a reflexive prefix; tick uses up (2^74 · entry) (denominator i); tick_le and tick_covers give minimality and coverage. MATCHES, with no digest or length hypothesis.
- Counts recomputed: with n = 29 − c for c = 0 to 5, Σ n = 159, Σ n(n−1)/2 = 2,036, Σ (n−1)n(n+1)/6 = 18,815. MATCHES all three.
- TicketRelation: Compatible (17) has sum over Finset ℕ and scale; iterate, cooked (31), layer (64), PreservesAdd.layer (77). TicketFresh: Ordinary x y is x = y and zero degree-zero slice; compatible; step (34) pairs lateI with steady; decompose (54) is x = chargeN (x 0 0 0) oneTicket + tailPart x for Triangular x; rear (66) is the stated decomposition for any list l, any Triangular x. MATCHES.
- "The histograms and moment table modules omitted from git must be supplied by the queue" is a statement about files absent from the repository; I cannot check it.

## 4. Row content (RowContent, ContentProof, script)

- content (RowContent 8) is the gcd fold starting from 0; divides (12); dot_scaled (22) has g · dot(P, V/g, n) = dot(P, V, n) under divisibility, which includes g = 0. content_mass (ContentProof 52) and content_score (81): scoreContent equals total. MATCHES "without a slack term".
- Script. I read docs/reduction/scripts/SourceRowContent2752.py and listed its transitive imports (20 modules; only two contain file writes or process launches, neither reached with these arguments as far as the run showed), then ran it with python3 -I -B in a scratch copy with the Lean files it parses. Results: load 6 prints "6 16 17199 10050" in 9 s; load 9 prints "9 16 103704 57038" in 15 s. SHA-256 of the two lines with final LF is c5acede6d8480f99dbf317df8d1c1f1687cbd7ba8bd61289cb21c21f9551d81d. MATCHES the counts and the hash exactly.

## 5. WalkArithmetic

up n d = (n + d − 1)/d; up_le (iff, d > 0), covers, nested (up (up n a) b = up n (b·a)); Dyadic with signed exponent split into num and den; check is the stated iff; add, mul, rounded. MATCHES the paragraph on dyadic checks.

## 6. Table of estimated kernel times

All ranges are stated as planning estimates. Nothing to check against.

## Not checked

- Lean build, axiom report, time and memory.
- Proof bodies of WalkExact, WalkEquality, WalkSparse, ContentProof, TicketLinear, TicketRelation, TicketFresh and the inductions in TicketSupport.cooked.
- W1 paragraph (six Stored facts, the M(b+1) recurrence, denominator 2^192 L1): no module on this branch is cited for it and I did not look for one.
- SourceReview2752.md and WalkReceiptCorrection2752.md.
- The 69 and 26 numerical comparisons themselves.
