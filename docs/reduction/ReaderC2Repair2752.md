# A replacement for Catch C2

At 7eb999adb9 use the binders and local lets of
Uniform2752ReaderInputs2752.RemainingReaderHypotheses unchanged.
Exact constants by definition in ReaderService and the action table.
This is a sufficient interface for a joint choice of proj and S.

For i = (ω,r,t) define B i to be exactly the left side of budget,
including the star term. Choose fee ω r t = B i. Retain the event η
required by the walk. Require B i = 0 and ¬η i off tag (for the live
construction expand the unusable branch of each count using h_usable_tag).
This gives idle by substitution and budget by reflexivity.

Replace only hfee and hη by the following sufficient data, for EVERY
b₀,b,i with gridTag i = some b. Use s,g,u exactly as in hfee. Write
C for the first projection of its erun and c for C with otherBad false.
At suffix index j use the actual input to act for tick u.2.2 c (idx j).
Let A contain present unframed asks that are padding or uncached.
Let V be the subset actually reaching a free desk bid (exclude Form).
Use the common priced row 7 desk of PR 580, with one target set L per
visible key, fixed across all copies. Require

    B i ≤ (A.card : ℚ) * floorQ
    η i → signal g C ∨ ∃ j ∈ V, u.2.2 (idx j) ∈ L (key j).

The key must be the one seen after the actual stripping and proposal
wrappers. Require the row 7 incidence bound at every such key. No
existential choice of a different desk after fixing the copy is allowed.

Proof. In act the absent, framed and nonpadding cached cases pay zero.
Padding precedes the cache test. Padding and uncached Form pay row 6.
Other uncached asks pay row 7 because 1 ≤ e+1. Both rows pay floorQ.
Sum over Fin ((Q-2)-4), rewrite the filtered constant sum, and commute
castQ with the sum using nonnegativity of each summand. Apply monotonicity
to the first bound. This is hfee, including the empty suffix. For hη
keep the signal alternative on C. Otherwise use j as suffixHit witness
on c and rewrite the mark by mark_of_bound. This supplies precisely
the two arguments passed to the suffix bill. If retaining installedFee,
sandwich it between B i and the same counted fee instead.

No default zero-fee assertion is used. The count inequality, joint target
coverage, compatibility with S and the other population fields remain
gaps. A padding tick pays a fee but gives no mark.
