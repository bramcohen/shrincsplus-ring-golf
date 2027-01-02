# Three simultaneous residual bounds (R.13.7)

Work at the generic installed direct rows, so the result specializes
both before and after the paidBase migration. Keep the same d, hb, Q,
sites, back and readout u throughout. Fix inside, message coverage,
DirectAgreement and ReadoutRanks for directCache at that agreement,
IssuedEvidence, and the size equation for the unusable complement
with mass ε. Use ReleaseConsistent at u from NonceUpperCriterion2752.
For the link event take the path certificates from NonceLinkReadout2752
and the off-usability exclusion, with Q - 6 ≤ 2^127.

Write B for installedDraw, tr for runTrial, π for Physical.projection
using PoolReadout.split, identity, shuffle, seed, cover sites, raw,
u.index, hb and Physical.compute PoolReadout.secret. Use the single
place count Kc = Population.places π (marked π (clearIssue tr)).
Then grid_population_residuals asserts all three inequalities:

* hI_pop with (card Ω * (2^128 * 2^128))/2^1500 and the
  119808 floorQ multiple of the total of Kc.
* hKb at each ω, bounding 119808 times the sum of Kc over both
  halves by the star sum plus 119808 times the middle sum plus
  3115008 * 2^40 * (2^128 * 2^128) * ind (¬ B.usable ω).
* hL_pop with (card Ω * (2^128 * 2^128)) * (6 * (Q - 6) * floorQ^2),
  where the subtraction is natural before casting.

Extract the upper basis and rows once from upperRows_iff. Build
directCache from the given agreement. Use inactivePopulation with
this cache, the same readout destination, secret and coins, directScan
and the size equation, projecting its first conjunct. ReadoutRanks
only gives ranks under inactivity. The unkept first place of a
clear issue is inactive by the trial retention lemma inside
inactivePopulation. The stronger winner RankEvidence can always
supply these ranks by ignoring the additional inactivity proof. Its second
conjunct is an aggregate and cannot establish the pointwise hKb.
Instead use cacheOfSupplier with the very same upper rows, then
cacheGrid with the same destination, secret, coins and issued evidence.
runCopy on that grid gives CopyData for this π and clearIssue tr by
reduction. Apply WalkGates.drawCharge_at independently to each ω.
Finally apply the local pool theorem of NonceLinkReadout2752 with
E = Rows T a D R and N = Q - 6, on the very same B.usable and L.
No independence between the three events is used. In the winner
application the first three evidence fields are supplied by the
winner construction. The release condition and adaptive link cover
remain substantive producer obligations.
