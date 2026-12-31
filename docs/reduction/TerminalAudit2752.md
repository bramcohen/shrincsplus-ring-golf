# First pass on Terminal and rounded checkpoints

| ID | Stage | Owner | Evidence | μG | Layout B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.TA | 2 | astra-w17 | Source audit and exact arithmetic below | 0 | 0 | 0 |

All costs are incremental for the audit. No Lean build or price change.
The WindowProduct argument itself is outside this review.

## TerminalRow at 1750db788d and TerminalRate at 5ea0102804

Read Uniform2754ChainRadiusProofJointShiftLightSixRun at cee444f0a,
especially lines 100–149. The upstream sources agree at 2f0a9998a,
which adds Uniform2752TerminalRow. Related file suffixes below extend
Uniform2754ChainRadiusProofJointShift.

| Claim | Verdict | Note |
|---|---|---|
| Exit coordinates | Pass | LightCache.CountFee in the Later context takes Bool then ℕ and returns ℕ. Finset product with range (q+1) gives exactly 2(q+1) distinct pairs, including both flags at q = 0. |
| Basis expansion | Pass | For s ≤ q, (a,s) is in exits. At that pair the factor is 1 and all other factors are zero, so the weighted sum is F a s even when the fee vanishes. |
| dot_exits | Pass | Fused.sumTo_eq uses range, excluding its upper endpoint. The s loop thus ends at k+n. Under hk both true and false fees expand at each s. Distribute each rate, add termwise and swap the finite s and exit sums. |
| lineCost | Pass | The guard w.k+w.x+n ≤ q implies w.k+n ≤ q. On failure each term is zero. On success neither power nor M (lane q n e) depends on the exit. Distribute and swap e and exit sums. |
| terminalRow_eq | Pass | countRun fixes i = h and j = true, passes incomingWord u b q w as M and sums n from 0 through q. Swap n and exit and factor the fee. This uses natural number operations even at zero bases or exponents. |
| TaggedCount | Pass | Replace only the left side for each k,x,y,z in Fin (q+1) with total ≤ q, ty,tz in Fin 4 and h in Bool. Keep y = 0 ⇒ ty = 0 and z = 0 ⇒ tz = 0, the window ⟨k,x,y,z,0,ty,tz⟩ and right side G h k. Different local windows can still require distinct rows. |
| Physical comparison | Pass with stated limits | runUpper needs u ≤ 64, b ≤ 7, q ≤ 6 and valid w q. taggedCountLe also has 3 ≤ q and tagged q w. Neither bound follows from linearity alone. |
| dot_unit | Pass | For t = (a,r), at s ≠ r both products vanish. At r precisely the term with flag a survives. Membership r < k+n+1 is equivalent to the exitRate test. Even a legal exit can be absent, e.g. k = n = 0, q = r = 1. |
| rate and arrival | Pass | rate selects cachedLine for n ≤ 5 and upperTotal otherwise, both with e and n−e, flags i,j, index s and flag a. No q or other window field occurs at fixed arguments. Age.incomingWord unpacks capCode with capBase, both taking w,u,b,q. Lane.lane uses e+(q+1)(n−e). This preserves the full arrival input. |
| rateRow_eq | Pass | Same guard, powers (den u b)^(q−n) and (16·radix b)^(q−(w.k+n)), n ≤ q and e ≤ n. Replace dot by dot_unit using k = w.k, i = h, j = true. No interchange of different k values is justified or needed. |
| countRun_rateRow | Pass | Rewrite each basis coefficient in terminalRow_eq. This specifies exact values without a claim about evaluation time. |
| Snippet scope | Context needed | Use the SixRun opens or qualify names. Window is Paired.Window. In particular radix is Paths.radix (Alias29Paths), so the two opens Paired and Finset alone in a fresh file omit Paths. Uniform2752TerminalRate on the pilot branch already opens Paths. |

## WindowRounding at 53f9e24df5

Checked Uniform2754BlockFoldGeneric at cee444f0a and the row APIs in
Uniform2752WindowProduct and Uniform2752WindowProjection at c810fb670.

| Claim | Verdict | Note |
|---|---|---|
| Signed RoundsUp counterexample | Pass | Line 150 quantifies over every vector. With 50 significant binary digits including the leading bit, the spacing on [1,2) is 2⁻⁴⁹. In grid units 1+2⁻⁵¹ is 2⁴⁹+1/4. Taking the ceiling gives 1+2⁻⁴⁹. At −1 the rounded value minus the original is −3/2⁵¹ < 0, checked with exact fractions. |
| Signed tests force equality | Pass for a linear row | At coordinate j, testing the positive unit gives Mⱼ ≤ Nⱼ and testing its negative gives Nⱼ ≤ Mⱼ. No such identification of individual actions is claimed for a maximum. |
| Covers and cover_best | Pass | Choose the maximizing concrete action at x by exact_selector. project_row groups the univ sum by π, including empty fibers. Use one witness c for that x and action, multiply each comparison by V s ≥ 0, sum and apply row_le at π x. Extra stored actions can only increase the maximum. |
| Per-exit witness fails | Pass | On two states with identity projection use (1,1) and stored alternatives (1,0),(0,1) at each input. Each coordinate is covered separately. At V = (1,1) the values are 2 and max(1,1) = 1. |
| Reach base and step | Pass | Lines 29–31 give Vle at nil and an existential intermediate U at cons. Pull nil back at π x. At cons compose cover_best with the stored Step at π x to use U ∘ π as witness. |
| Nonnegative checkpoint | Pass | At each stored state there is a stored action by Nonempty C. Its row sum is nonnegative by nn and hv, at most best by row_le, then at most U by Step. This includes states outside the image. Generalize V and recurse with U. Concrete coefficient signs are unused here. |
| Initial bound and final charge | Pass with stated limits | For a smaller concrete seed, reach_mono_left requires Mono at each label, supplied by best_mono with nonnegative concrete coefficients. fold_bound also needs this and nonnegative weights on start. No numerical cap or coefficient bound is established by the transfer. |
