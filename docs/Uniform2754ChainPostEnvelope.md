# Prescribing later repair positions

This is a comparison between positive sums. It requires the local physical release and payment inequalities. It does not prove those inputs, and no projected saving is counted here.

## Local normalized coefficients

Fix a later miss at j+f. Let k be the depth of a token, i=f+k. Write p for the density excess of a particular primary label in units of 1/2048 at that token. If used, this excess must be its first such payment. A fixed injection from selected labels to a set S of specific tokens contributes its product of p/q times a coefficient Z(S). Other labels still use the ordinary row bound. For the comparison in [Envelope](Uniform2754ChainPostEnvelope.py), an ordinary token weighs at most

    a(k) = α(k) · (q + 4 + 6 [i=10] + 3 [i≤11]) · scale

by enlarging the available pool in PostPool to q. Here scale is 1/2048 through site 44, 1/1024 at 45 and zero thereafter. The three extra short labels in this formula are padding. Each primary label must have its baseline plus first-use excess covered separately, with a valid ordinary rate for every already activated label. The marked coefficient uses α(k)·q/2048 through site 45. As a result the price of one marked site after multiplying by p/q is α(k)·p/2048. Previous repair multipliers must apply to its actual continuation, just as for the ordinary terms.

For quota h=256 or 384 let an unfallen state be (b,p₀) with b<h. A token (k,x) is the unique half-open interval of its depth containing b. Retain x<2^k and, if p₀>0, require its left endpoint at least p₀. Advance to its right endpoint and set the previous threshold to b+1. This is PostGrid with unit stride and depletion discarded.

We seek Z(S) ≤ B·∏ C(k) over prescribed tokens, simultaneously for every S. For S empty let Z₀ be the ordinary path sum. Let A(s,e) be the sum of all ordinary prefixes from s ending just before token e, times the marked price of e. Compute A and Z₀ recursively by adding, for each legal edge e, its marked coefficient in column e and the ordinary price times the child vector. At the quota, Z₀=1 and A=0. Define

    H(s) = max(Z₀(s), max_e A(s,e) H(right(e),0) / C(depth(e))).

For nonempty S, the first prescribed token is fixed by its smallest right endpoint, since every edge strictly advances. A tie is impossible. Sum all unmarked prefixes to that first token. After it, dropping the previous threshold for just one transition is an enlargement. The remaining fixed S has one fewer element. Induction proves the bound. No sum over possible first prescribed tokens is needed in H because S is fixed. Subsequent summation over injective assignments is necessary.

For an active grant use H256. For an ungranted test with no prescribed right marker, pay H384 + a(0) H256. With a prescribed right marker pay the marked depth-zero coefficient times H256/C(0). The two cases of prescription are exclusive for fixed S, so their maximum is sufficient.

## Coupling to a whole history

At a particular marker, sum C(k) p/q over every eligible position at every eligible later slot, using the count in [Support](Uniform2754ChainPostSupport.md). Add this to the label's other first-use choices before multiplying across labels. Dropping collisions between assignments now only increases the sum. The ordering is important. Applying the prescribed-set bound after collapsing all compatible sites to their largest price would lose the multiplicity.

[Required](Uniform2754ChainPostRequired.py) computes the charge with at least one positive later fee in a given range. If M is the ordinary positive block and M₀ suppresses the specified base and activation prices, split at the first affected word into (M−M₀) times the unrestricted suffix and M₀ times the required suffix. The terminal required suffix is zero. Subtract before taking the tagged maximum, including the grant carried into a following word. In the no-middle model this range begins beyond the final prefix word. [Increment](Uniform2754ChainPostIncrement.py) additionally distinguishes products using a new marker payment. For previous value x without new use, increment z, original factor a and extra b, propagate ax and (a+b)z+bx. The positive channels are maximized separately. This charges only the new part.

Split the extra price into assignments with some exposure at f=10 and those using f≥11 only. In the first part require the f=10 test and allow all exposure dates, overpaying for some schedules. In the second part require a test at f≥11 and exclude every exposure at f=10. This is an upper comparison, not an equality.

## Numerical comparison

[Menu](Uniform2754ChainPostMenu.py) uses C(0)=1, C(1)=1/2, C(2)=1/8 and C(k)=0.05 at loads 4–20 or 0.075 above 20 for k≥3. The assumed upper multipliers α are 1 for f=10, 1.2 for f=11 and 1.933 otherwise. This is the no-middle case. At f=10 there is no preceding post miss. At f=11 only one earlier post slot can contribute, assuming the lag rule. For longer gaps the proposed 1.2·1.1⁵ is below 1.933. These are hypotheses. In particular this does not establish the interaction with previously selected markers, late truncation, the earlier discharge rule or the required physical rate for subsequent uses.

[Maximum ratios](Uniform2754ChainPostMenus.csv) retain the most expensive relative comparison for each load, activation flag and early/late class. All 14,100 tests passed in floating arithmetic, with the largest ratio 0.968811 rounded up. A ratio below one is favorable. This comparison tests whether the old tariff can multiply the added first-use factors. It does not bound their aggregate cost. No additional savings are credited.

## Free positions

[Free](Uniform2754ChainPostFree.py) lets a named positive-depth assignment choose between paying C(k) for each compatible position and paying D(k) for all positions together. For k>0 choose D=0.8 at q≤20 and D=1 otherwise. Keep k=0 fixed. Drop restrictions on the actual positions only on the free branch. Since the free envelope covers all positions, it is enough to pay min(number of compatible sites times C(k), D(k)). Retain the threshold max(0,left endpoint)+1 after a prescribed token, since any predecessor probe covered by it is at least its left endpoint.

For m remaining prescribed labels, let F be the largest normalized single-token continuation over fixed tokens, and U the largest normalized sum over positions of one depth for a free label. Compute both from the same A rows as before against H at m−1, dividing by C and D respectively. If at least one position is fixed, at most one fixed token can be first, and at most m−1 free labels can be first. Otherwise at most m free labels can be first. Hence use max(F,U)+(m−1)U. The right-marker exception stays fixed and is handled separately. This induction avoids assuming that each free label can be first only once across all locations.

The [grouped local tests](Uniform2754ChainPostFreeMenus.csv) pass all 14,100 cases conditionally, largest ratio 0.963722 rounded up. The two rates do not by themselves imply a small aggregate price.

## Aggregate pilot after correcting the circular support

At load 20 alone the fixed-site calculation adds 723.797 μG through the first band and 442.312 through the second. The grouped version reduces them to 28.713 and 58.625 μG respectively. These are incremental stress estimates. Even the improved total 87.337 μG for one load would exhaust a large fraction of the available margin across all 25. The estimate allows an exposure at any later date in a group if one fee in the group is positive. A tighter comparison should preserve which particular dates have been paid. Do not extrapolate this one load linearly. Earlier results obtained before the circular support correction are void.

To reproduce, use the Sum environment from the [contact note](Uniform2754ChainRimPostLagContact.md), with LAG_SUM=1 and LAG_JENSEN=1. Compile via Uniform2754ChainPostIncrement.py with the binary path as argument. For each band generate derivative20.csv with Uniform2754ChainPostRequired.py using POST_START=10 POST_LAST=10 and POST_START=11 POST_LAST=20 respectively. Use separate empty output directories. Run Spectrum.py with the binary on that same directory, POST_MENU=1 and the matching POST_START. Leave POST_STOP at 20 for both. The first band is deliberately overcharged as described above. POST_FIXED=1 selects the fixed-only alternative. Use column four of the five reported nonzero-beta minima.
