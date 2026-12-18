# First use at the terminal comparison

This addresses the tail of the conditional calculation in [Spectrum](Uniform2754ChainRimPostLagSpectrum.csv). It does not provide the earlier history transfer.

## Residue support

After translating the target site to zero, a helper has two child sites. Directly comparing its children and grandchildren against the target and its sibling gives three bands. For a sibling to the left, each band consists of h, h+1, h+2 for h in {511,1023,1535}. For a sibling to the right, add one. Exclude the central helper, and exclude a direct sibling arrival when paying for the additional repair. The [integer test](Uniform2754ChainTerminalReview.py) enumerates every position and first direction.

At a fixed ten-bit target prefix, let z=2^(33−j), for j from 24 to 27. The remaining displacement r is between 0 and z−1. Even r gives the sibling on the right, odd r on the left. Consequently the union for one band is precisely [h+1,h+z+1], contained in the wider interval used in the exposure calculation. This tests support regardless of any bias in the remaining displacement.

## Coefficient comparison

Assume that the center count z₀ and the heat budget J are already fixed. Take n=q−z₀. For a noncentral label i let its ordinary cost multiplier be bᵢ, with at most J multipliers equal to g and all others one. Here g is four for the guard alone or eight for the joint event. Suppose the labels first used at this endpoint can be charged by replacing bᵢ with bᵢ+pᵢ, pᵢ nonnegative. This assumption requires an upper bound valid on the contributing paths including any filtering, or a positive unnormalized decomposition before filtering.

Write Cₖ for the normalized coefficient of minimal off-center covers of size k. The total is bounded by the sum over k of Cₖ times the elementary symmetric polynomial eₖ(b+p). Each minimal cover needs at most eight off-center labels, one private bit per label.

For a fixed set S of m labels paying the increment, the coefficient of the product of pᵢ over S is the sum over k≥m of Cₖ eₖ₋ₘ(b outside S). Its maximum occurs with min(J,n−m) multipliers g still outside S, by coordinatewise monotonicity. Multiply this maximum by (q/β)^m and take the maximum over m from zero through min(n,8), giving V. By expanding the product, the entire polynomial is at most

    V ∏ᵢ (1 + β pᵢ / q).

This establishes the terminal formula for any β>0. When a label can first be used either at an earlier step or here, charge its increment in exactly one position. The product with the sum of the corresponding increments per label enumerates every such assignment. It needs no independence between the resulting exposure events, provided the coefficient comparison holds uniformly for each prescribed assignment. The remaining mathematical work is to prove those physical comparisons, including earlier releases and the synthetic right branch.

The check uses β=2 and recomputes every terminal coefficient by multiplying integer linear factors. It compares with the floating-point table for q=4 through 28, both guard modes, and every center and heat count. This checks the local calculation only. It does not enclose roundoff throughout the full recurrence.

