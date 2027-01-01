# Ordinary sites for the middle-date book

This addresses rows 3.3.2.2.1.2 and 3.3.2.3.13–15 of the heavy census. The intended fields are GridSites in HeavySiteOccupied, the geometric and family fields of PolynomialSites in HeavySiteCoverage, Tips.Grid35 in HeavyEqualGrid2752.lean (line 39), LateSites in HeavySiteLate and LastBook in HeavyLastForest, all on `bramcohen/astra-w20-heavy` at `aa5d12e5ad2777f3b95c7c49684725282de264ec`. Use the ordinary summand in [HeavyCommonPicks2752](HeavyCommonPicks2752.md). Fix a representative target path p and first date j in [26,36).

## An injective dictionary

At each later date t let b be the natural value of the complement of p.dir t and let F be the frame (Cover.outer p t, false). Put

    o = 4 (p.site t).val + 3 b
    y(i,z) = (2^i o + 1024 + z) mod 2049.

Use integer remainder, taking the representative in [0,2049). By [Sibling](../../src/Alias29ContactsRepair.lean) and [outer](../../src/Uniform2752InteriorFoldCover.lean) the frame origin is o modulo 2049, since both steps use b. In [orient](../../src/Alias29Geometry.lean) the false branch subtracts the scaled origin. Hence F.atSite i y(i,z) (1024+z). Give the site role marker t i. Its date is t+2+i by [Role.date](../../src/Uniform2752InteriorBandEdges.lean).

On 0 ≤ i < 8 and 0 ≤ z ≤ 2^i the map (t,i,z) to the full site is injective. Equality of roles first gives t and i. The remaining congruence forces equality of z since both coordinates lie between 0 and 128. This uses the role even when the same point is visited at two different ages. Direct and outer sites have other role constructors.

## Polynomial dates

For j < t < 36 take all [valid keys](../../src/Uniform2752InteriorBandIntervalKey.lean) except [removed](../../src/Uniform2752InteriorBandLoss.lean). Insert the sites above and let S be their image. On S read the unique inverse key. Extend it by (0,0) elsewhere. The inverse equations give GridSites.valid, inj and cover. The chosen role and the frame equation give role and positions. At 35 the only deleted keys are (7,0) and (7,128), so every site of S passes Grid35's exclusion.

For the pre-36 port map, send direct and outer to the two left ports and a marker to its right key. Use a single direct site and a single outer site per date whenever the corresponding live test in Singletons holds, with points siteD and siteO. Include no other ordinary sites with root t. Then the port map is injective on sites of that root. The key bound and formula for y are precisely [Shows](../../src/Uniform2752InteriorBandFanout.lean), since origin is o. At earlier dates t < j only the two left ports are needed.

Given the polynomial at t, define markers by family key S and the coefficient there by Later.coeff on shape key U. Equal image subsets have the same recovered keys, hence the same shape and coefficient. Set the singleton coefficients for direct and outer to one, with zero elsewhere outside the marker family. These cases are disjoint since S contains only marker roles. This construction leaves the numerical polynomial, positivity and donor bounds as separate obligations.

## Forest dates

For 36 ≤ t < 44 use h = 44−t and [forest](../../src/Uniform2752InteriorBandLateForest.lean) h b. Every occurring mark satisfies 0 ≤ i < h and 0 ≤ z ≤ 2^i. For h = 1 the sole mark is (0,b). For larger h start at tree 0 0 h. At a recursive node tree i x n use the invariant i+n=h and 0 ≤ x < 2^i. The immediate marks have coordinates x and x+1. The recursive starts 2x and 2x+1 are strictly below 2^(i+1), and join only takes unions. At n = 0 the family is empty. This proves the bounds by induction.

Take the dictionary on the union of occurring marks. Extend name arbitrarily off that union, for instance by the image of (0,b), which occurs at height one and in the immediate two-mark choice at greater heights. The marker family consists of the images of the forest terms and has coefficient one. The injection is valid even across terms. This gives all six LateSites fields. At t = 43 the prescribed frame and b also give LastBook. For another row of this history, use `Run.common_path` from HeavySlotPath2752.lean. Its site equality through 44 and direction equality before 44 give the same outer frame at t = 43. In HeavySlotOuter2752.lean, `move_poly` and `move_late` transport the polynomial and forest data. HeavySlotMenus2752.lean, lines 47–67, gives `Run.move_grid`, `Run.move_last` and `Run.move_menu`. In particular move_last keeps the naming function and rewrites the outer frame and complemented direction. HeavySlotFacts2752.lean and HeavySlotInputs2752.lean apply these lemmas to the representative. HeavySlotTransport2752.md is the accompanying paper note on that branch.

## Book fields and the listed predicate

All coefficients above are nonnegative by [Later.coeff_nonneg](../../src/Uniform2752InteriorBandActual.lean) or by their constant value zero or one. On first indices use no ordinary marker family. The actual first weights are supplied separately by Book.scheme in HeavySiteMenu. Define height at j as v.front tag divided by 2^224 and at every other t as v.miss t divided by 2^88 as in HeavyWordFront and HeavyPaidPrice. Both numerators are natural, so Book.pos holds. Taking edges to be physicalEdge gives Book.nn by Destination.edge_nn in HeavyHeadPhysical, and the same file gives edge_le for Selections. Defining choices as the image of the term key on T proves the predicate `W.present k l N f B T` in HeavySiteHistory2752.lean, lines 36–37. For each i in T, i itself witnesses membership of its key in that image. This supplies the `Facts.listed` field in HeavySlotFacts2752.lean, line 59. The Book record stores choices. The membership proof goes in Facts. These verifications do not establish the later purchase inequalities or choose a donor vector.
