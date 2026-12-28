# Departure credits for recorded visits and the dormant image

**Paper construction.** Begin with [marked resize](ThreeGridResize.md). Two changes are separable. First select a valid gone account on a recorded ordinary sibling visit. This uses the same physical event and book interface. Second, move the dormant endpoint to an encoded path with a known departure. This requires changing the comparison from estimate to the book. Neither step removes a lane or changes the continuation.

## 1. Recorded visits

Use b=alignedStart j. For one label let S be labelSeeds after fixing owner, head, atom, lit bit and trace V. Define the following in Project, with the same open namespaces as [Tight](../../src/Uniform2754ChainThreeTight.lean). The notation is Lean-shaped.

```lean
def massAt (v : ℕ) (S : Finset Seed) := exactRate v S * 2^46

def visitDates (V : Trace b) : Finset ℕ :=
  (univ.filter fun i : Fin b => (V i).visit).image fun i => i.val + 1

def useVisit (S : Finset Seed) (V : Trace b) (c : Coins.Account) :=
  if c = .ordinary .fresh then
    let ds := visitDates V
    if h : ds.Nonempty then
      let v := ds.max' h
      if again v (massAt v S) ≤ massAt b S then
        Coins.Account.ordinary (.gone v (massAt v S))
      else c
    else c
  else c
```

Apply this after reprice and before tighten to the inserted label and ordinary nonroles. Exclude the near role at this stage. The test is local to the label. The old cold rate remains available when the visit is too early. A hot label keeps its centered account, even if it previously visited. Use the identical function in feeAt. In a standalone visit-only version there is no other change.

**Readiness lemma.** In the changed branch v≤b≤28. By [watch and look](../../src/Uniform2754ChainThreeTrace.lean), every x in S has its site at v equal to the sibling of the target at v−1. In normalized coordinates subtract 2^v times the target root from both sides. The helper becomes play x and the target becomes goal 0 t. The sibling differs from the target site by +1 or −1. Thus every subset of S has a common site there and satisfies [Released](../../src/Alias29ContactsDemand.lean) with bound two. Apply sparseOfBound to rateBound v S and the common site, then sparseMono to the subset. This gives age, sparse, same and away in [Depart](../../src/Uniform2754ChainRepairDepart.lean). Together with v≤b this is exactly [Credit.holds](../../src/Uniform2754ChainRepairCredit.lean) for gone. The ready proof holds on all subsets, including the empty one.

All seeds, hot flags, prefix codes, stability and rotation laws are unchanged. The fresh premise of Limits can only become weaker. The new price for an active lane L is

    massAt v S / 512 / (3 if v+12 ≤ earliest b L else 1).

This uses [directLag](../../src/Uniform2754ChainRepairRate.lean), [reserve](../../src/Uniform2754ChainRepairPhysicalDiscount.lean) and v≤28. Idle uses cardinality. The active fee never increases by the selection test. The assembly and statement changes are exactly those of the marked resize, with useVisit composed at the same two sites and V supplied as a further argument. In particular trimEq and samePrefix.profileEq already give the required equalities, pricesLocal still sees only one label, and the new Book.paid proof uses the old cover.

## 2. Dormant image

Write t=j+1, g=near s, c=t+g, R=c+1. Orient bit j to zero. Keep the old physical head, all its traces, labels, quotient code and charges. Change only the path used to dominate the tail and count its possible continuations. This is the common-child construction of [ThreeGridOpening](ThreeGridOpening.md) with encoding at **t** for every shape and width, even if R≤b.

**Auxiliary ticket.** Use the target owner, its turns before j, the opposite turn at j, then g+1 zero turns in the oriented frame. Use the old dormant turns from R onwards, and all the old dormant ranks and terminal data. Reflect the turns back for target bit one. This is a legal ticket by draw, including at b=4. Its site at t is the sibling, and at R its site relative to the transported target site at t is 2^(g+1). The old marker is at 2^g−1025 modulo 2049 at c, so its forced outward turn lands at the same child. The auxiliary and old dormant paths coincide from R. At b the auxiliary difference is nonzero of magnitude at most 15. The old dormant path is also cold there. For b≥R this follows by equality. For b=c the marker has distance at least 1021, and for b<c the only case is g=1,b=t, where neither marker preimage is zero.

**Tail comparison.** In [supportPair](../../src/Uniform2754ChainThreeSplit.lean) replace the spare by the auxiliary stream. At the endpoint and leaf the old chosen witness still works by equality from R. Before c, beforeCut excludes required inside sends. At c use carrierSend with the shared rank exactly as in supportPair. After c use liveCopy and afterWord, then equality from R on the outward branch. This supplies every field of Supports. Apply tailLift and the pairTail proof, followed by the pairLe and twoPaths averaging arguments. No inequality starting from an arbitrary success of the old double is needed or asserted.

For [Launch](../../src/Uniform2754ChainThreeLaunch.lean) replace the dormant ticket in augmented by the auxiliary one, defined equivalently by updating the old launched ticket's prefix through c. In the new projected proof the spare stream is precisely the auxiliary ticket's stream. The relativeDraw reindexing and stoppedEq are unchanged. In [Uniform](../../src/Uniform2754ChainThreeUniform.lean) replace the suffix test on a bucket by the suffix test on that bucket with just its dormant ticket replaced. Keep historyFee on the original bucket. The replacement discards exactly the old prefix through c and keeps the old suffix and ranks. Thus the same replacement after the old head-loading identities gives the auxiliary ticket. The averages over the old head and forced bit must still be paid. This yields estimate bounded by the modified uniform price. Use historySum and the old Holds on the original bucket to split it into atoms.

**Encoding for counting.** Fix a target owner and tape. Enumerate the old normalized prefixes consisting of an allowed helper origin and c turns landing at the marker, in increasing order of the unrolled owner-and-turn integer. Use zero-based index r. With w≤64 and g≤1 the count is at most ceil(w·2^c/2049)≤2^t. The old turn at c is fixed. Encode r as the first t turns of a seed. Set the seed origin to

    (normalized sibling at t − r) · (2^t)⁻¹ modulo 2049.

Use the auxiliary turns on [t,R) and the original tape after that. At and after t this normalized seed realizes the same path as the normalized auxiliary ticket. The encoded origin may be any Site. The auxiliary ticket itself always exists by the explicit construction above. Decode by reading r and enumerating the same old prefixes, reinserting the fixed turn and copying the rest. The map is injective on the old support and independent of the trace used to select a row. It depends only on the target owner and head through t, commutes with terminal rotations, and preserves cardinality on each trace. No auxiliary rank draw or additional owner multiplicity is introduced.

**New price pool.** Keep the original profile pool for testing membership. In its trimmed copy used for pricing replace the near seed set S by its image E. Keep the original codes and hot flags. In the cold near branch assign

    .ordinary (.gone t (massAt t E))

and use exactRate b E for density. In empty hot branches keep the empty support and use the centered zero price from tighten. For the other labels use the marked resize and section 1. The near ready proof is the sibling argument of section 1 with t replacing v. There is no claim that the encoded seed retains the old trace. The old trace selects S before encoding. Stability and target invariance follow from the commutation above. Idle cardinality is unchanged. The active fee uses the actual image peak. At a fixed suffix from t, each original preimage choice has a fixed site at t and fixed remaining turns to b. Hence peak t E ≤ 2^g peak b S. In particular the ratio to the old fresh price is at most 2^(b−t+g)/512. Peak equality is unnecessary.

## 3. Counting and statement map

Use a variant of [quotientCount](../../src/Uniform2754CompleteQuotientBins.lean) for one shape, atom and profile at a time. Keep the hypotheses on the original quotient membership. Replace suf by success of the auxiliary bucket. Compose compact with the injection on its dormant seed coordinate. The second component of compact retains the original target owner and the round retains its tape. Therefore equality of outputs recovers equal original dormant prefixes by decoding. All other coordinates are unchanged and compactInj finishes. Only injectivity on the counted event is required.

For event membership use fc_roles and [frontEvent](../../src/Uniform2754CompleteRankFront.lean) on the auxiliary bucket. Its rank draw is identical to the old one. In the normalized coordinates replace its dormant seed by the encoded seed. The two paths have equal sites and turns from t onwards. To transport [qualifies](../../src/Uniform2754ChainRepairPhysicalTransfer.lean), keep the same team. Offered uses dates at least b, and Joined follows only descendants from the tested date. The live bits read b and 36. In ends, preserve central and use the same witnesses for [Finish](../../src/Uniform2754ChainRepairFinish.lean), whose heard, marker, awake and terminal conditions read dates from 36 on. Thus allEvent holds on the encoded round. Its code and membership use the original quotientFits followed by the image inclusion. This proves the same cardinality inequality at the image support.

* Repeat quotientPrice and [idleQuotientBins](../../src/Uniform2754CompleteIdleQuotient.lean) with this counting lemma. The application of idleRolling and the wave, policy and bin hypotheses are unchanged.
* In [Book](../../src/Uniform2754ChainThreeBook.lean) separate the covering row from the priced row. The event uses original contains and the auxiliary suffix. Its cost is bounded by the priced row's idlePrice by the preceding counting argument. The weightedRows and atomCover calculation gives a bound from **estimate**. Use [byEstimates](../../src/Uniform2754ChainThreeFold.lean) after summing. The old projectedPrice and Book.paid comparison are not substitutes for this step.
* Use adjusted image pools in costAt and chargeEq, and the local image set and account in feeAt. The image is empty exactly when the source is empty. Consequently present, reachableRows, choicesAt, localRows, traces, factor and the code count remain the original ones. Prefix dependence follows from the head-local encoder. The replacements for gridEq and compactCharge in the resize note apply, with the last numerical bound now routed through estimate. The row overrun arithmetic is unchanged.

## 4. Retained amounts

Run `python3 -I -B docs/reduction/scripts/three_grid_gone.py`. The first two columns after i give the positive excess of the [margin family](ThreeGridMargin.md) with visits alone and then with the image. The next two give the same pair for the union of the three [idle tests](ThreeGridIdle.md), counting shared assignments once. The last two are the single-width and extended [two-departure](ThreeGridCombined.md) retained charges, in μG.

With visits alone the idle comparison still exceeds the allowance in rows 0–6. With the image both excess columns vanish on all 25 rows. The combined comparisons fall from 3,729.70 and 10,320.10 μG to 0.00187038 and 0.00527015 μG. The two marked traces previously tested stay under their booking by the marked resize and the nonincreasing rates here.

The script keeps the same floor allocations, leaving quiet active allowances at their old values. For the image it counts both marker preimages when g=1 at a common suffix from t. Each old selected preimage supplies its prefix count, with the new normalization 2^(b−t)/512. For the inserted label, departure v has factor 2^(b−v)/512. For the ordinary pair, account for the additional divisor three at each eligible distant lane by averaging over assignments of the earlier label. The retained numerical terms are comparisons of these allocations, **not upper bounds on the full grid**. Repricing can change which key maximizes a trace. Nothing here claims that the displayed retained amount is an exact sum over all seeds of that trace.
