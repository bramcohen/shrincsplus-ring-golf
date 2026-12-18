# Owner schedule, stopping and the leaf test

Use the [screened service](Uniform2754ChainCompactWindowLedgerOwnerService.md) with the [mask correction](Uniform2754ChainCompactWindowLedgerOwnerMask.md) for the current comparison. Both the flag and actual service must test the same consumed prefixes, including the owner and merge outputs. Earlier proposals below describe the reason for screening.

This is a paper route to the owner premise in [the local conditional comparison](Uniform2754ChainConditionalLocal.md). It uses the actual stopping rule. The program still has to implement the same duplicate policy and receipt.

## Fuel

Use [the physical driver](../src/Uniform2754TransportBottomDriverRun.lean). A demand propagates from rootInputs to a requested owner by following the need field. At each bounded node this requires the list still to be shorter than its cap. At the owner this cap is rootCount by [profiles](Uniform2754FinalRowLink21.lean). Consequently every requested owner has delivered strictly fewer than rootCount offers. Offers append exactly one record, and intermediate events leave the book unchanged.

The pending list in [Queue](../src/Uniform2754TransportQueue.lean) drains before the next extension. Starting empty, turn alternates left, right. At step 2i it appends the pairs of the new left entry with the first i right entries. At 2i+1 it appends the pairs of the new right entry with the first i+1 left entries. This is exactly [newp](../src/Alias29PortDisc.lean) with the always-true relation. The same induction holds separately for both lower queues. Pauses to service other owners do not affect any of the three queues.

Hence the quarter arguments in each half follow [tickets](../src/Uniform2754CallsQueue.lean), and the pairs of halves follow [rootTickets](../src/Uniform2754CallsOwner.lean) through the required prefix. Before the n-th root offer at most HSize half entries per side are needed, since n ≤ HSize² and the first 2·HSize alternating steps produce exactly HSize² entries. Each of the two lower queues can use at most five quarter entries per side. A requested owner cannot reach the exhausted-quarter branch before delivering the required prefix. The same bounds hold at intermediate steps within a request. The [finite check](Uniform2754ChainOwnerSchedule.py) compares every offered pair with the two nested discovery lists.

| Width | Half cap | Root cap | Exact events per completed owner | Fuel including one extra iteration |
|---|---:|---:|---:|---:|
| 16 | 25 | 616 | 686 | 10,977 |
| 32 | 17 | 274 | 326 | 10,497 |
| 64 | 15 | 211 | 257 | 16,705 |

Use width times (20 + 2·HSize + rootCount) plus one. Each successful transition consumes one distinct position of one of these per-owner prefixes. The spare iteration avoids relying on [drive](../src/Uniform2754TransportInterleave.lean) at fuel zero, which returns the current cursor even when a demand remains. A successful return with this fuel has demand none. On a failed return the first bad event must have failed Clean. The table gives mathematical fuel for evaluation, independent of how many actual external calls are charged.

## Decision

For matching bases and queries, attach to each root ticket its actualRoot output, reduced by merkleNodeOf. This gives the full book in directList order. The returned value of each delivered ticket must equal that output after coarse conversion. Check this at the quarter, half and root wire interfaces. The upper answers must use the same readUpper for every pair. These are the fullBook and upperBook premises. The driver records a prefix of the full book at each owner.

Apply [haltVisit](Uniform2754FinalHalt21.lean) at a successful return. If test reports failure the winner is absent by definition. Otherwise walk_hit supplies the last examined pair and its presence, so the winner is present. Thus on any returned run the driver succeeds exactly when the recorded visit succeeds. For the service output, also use halted to identify the length and the last examined pair by prefix agreement.

## Failed Clean checks

Let accept be true exactly when the driver returns a cursor. It is independent of whether the cursor has a winner. The bad event for the driver is precisely the union of rejection and failure of the ordinary visit. If every nonexceptional draw passes Clean on every demanded prefix, [guardedUnit](Uniform2754FinalGuarded21.lean) bounds that union at the existing single-position rate. It does not require Clean on undemanded continuations. For the slice argument replace lazyMiss and lazyUnit in [sliceTest](Uniform2754FinalSlice21.lean) by guardedMiss and guardedUnit, with the same transferMean injection. For fixed bases and request, the only new condition is locality of the acceptance predicate. Replay identical demanded events on two tables agreeing on that position's slice. Each asks the same owner, tests the same quarter or half degree-zero list, and sees the same root and upper responses. Induction gives equal acceptance. Distinct positions remain unchanged by the disjointness argument in [flagTest](Uniform2754FinalFlags21.lean).

Use these driver-bad positions as the leaf set, leaving the other three sets unchanged. Build the leaf Test as above and copy the three higher row witnesses into the new SplitForest. Then mixedLaws gives all seven estimates. Do not infer that a rejected Clean check already forces stateVisit failure. If the deployed search would succeed on such a run, the existing [LocalMatches](../src/Uniform2754ImagesKeptLazy.lean) equality of retry decisions does not follow. Either prove identical rejection in the executable and the corresponding screened cost model, or compare their difference explicitly. [screenedPrice](Uniform2754FinalScreen21.lean) already permits a rejection screen in the payment estimate for unread bases and request. A generic policy that sees upper answers is insufficient for that last hypothesis. Use the concrete bottom request with the disjointness proof.

## A consistent screened variant

The existing [retry model](../src/Uniform2754ImagesSearchAttempt.lean) reads the Boolean from currentVisit. A safe way to integrate the duplicate condition is to define one Boolean for all users of the model. At a position retain the existing call receipt and replace its failure field by ordinary failure OR rejection by the owner driver. On a failed physical duplicate comparison, retry at the owner stage. No second probability allowance is needed under the nonexceptional Clean implication. The following changes must be made together.

1. In [Plan.Start](../src/Uniform2754CallsCensus.lean) add the acceptance predicate and the proof that it accepts nonexceptional draws with the given bases. Use the screened Boolean in the last payment inequality. In start_le invoke screenedPrice in place of statePrice. Keep the old theorem by choosing the constantly true predicate when no screen is used.
2. In [VisitData](../src/Uniform2754CallsSigner.lean) add the predicate and its nonexceptional guarantee. In failed use it on fresh draws, and store the screened Boolean on reused draws. The fresh calculation already splits on the Boolean. The old-visit estimate uses afterOld for either decision and does not require a new rate. Supply the new predicate in the Start witness. The remaining moment recursion uses only start_le and repeat_le.
3. Carry the same screened result through [task](../src/Uniform2754ImagesVisit.lean), currentVisit, searchAttempt, the concrete local callback and the streamed flag definition. The visit and charged work are unchanged. Use the screened searchAttempt in LocalMatches. The new failure event is the exact complement of driver success, including failure to return a cursor.
4. Implement the check on already observed values. [scan](../src/Uniform2754TransportSite.lean) only compares degree-zero labels for equality within the same quarter or half. Maintain six lists per active owner, four of length at most five and two of length at most HSize. A newly inserted label is compared with the preceding labels of its own list. No extra oracle answer is needed if the executable generates these labels in the demanded prefix order. Charge the existing receipt as an upper bound on any aborted prefix. This last claim needs the operational trace comparison, including the layers walked before the duplicate. The code and instruction budgets still require checking.

This is an implementation proposal with explicit proof interfaces. It leaves the byte format, number of external queries per label and the numerical allowance unchanged. It does change the retry policy on a duplicate if the existing service did not already reject. Until the service and the cost model agree, the result is conditional.
