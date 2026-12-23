# Security leaf for the 2,753-byte service

**Conditional paper theorem.** This is the reduction record replacing the Kept notes. The template is public dd389224, with the service consistency patch bramcohen/valid-local a1633615. Names without a prefix below refer to the corresponding Uniform2754 modules. The 2,753-byte instances and the full reduction are open. No build result is assumed here.

## Statement

Fix the 2,753-byte service z, a player of the matching size and Q with 3 ≤ Q and q = Q−2 ≤ 2^127. Write u = 2^-127, β = biasFactor. The run uses programs (engine (service z)) with the intended byte codec, short physical search and counted semantics. Assume the service-independent comparison and pricing lemmas used below apply to the port. In particular require Kept.supply and account with the revised certificate and the short-prefix debit at most q·2^-272, and the same physicalNet row comparison. Suppose the following hold.

1. **Data and outer transfer.** Supply a finite domain D covering the bank, experiment and placements. Take ν = original D on k = (sk,x), fixedFailures with Forest, a refreshed installed trial and O(k) its probability of winning after the cutoff and top-miss filters. Supply for each k a finite coin law ξ, basis p, dispatch v, seed, data and keep as below. Prove the masked installation bound Pr[win] ≤ F + β Eν O with F ≤ 2u.
2. **Execution.** Supply a total family of Kept.Execution for these data, satisfying valid and compare below. Use the same short-prefix clear and causal certificate in the comparison and its consumers. Prove the record identities tying this family to the raw award.
3. **Global comparison or receipts.** For usable keys put A(k) = rawAverage of the kept award. Else put A(k) = 1. Prove Eν O ≤ Eν A + δ with 0 ≤ δ ≤ q(17·2^-256 + 3·2^-272). Alternatively supply FinalReceipts21.Evidence for amount O(k) at every usable support key, retaining the receipts version of the loss proof.
4. **LocalMatches.** Prove the physical local call bound and exact retry agreement at every secret and context of the ported bank.
5. **Prices.** Supply a rational room, Fits room and 0 ≤ room + Draw2754.gain for the same schedule and player comparison.

Then Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤ Q u. To transfer this to a separate implementation also prove equality of its experiment, including bytes and counting, or domination in the required direction. The small-Q and trivial unit regimes require their own endpoint lemmas.

## Proof from the premises

Use lower k = pure k. The prior and support match follow by identity, and Forest gives Laws. Apply Kept.supply to Execution. On the global route use PhysicalKeptMeasured.actual to identify the award, with zero additional raw cost and zero background. The environment cover is equality on the supported decomposition. The debit at zero in gap_le_used and used gives E gap ≤ q·2^-272. Thus, writing subtraction as truncated on nonnegative amounts,

    E O ≤ E (A − gap) + q·2^-272 + δ ≤ E (A − gap) + q·perAction.

FinalKept21.physicalNet supplies the row comparison for A. On unusable keys A ≤ 1 suffices. Apply strongSchedule and weakSchedule with Fits and gain as in FinalAveraged.underAverage. The split is applied to A − gap on the original keys. No per-key domination of O by A and no conditioning the prior on success occur. On the receipts route use O in place of A with measured, Expense.covered and mean_gap_le directly. That route spends the full perAction allowance. Never add δ to it.

In either case apply FinalOuter.mixed_horizon with fixed term F in place of 2^-132. This generalization follows from pay_limit bounding the β-scaled blended amount including perAction by q u. Hence F + q u ≤ Q u. The global route needs this version of the bridge before the schedule split, since underAverage as written has no extra δ. Installation bias multiplies the comparison exactly once.

## 1. Data, sampling and fixed losses

**Paper steps R1–8, R12–13.** Use eager finite tables. On the original table let X be excluded and M be failure to select the top. For conditional win W use L = 1[¬X ∧ ¬M] W. Pointwise W ≤ 1[X] + 1[M] + L. FinalEager21.excludedMean consumes LocalMatches for the cutoff. Independently price the miss on the original law by proving restoration on the selected sites and implication to the physical shortage in Alias29ColumnPhysical.actualShortage. If each mean is ≤ 2^-132, F = 2·2^-132 suffices. Replay L through FinalReplayPackets21.replayInstallation and FinalInstalled21.installationMean. FinalCanonical21.canonicalMean and FinalFixed21.refreshedMean apply to this same masked reward after adapting liveTrial. The fixed loss is outside β. The filters are evaluated on the installed table in the ideal trial.

For raw input y = (e,r,W,uRows), draw e from ξ k, r from salts of the original scene at e, W uniformly from Table, and uRows uniformly from Rows. Suppress k in the maps. Let

    oracle_y(S) = rebuild (data e r S) uRows
    P(y) = (v e).wins (seed e r) oracle_y W
    K(y) = keep e r W uRows
    award(y) = 1[P(y) ∧ K(y)].

For the unrestricted term integrate out x by renew_mean at fixed sk. Reuse x on untouched coordinates. Place uniform frames from uRows, local cells from W and the exact canonical packet from e, drawing layout uniformly then its conditional raw preimage. At secretAt(sk,m) install r(m).val + 2^92 h(m) with independent uniform 164-bit high words in e. Product counting gives the installed marginal for injective disjoint placements and uniform starts. Couple the player tape as well. Then E O − E P ≤ Pr[L wins ∧ ¬P], zero for identical programs and counts. See [the finite law argument](Uniform2753Disintegration.md) for inactive blocks and the assumptions on the selector.

**Open.** Port the domain, placements, short bank, actual miss implication and Forest. Establish the physical mask identification at the original k after the replacements. Family.cutSalt only treats the specified salt refresh. Identify player randomness, program, packet installation and counts, and construct the actual dispatch and basis. The installed marginal alone does not prove any of these compatibility statements.

## 2. Execution and causal replay

**Paper steps R9–11, R14–15, R18–19, R21–22.** For each (e,b),r,H take the secret to be seed e r and oracle S = mergeH (data e r S) b H. Set execution keep W = keep e r W (combined b H). These are hs, ho and hk. With the existing hk they hold for every decomposition. A proposed support-only variant conjoins membership of b,H in SF,ST to execution keep and restricts hk accordingly. PhysicalRaw.charge_raw already supplies both support hypotheses at cover. Change measured and Evidence consistently if using this variant. Off usable support constant false keep makes the implications vacuous, with data still total.

On every kept win require the evaluated keygen result, at least three keygen calls, at least one sign call for every message and table agreement for active selected queries. Full Resolver.Consistent would equate independent W and uRows on every message frame. The patch restricts Network.Valid using seen and selectedRegion. Network.seen_same and patch_mask transport activity to the coupled run. ServiceAnswered uses agreement on the saved answer and ServiceActive.on_menu on the vacant answer. Other fresh reads belong to OutsideOK.

For every R, mask, T and W in the specified chunk and every d with Coupled, no tag and clear, a kept win at W must imply OutsideOK and exclusion of the clean certificate. Dispatch.uniform fixes the network. On every agreeing prefix prove the fresh exterior answer and full evaluated sign response. Prove visited membership, cache agreement and release stability through each issue. A later conflicting release must identify the original raw read. ServiceOpen.assignment_same and ServicePrefix.issued support this comparison but do not prove the physical payload equality.

Carry alive = 1 out of ServiceFinish.clean. Returned fixes the reversed terminal log and outputs_paid excludes a strike. Preserve first_answer in Authentic.authentic. The first uncached read has a length-i prior history, publicSet of that history and pinned recognition at i. Active steps prepend one event and done absorbs, so reversing the final log identifies the actual first index. [The causal proof](Uniform2753Certified.md) gives the extraction map. To use this strengthened certificate, change clean and the negative certificate premise together. The current weaker certificate alone need not retain the time.

**Open.** Show recognition at T forces the appropriate predecessor at W, including unique offer, carry and byte binding. Treat unselected steps. Fully forced descent must give a tag or a previously signed identical message and bytes contradicting novelty. Otherwise exhibit a priced exception on the same raw trace. Prove inactive fallback and secretAt routing. A non-frame fallback with empty history cannot in general see independent r. Prove release independence conditional on the whole prefix, including failures and repeats. A two-evaluations-per-leaf count does not follow from the frozen digits. No physical valid/compare instance follows just from the record identities.

## 3. Exact outstanding comparison

**Paper steps R16–20, R29.** Fix all maps except keep. Let B(y) mean some allowed decomposition of uRows violates valid on the win, or some eligible comparison as above violates OutsideOK or gives the forbidden certificate. Use all decompositions for full hk and supported ones for the revised version. Every admissible keep excludes P ∧ B. Conversely K = ¬B enforces both implications on wins. For this maximal choice, extending P to all keys as a bounded indicator,

    E O − E A = E O − E P − E[1[¬usable](1−P)] + E[1[usable] P 1[B]].

The first difference is treated in §1. For the last term a sufficient proof maps every violating witness to an exceptional slot of its own raw run and bounds their union. One offending comparison tape per win suffices for deletion. Averaging over comparison tapes cannot price that projection.

For receipts instead produce a baseline law, actual and clean payoffs with O(k) ≤ E actual and E clean ≤ A(k). Cover actual pointwise by clean plus seven charges per slot and the slot fees. Fix final identifier, input and target before the fresh answer, middle after that answer, and ensure unique first finals. Single needs a law-preserving redraw with one predetermined successful answer. Double needs two such redraws with predetermined endpoints. Then PhysicalReceipts.transport prices the cover.

**Open.** Prove the projected event bound or construct those per-key classifications, predictable slots and cover. Ordinary protected hits stay inside the service proof. The old stake bound has a different payoff and does not supply this implication.

## 4. Local program and short search

**Paper steps R10, R14a, R15.** ImagesKeptLazy.LocalMatches compares every Bank.Context, cached success and picked answer. Require local calls ≤ searchAttempt.calls and exact retryOf equality, including failure. Check owner failure against the sibling charge and continuations against the next-call charge. Signature equality is separate. Keep the long comparison game but test short failure in OuterOnce, OuterLift, cancellation and clear. FinalRetry.lower at 2^25 frames, 26 attempts and 21 retries is the R14a candidate for the same 2^-272 debit.

**Open.** ImagesKeptBytes fixes 2754 and KeptProgram uses 2^26 frames. Port codec, sums 436/396/434/397, gates, carries, bank, signer, cache and call proofs. Show short success forces the long response on visited messages with identical cache and release behavior. Recheck the retry hypotheses and debit for the port.

## 5. Price interface

**Paper steps R23–28, R30.** Pass Fits and nonnegative room plus gain directly, as in FinalAveraged.underAverage. ChainPhysicalInvoiceBatched.batchedFit or ChainDetailedLedger.pooledBoth are candidate producers. This avoids importing the older numerical caps from fundedRun21. Keep the shared schedule, bounded counts and actual low and high invoices aligned. The H arithmetic in [the ledger audit](Uniform2753Looseness.md) concerns a proof envelope.

**Open.** Assemble the applicable invoice proofs for one version of the construction and verify their assumptions against this service. Neither a numerical screen nor a fitted schedule proves the execution or global comparison premises.
