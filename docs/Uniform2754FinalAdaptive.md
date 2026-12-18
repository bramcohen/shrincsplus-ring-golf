# Execution comparison, 15 December

## Which prediction needs to be made when?

For an ordered pair of slots t < j, the first predicted endpoint must be known before t. The second may use all earlier answers through j−1, including the answer at t. Conditioning first on everything except these two answers, average over j with the answer at t held fixed. For each value at t, the second test has conditional probability at most 2⁻¹²⁸. The first test then costs at most another factor 2⁻¹²⁸. This argument permits dependence of the second guess on the first answer.

- [Adaptive pair](Uniform2754FinalAdaptive21.lean) proves the resulting 2⁻²⁵⁶ upper bound for each marked event.
- [Choice of an earlier time](Uniform2754FinalChosen21.lean) charges only histories selecting that time. [Summing over times](Uniform2754FinalStopping21.lean) removes the fixed-index assumption if the decision to use t is already determined just before t. Choosing t retrospectively after seeing its answer would require another argument.
- [Expected charges](Uniform2754FinalProxy21.lean) replace an event of bounded mean by a one-answer equality test of the same maximum mean. The comparison is in expectation. The dummy test does not identify which physical histories to retain. The original hit predicate defines that split.
- [Receipts](Uniform2754FinalMeans21.lean) accept the expected charges while preserving the previous comparison interface. [Adaptive evidence](Uniform2754FinalAdaptiveEvidence21.lean) instantiates this for the packet law with an earlier index fixed per test. A predictable variable index can use fromMeans directly with stoppingPair.

## Rearrangement of draws

[Exchange.stable](Uniform2754FinalExchange21.lean) covers any finite schedule of swaps between uniform message answers and uniform auxiliary tape coordinates. A step can be skipped. A selected address must be unchanged by the step's own swap. This makes the step an involution, so composing steps gives a permutation. The nonuniform packet sample is unchanged and the two uniform factors are constant. The resulting permutation therefore preserves each input weight.

## From the reader to the comparison

[FreshPlan](Uniform2754FinalFreshPlan21.lean) and [FreshRun](Uniform2754FinalFreshRun21.lean) prove the selected address stays fixed under its own swap by preserving earlier observations. [Stream](Uniform2754FinalStream21.lean) proves the execution agrees with a reader using the next designated tape coordinate on a fresh read, the cached answer on a repeat, and no swap on a skip. The tape indices must be distinct.

[FirstRead](Uniform2754FinalFirstRead21.lean) and [Channels](Uniform2754FinalChannels21.lean) record each final address once. Input and target addresses use information available before the answer. The middle channel can use the current answer. [Tests](Uniform2754FinalTests21.lean) handles one or two predictable guesses. [StreamEvidence](Uniform2754FinalStreamEvidence21.lean) supplies weight preservation and the payment identity to the comparison theorem for such a reader.

## Random draws and the remaining distribution issue

[Coins](Uniform2754FinalCoins21.lean) represents the counted program by a finite draw of deterministic tapes. [Given](Uniform2754FinalGiven21.lean) chooses one tape per fixed outer key before seeing any of the packet, message or auxiliary draws. Its expected payment is at least that of the randomized program. [FixedEvidence](Uniform2754FinalFixedEvidence21.lean) passes this inequality through the reader comparison on the starting-value trial. There is no numerical surcharge for this step.

[Tree](Uniform2754FinalTree21.lean) evaluates the deterministic tree with exactly the original call count. [Traversal](Uniform2754FinalTraversal21.lean) implements the reader for any lookup map that supplies the same answers and proves termination once the supplied budget covers the reads.

## Whole rows and packet inputs

[RowsStable](Uniform2754FinalRowsStable21.lean) proves that the four selected failure sets do not change under arbitrary joint changes to tags 2 and 3. It checks the actual ring headers and tree inputs. [Both](Uniform2754FinalBoth21.lean) installs that combined draw with an exact lookup rule. [CommuteBoth](Uniform2754FinalCommuteBoth21.lean) proves packet installation commutes with this draw, since the packet addresses have low tag 1 modulo 4096.

[Expanded](Uniform2754FinalExpanded21.lean), [Broad](Uniform2754FinalBroad21.lean) and [BroadEvidence](Uniform2754FinalBroadEvidence21.lean) generalize the fixed-tape comparison to arbitrary eligible placements. [ActualReader](Uniform2754FinalActualReader21.lean) uses the combined draw. A positive run reaches the successful leaf within the scheduled calls provided the first two calls are outside the refreshed tags. The proof must still establish that premise for the concrete service.

The separate [packet argument](Uniform2754FinalPacketPatch21.lean) gives a forest of tests for every fixed packet by substituting the packet at the source. This does not assert that changing the packet leaves the selected failures fixed. To use it, average a complete conditional comparison over packets or prove an equivalent joint statement.

## Moving the leaf lookups

Changing a ring entry can move later lookups. [Location](Uniform2754FinalLocation21.lean) identifies a slot by the position and the index in its block. For each original table the slot addresses form an injection, and changes inside region zero leave that injection unchanged. [Align](Uniform2754FinalAlign21.lean) extends the correspondence between a reference injection and the current one to a permutation of region zero. Every other address stays fixed. The inverse uses the same addressing information because it reads only the exterior.

[Frozen](Uniform2754FinalFrozen21.lean) checks all four failure sets after this change of variables. [RingRefresh](Uniform2754FinalRingRefresh21.lean) proves equality of the two unnormalized sums on each fixed failure pattern, including patterns of zero mass. The new inner draw refreshes tags 2, 3 and low byte 231 together, with the indicated permutation of region zero. It makes no independence claim for owner roots at tag 1280. Evaluate the adaptive charges before changing coordinates unless prefix measurability is proved separately.

## Owner roots

The local table includes ring entries and owner roots. Root answers can affect success, so the proof must respect which positions succeed. [ClassPrice](Uniform2754FinalClassPrice21.lean) restricts the sum to a predicate constant on each group of tables. [Selector](Uniform2754FinalSelector21.lean) allows a different trial for each group, provided it uses exactly that group. These two routes are alternatives. The selected trial must cover the same payoff after deducting its main and side costs.

## Open obligations

1. Match the implementation's success set to the group indicator. Verify that all nonleaf tests agree, and that each leaf flag is the complement of the corresponding success.
2. Combine packet conditioning and the row draws with the table groups. Carry the selected costs through the remaining expectations. Establish startup, actual channels, seven tests and the earlier-index rule.
3. Prove retained coverage for the same service, key and oracle, with a matching keep predicate and terminal comparison.

No change to the numerical forecast follows from these lemmas.

## Leaf interface audit, 15 December

The old stage classifier can be read from a row by [StageClass](Uniform2754FinalStageClass21.lean). Its retry profile uses different list sizes from Uniform2754. Only the three upper rows can be carried over directly. [Chart](Uniform2754FinalChart21.lean) proves agreement of the legacy failure sets after local changes given agreement of the leaf sets. It does not show the new retry program equals the legacy one.

[LeafLaw](Uniform2754FinalLeafLaw21.lean) obtains the exact leaf threshold from the streamed program on a uniform packet table for fixed bases and request. [MixedLaws](Uniform2754FinalMixedLaws21.lean) accepts this kind of one-position test alongside the original three upper rows. Six of seven joint bounds use only those upper rows. To use the seventh, show that resampling the position leaves the other flags unchanged and yields the right conditional law for that position.

One remaining exceptional-path check is duplicate addresses. The bounded driver can stop at a repeated address. A bound covering the bad event alone does not establish literal agreement of two retry programs on that event. Resolve this before using an exact agreement theorem. No change to the forecast.

## Fixed packet result

[Slice](Uniform2754FinalSlice21.lean) pulls a restricted draw back to the whole table. [Flags](Uniform2754FinalFlags21.lean) keeps other positions unchanged by address separation. [Public](Uniform2754FinalPublic21.lean) discharges the public-input premise after packet installation. [Bank](Uniform2754FinalBank21.lean) applies those facts to the actual starting values and bottom requests.

[StreamForest](Uniform2754FinalStreamForest21.lean) and [StreamLaws](Uniform2754FinalStreamLaws21.lean) establish all seven joint estimates on the original seed and table for each fixed packet draw. [FlagVisit](Uniform2754FinalFlagVisit21.lean) identifies leaf membership exactly with failure of the corresponding streamed visit for every input answer. [StreamHigh](Uniform2754FinalStreamHigh21.lean) shows that equal leaf sets suffice for equality of all four failure sets when only the local table changes. This discharges the seven estimates mentioned in item 2 above for this particular trial law. The remaining comparison to the counted driver is separate.

No numerical credit is assumed for any of these interface proofs.

## Exact finite streams and unequal children

[Mask](Uniform2754FinalMask21.lean) proves every predicate on the four failure sets is constant on each group if the owner bits at reachable positions agree with the complementary leaf flags. Owner bits at unused positions need no restriction.

The earlier readiness lemmas assumed that every child reached capacity. The new argument works for arbitrary tables, including short lists and repeated values.

1. [Bulk](Uniform2754FinalBulk21.lean) and [Trace](Uniform2754FinalTrace21.lean) prove an exact next-step identity for the complete remaining list. This includes the case of no output.
2. [Braid](Uniform2754FinalBraid21.lean), [Span](Uniform2754FinalSpan21.lean) and [Merge](Uniform2754FinalMerge21.lean) prove that alternating two children with lengths L and R stops after min(2L,2R+1) positions, with the common capacity enforced. The projection onto values preserves multiplicity by [Project](Uniform2754FinalProject21.lean).
3. [TreeExact](Uniform2754FinalTreeExact21.lean) applies the argument recursively at every depth. [Serve](Uniform2754FinalServe21.lean) preserves the refusal and success rules. [Walk](Uniform2754FinalWalk21.lean) proves visitWalk without an exceptional-event hypothesis.
4. [RowLink](Uniform2754FinalRowLink21.lean), [BranchNodes](Uniform2754FinalBranchNodes21.lean) and [BookDecision](Uniform2754FinalBookDecision21.lean) identify the complete ordered offers and the decision given consistent upper responses and owner lists. The driver now retains repeated values in the merge tree. This changes the proof model. The implementation already retains those entries.
5. [Progress](Uniform2754FinalProgress21.lean), [ChildProgress](Uniform2754FinalChildProgress21.lean) and [Advance](Uniform2754FinalAdvance21.lean) prove that a prefix extends consistently. A request for more data identifies an owner below capacity. [Halt](Uniform2754FinalHalt21.lean) proves the same decision for every prefix that stops with no more requests. This needs neither a full tree nor a minimum number of offers.
6. A separate check in the owner queue tests quarter and half labels for duplicates. [Guarded](Uniform2754FinalGuarded21.lean) and [Screen](Uniform2754FinalScreen21.lean) retain the same threshold and work bound for any test that passes outside the already budgeted exception, provided the visit work is bounded as before. These results alone do not identify the check on an actual queue.

The driver, Run, Law and seven new modules were checked in an isolated build. Rebuild importers from source for the revised driver. The complete dependent closure has not been replayed.

### Driver work left

- Match the quarter and half ticket order, including the last partial prefix, and prove the clean check passes outside the exception.
- Exhibit the complete owner lists and upper responses from the same physical table. Prove the evolving records are prefixes, fuel suffices, and absence of a winner matches the checked retry.
- Use that exact retry predicate in the joint estimates and service masks. Reconcile the visit cost of the implemented callback. Finish the outer integrations listed above.
