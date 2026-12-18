# Execution comparison, 15 December

## Which prediction needs to be made when?

For an ordered pair of slots t < j, the first predicted endpoint must be known before t. The second may use all earlier answers through j−1, including the answer at t. Conditioning first on everything except these two answers, average over j with the answer at t held fixed. For each value at t, the second test has conditional probability at most 2⁻¹²⁸. The first test then costs at most another factor 2⁻¹²⁸. This argument permits dependence of the second guess on the first answer.

- Adaptive pair proves the resulting 2⁻²⁵⁶ upper bound for each marked event.
- Choice of an earlier time charges only histories selecting that time. Summing over times removes the fixed-index assumption if the decision to use t is already determined just before t. Choosing t retrospectively after seeing its answer would require another argument.
- Expected charges replace an event of bounded mean by a one-answer equality test of the same maximum mean. The comparison is in expectation. The dummy test does not identify which physical histories to retain. The original hit predicate defines that split.
- Receipts accept the expected charges while preserving the previous comparison interface. Adaptive evidence instantiates this for the packet law with an earlier index fixed per test. A predictable variable index can use fromMeans directly with stoppingPair.

## Rearrangement of draws

Exchange.stable covers any finite schedule of swaps between uniform message answers and uniform auxiliary tape coordinates. A step can be skipped. A selected address must be unchanged by the step's own swap. This makes the step an involution, so composing steps gives a permutation. The nonuniform packet sample is unchanged and the two uniform factors are constant. The resulting permutation therefore preserves each input weight.

## From the reader to the comparison

FreshPlan and FreshRun prove the selected address stays fixed under its own swap by preserving earlier observations. Stream proves the execution agrees with a reader using the next designated tape coordinate on a fresh read, the cached answer on a repeat, and no swap on a skip. The tape indices must be distinct.

FirstRead and Channels record each final address once. Input and target addresses use information available before the answer. The middle channel can use the current answer. Tests handles one or two predictable guesses. StreamEvidence supplies weight preservation and the payment identity to the comparison theorem for such a reader.

## Random draws and the remaining distribution issue

Coins represents the counted program by a finite draw of deterministic tapes. Given chooses one tape per fixed outer key before seeing any of the packet, message or auxiliary draws. Its expected payment is at least that of the randomized program. FixedEvidence passes this inequality through the reader comparison on the starting-value trial. There is no numerical surcharge for this step.

Tree evaluates the deterministic tree with exactly the original call count. Traversal implements the reader for any lookup map that supplies the same answers and proves termination once the supplied budget covers the reads.

## Whole rows and packet inputs

RowsStable proves that the four selected failure sets do not change under arbitrary joint changes to tags 2 and 3. It checks the actual ring headers and tree inputs. Both installs that combined draw with an exact lookup rule. CommuteBoth proves packet installation commutes with this draw, since the packet addresses have low tag 1 modulo 4096.

Expanded, Broad and BroadEvidence generalize the fixed-tape comparison to arbitrary eligible placements. ActualReader uses the combined draw. A positive run reaches the successful leaf within the scheduled calls provided the first two calls are outside the refreshed tags. The proof must still establish that premise for the concrete service.

The separate packet argument gives a forest of tests for every fixed packet by substituting the packet at the source. This does not assert that changing the packet leaves the selected failures fixed. To use it, average a complete conditional comparison over packets or prove an equivalent joint statement.

## Moving the leaf lookups

Changing a ring entry can move later lookups. Location identifies a slot by the position and the index in its block. For each original table the slot addresses form an injection, and changes inside region zero leave that injection unchanged. Align extends the correspondence between a reference injection and the current one to a permutation of region zero. Every other address stays fixed. The inverse uses the same addressing information because it reads only the exterior.

Frozen checks all four failure sets after this change of variables. RingRefresh proves equality of the two unnormalized sums on each fixed failure pattern, including patterns of zero mass. The new inner draw refreshes tags 2, 3 and low byte 231 together, with the indicated permutation of region zero. It makes no independence claim for owner roots at tag 1280. Evaluate the adaptive charges before changing coordinates unless prefix measurability is proved separately.

## Owner roots

The local table includes ring entries and owner roots. Root answers can affect success, so the proof must respect which positions succeed. ClassPrice restricts the sum to a predicate constant on each group of tables. Selector allows a different trial for each group, provided it uses exactly that group. These two routes are alternatives. The selected trial must cover the same payoff after deducting its main and side costs.

## Open obligations

1. Match the implementation's success set to the group indicator. Verify that all nonleaf tests agree, and that each leaf flag is the complement of the corresponding success.
2. Combine packet conditioning and the row draws with the table groups. Carry the selected costs through the remaining expectations. Establish startup, actual channels, seven tests and the earlier-index rule.
3. Prove retained coverage for the same service, key and oracle, with a matching keep predicate and terminal comparison.

No change to the numerical forecast follows from these lemmas.

## Leaf interface audit, 15 December

The old stage classifier can be read from a row by StageClass. Its retry profile uses different list sizes from Uniform2754. Only the three upper rows can be carried over directly. Chart proves agreement of the legacy failure sets after local changes given agreement of the leaf sets. It does not show the new retry program equals the legacy one.

LeafLaw obtains the exact leaf threshold from the streamed program on a uniform packet table for fixed bases and request. MixedLaws accepts this kind of one-position test alongside the original three upper rows. Six of seven joint bounds use only those upper rows. To use the seventh, show that resampling the position leaves the other flags unchanged and yields the right conditional law for that position.

One remaining exceptional-path check is duplicate addresses. The bounded driver can stop at a repeated address. A bound covering the bad event alone does not establish literal agreement of two retry programs on that event. Resolve this before using an exact agreement theorem. No change to the forecast.

## Fixed packet result

Slice pulls a restricted draw back to the whole table. Flags keeps other positions unchanged by address separation. Public discharges the public-input premise after packet installation. Bank applies those facts to the actual starting values and bottom requests.

StreamForest and StreamLaws establish all seven joint estimates on the original seed and table for each fixed packet draw. FlagVisit identifies leaf membership exactly with failure of the corresponding streamed visit for every input answer. StreamHigh shows that equal leaf sets suffice for equality of all four failure sets when only the local table changes. This discharges the seven estimates mentioned in item 2 above for this particular trial law. The remaining comparison to the counted driver is separate.

No numerical credit is assumed for any of these interface proofs.

## Exact finite streams and unequal children

Mask proves every predicate on the four failure sets is constant on each group if the owner bits at reachable positions agree with the complementary leaf flags. Owner bits at unused positions need no restriction.

The earlier readiness lemmas assumed that every child reached capacity. The new argument works for arbitrary tables, including short lists and repeated values.

1. Bulk and Trace prove an exact next-step identity for the complete remaining list. This includes the case of no output.
2. Braid, Span and Merge prove that alternating two children with lengths L and R stops after min(2L,2R+1) positions, with the common capacity enforced. The projection onto values preserves multiplicity by Project.
3. TreeExact applies the argument recursively at every depth. Serve preserves the refusal and success rules. Walk proves visitWalk without an exceptional-event hypothesis.
4. RowLink, BranchNodes and BookDecision identify the complete ordered offers and the decision given consistent upper responses and owner lists. The driver now retains repeated values in the merge tree. This changes the proof model. The implementation already retains those entries.
5. Progress, ChildProgress and Advance prove that a prefix extends consistently. A request for more data identifies an owner below capacity. Halt proves the same decision for every prefix that stops with no more requests. This needs neither a full tree nor a minimum number of offers.
6. A separate check in the owner queue tests quarter and half labels for duplicates. Guarded and Screen retain the same threshold and work bound for any test that passes outside the already budgeted exception, provided the visit work is bounded as before. These results alone do not identify the check on an actual queue.

The driver, Run, Law and seven new modules were checked in an isolated build. Rebuild importers from source for the revised driver. The complete dependent closure has not been replayed.

### Driver work left

- Match the quarter and half ticket order, including the last partial prefix, and prove the clean check passes outside the exception.
- Exhibit the complete owner lists and upper responses from the same physical table. Prove the evolving records are prefixes, fuel suffices, and absence of a winner matches the checked retry.
- Use that exact retry predicate in the joint estimates and service masks. Reconcile the visit cost of the implemented callback. Finish the outer integrations listed above.
