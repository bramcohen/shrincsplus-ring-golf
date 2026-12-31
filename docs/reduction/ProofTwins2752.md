# Thirty proof-sharing candidates for review

Text screen at main cee444f0abf4f09f2509f38dac20fcf8d441ef0a.
No Lean changes. No savings booked. The first thirty groups below
have 81883 B of potential body reduction at the trial allowance.
Only ten groups, totaling 20522 B, also match on proof text.
Even those require checking declaration identity and section variables.

## Review order

* Start with rank 8. Both proofs have the same explicit type and
  proof text in Alias29.U2752.Top.Mem. UseTurn already defines
  fresh_turn_counted. UseTight imports UseLoop which imports UseTurn.
  Keep the earlier theorem and test forwarding fresh_turn1 to it.
  Compare the inherited variables and check both axiom reports.
* Rank 5 has three identical private proofs under the same OwnerMenu
  namespace. SignLogCapWalkTip already names OwnerMenu2752 as an
  import. Test exposing one shared result there or in an earlier
  common module. Confirm the locally resolved Entry, Back and Result
  and preserve the separate callers. No cross-file use of a private
  theorem as-is is proposed.
* The nine meter groups account for 41457 B. Treat them as one
  investigation. Top.Mem.Meter has its own UseOut and ClaimHW.
  The same printed conclusion may select different predicates.
  The metered files depend on original files, so avoid reverse
  imports. Check whether a common earlier statement with the
  stronger accounting projects to both results. If no projection
  exists, reject the match. No such implication is assumed here.
* On other context changes check definitions such as Row, Ready,
  Input, image, Charge and the available instances before attempting
  a rewrite. A differing definition can invalidate the whole group.
  For example identical printed statements P x can refer to P=true
  and P=false in different namespaces. The screen cannot justify
  a proof transfer between them.

## Reading the tables

Each location is module, one-based line, declaration. The two
numbers after it give layout and raw UTF-8 proof bytes respectively.
Count the body after the proof delimiter through the last noncomment
token. Layout drops comments, trims each line and charges one LF
per nonempty line. The group trial keeps one body, then charges
96 B per forwarded proof up to its original layout cost. This
allowance estimates a call only. It omits new bridges, header and
dependency costs. Recompute on the linked and pruned result. Never
combine these figures with previous credits on the same proofs.

Prefer a public, smaller representative, with three exceptions.
Use the earlier UseTurn theorem, the metered variant as the candidate
for a stronger common statement, and the established direction
for the R6 through R8 controls. Same means identical proof text after
comment and whitespace normalization. Context flags different
lexical namespace, open or variable prefixes. Private means at
least one such declaration. Controls reproduce W23's rank family
separately and do not count in the thirty.

## Review

| Rank | Trial B | Keep | Other copies | Flags |
|---:|---:|---|---|---|
| 1 | 7551 | `SignLogCapMeterUse2752:130 use_tight` 7628/9299 | `Top2752ScanUseTight:128 use_tight` 7647/9318 | different, context, meter |
| 2 | 7020 | `SignLogCapMeterNext2752:110 visit_join` 7127/8300 | `Top2752ScanNext:217 visit_join` 7116/8289 | different, context, meter |
| 3 | 6650 | `SignLogCapMeterFill2752:124 idle_step` 6754/7591 | `Top2752ScanFill:206 idle_step` 6746/7583 | different, context, meter |
| 4 | 5739 | `SignLogCapMeterLoop2752:128 claimHw_of` 5840/6245 | `Top2752ScanLoopW:377 claimHw_of` 5835/6240 | different, context, meter |
| 5 | 5718 | `OwnerMenu2752:50 result` 2955/3210 | `SignLogCapMenuComplete2752:22 resultPrefix` 2955/3210 and `SignLogCapWalkTip2752:22 priceResult` 2955/3210 | same, private, context |
| 6 | 4360 | `SignLogCapMeterJoin2752:66 use_entry2` 4457/4800 | `Top2752ScanJoinTight:57 use_entry2` 4456/4799 | different, context, meter |
| 7 | 3431 | `SignLogCapMeterJoin2752:211 join_batch2` 3575/3900 | `Top2752ScanJoinTight:202 join_batch2` 3527/3852 | different, context, meter |
| 8 | 3114 | `Top2752ScanUseTurn:127 fresh_turn_counted` 3210/3387 | `Top2752ScanUseTight:41 fresh_turn1` 3210/3387 | same |
| 9 | 2630 | `SignLogCapMeterLoop2752:76 claim0w_of` 2560/2679 | `Top2752ScanLoopW:323 claim0w_of` 2726/2849 | different, context, meter |
| 10 | 2611 | `SignLogCapMeterNext2752:25 visit_tip` 2698/2971 | `Top2752ScanNext:115 visit_tip` 2707/2980 | different, context, meter |
| 11 | 2142 | `Uniform2754ChainRimWarmCore:157 basic` 2099/2292 | `Alias29PinFlexBasic:12 basic` 2238/2481 | different, context |
| 12 | 2097 | `Uniform2754ChainRimQuote:216 regionPrice` 2037/2262 | `Uniform2754ChainRimWarmQuote:29 regionPrice` 2193/2430 | different, context |
| 13 | 2034 | `Uniform2754OutsideTripleFutureTotal:11 bound` 1055/1140 | `Uniform2754OutsideTripleWindowTotal:49 bound` 1055/1140 and `Uniform2754OutsideTriplePrefixTotal:12 bound` 1171/1266 | different, context |
| 14 | 2000 | `Alias29PinFlexEntry:32 Club.entry` 1094/1195 | `Uniform2754OrdinaryFullWidth:106 InteriorClub.entry` 1094/1195 and `Uniform2754OrdinaryDelay:111 InteriorClub.entry` 1098/1199 | different, context |
| 15 | 1921 | `SignOwnerOffer:101 resume` 1550/1653 | `SignUpperOffer:101 resume` 2017/2182 | different, context |
| 16 | 1691 | `LowerLeafHash:96 answer_run` 1782/1953 | `Uniform2752JoinLeafDetChain:70 answer_run'` 1787/1958 | different, private, context |
| 17 | 1690 | `Alias29ContactsFill:37 terminalLaw` 1783/1946 | `Alias29ContactsPairFill:18 terminalLaw` 1786/1949 | different, context |
| 18 | 1663 | `SignLogBootCopyStep2752:174 visit_log` 1759/1954 | `SignSaveTopStep:214 visit` 1759/1954 | same, context |
| 19 | 1605 | `Flex:50 ready` 1589/1730 | `PoolCharge:36 ready` 1701/1854 | different, context |
| 20 | 1586 | `SignLogHeapRows2752:162 rows` 1682/1863 | `SignLowerRows:130 rows` 1682/1863 | different, context |
| 21 | 1576 | `SignSaveTopStep:143 links_run` 1668/1831 | `SignLogBootCopyStep2752:118 links_run` 1672/1835 | different, private, context |
| 22 | 1571 | `SignLogBootCopy2752:96 step_cursor` 1667/1896 | `SignSaveTop:118 step_cursor` 1667/1896 | same, private, context |
| 23 | 1562 | `SignStoreRingLoop:78 step` 1596/1705 | `VerifierForwardRows:78 step` 1658/1771 | different, private, context |
| 24 | 1524 | `Uniform2754ChainPrefixProofBoth:55 gridBound` 1620/1721 | `Uniform2754ChainPrefixProofFineGrid:20 gridBound` 1620/1721 | same, context |
| 25 | 1517 | `Alias29ExternalWideRepeat:33 lower` 1613/2064 | `Uniform2754FinalRetry:32 lower` 1613/2064 | same, context |
| 26 | 1465 | `SignLogCapMeterJoin2752:166 join_step2` 1564/1677 | `Top2752ScanJoinTight:157 join_step2` 1561/1674 | different, context, meter |
| 27 | 1413 | `SignLogHeapRead2752:71 Heap.readback` 1509/1604 | `SignLowerRead:71 Heap.readback` 1509/1604 | same, context |
| 28 | 1410 | `Uniform2754OutsideStoredOverlapLeft:284 wholeContinue` 1506/1673 | `Uniform2754OutsideStoredOverlapRight:284 wholeContinue` 1506/1673 | same, context |
| 29 | 1306 | `PulseRates:29 roleCount` 1402/1493 | `TwinRates:27 roleCount` 1402/1493 | same, context |
| 30 | 1286 | `SignLogCapNarrow2752:47 body_run` 1382/1479 | `SignNarrow2752:60 body_run` 1382/1479 | same, private, context |

Trial sum 81883
Identical-body subset 20522
## Controls

| Rank | Trial B | Keep | Other copies | Flags |
|---:|---:|---|---|---|
| 1 | 40249 | `Uniform2752FinalPProductStepsR6N:40 retained_sector_step_le` 40316/49838 | `Uniform2752FinalPProductStepsR6:36 retained_sector_step_le` 40345/49867 | different, context |
| 2 | 33770 | `Uniform2752FinalPProductStepsR7:156 grouped_sectors_le_scaledCst` 33866/41497 | `Uniform2752FinalPProductStepsR7N:157 grouped_sectors_le_scaledCst` 33866/41497 | same, context |
| 3 | 10254 | `Uniform2752FinalPProductStepsR8N:39 prefix_tree_bound` 10350/13753 | `Uniform2752FinalPProductStepsR8:37 prefix_tree_bound` 10350/13753 | same, context |
| 4 | 1431 | `Uniform2752FinalPProductStepsR8N:359 rootCost_of_exactOffersOf` 1527/1616 | `Uniform2752FinalPProductStepsR8:423 rootCost_of_exactOffersOf` 1527/1616 | different, context |
| 5 | 1267 | `Uniform2752FinalPProductStepsR8N:308 CstPhysV2_congr_supported` 1363/1686 | `Uniform2752FinalPProductStepsR8:306 CstPhysV2_congr_supported` 1363/1686 | same, context |

Trial sum 86971
Identical-body subset 45291

## Reproduction

Run `python3 -I -B docs/reduction/scripts/ProofTwins2752.py SCOPE OUT`
using the private W23 scope directory and a private output file.
Use --self-test for lexical cases and --report OUT for the table
alone. OUT holds all repeated keys with per-copy line, name, bytes,
privacy, body and context fingerprints, origin and route indicator.
The scope files graph.tsv, signer, new and all-commands are pinned
in the script. It reads hand-src only for absent modules, validating
each fallback against its all-commands blob. The ten port commits
are pinned in PORTS. Overlay each branch's delta from its merge base
with main and count each module once. The only differing port overlap
was ShrinkMaskTests2752. The q6 variant replaces the width import of
PairedLowDigitCore by PairedLowDigitTest with unchanged body.

The roster digest is
c55707ed89f780db3a523d6c760f8daf5d19a16d0c3a45cfdbd61f79cdabca12.
The planned pool is the union of SecurityBands2752 and SecurityClose2752
module reach in the frozen graph, non-extra signer rows, new rows
and port additions or changes. This is a broad candidate pool.
Final declaration reach may be smaller. Main files outside the pool
are still scanned and labeled separately. 123016 declarations with
a parsed statement delimiter and a body of at least 20 characters
yielded 96065 keys. Require two in-pool bodies each of at least
1000 layout bytes for a large group. There were 49 and five rank
controls. The reported ranking reproduced on a second pass.

Strip comments while respecting nested blocks, split column-zero
theorem and lemma commands, and skip balanced-delimiter assignments
and let bindings when locating the proof. Replace bound names in
ordinary explicit and implicit binders and common quantifiers by
positional tokens. Keep types, binder delimiters, projection names,
numerals and other tokens. The only permitted widening spelling
is RankStepHoldsNarrow to RankStepHolds, subject to the one-way
wide-to-narrow bridge of RankReuse2752 at 8f68d7683. In R6 the
difference occurs in the section instance outside the statement.
Do not generalize the spelling rule to arbitrary Narrow names.
The scanner is lexical. Pattern binders, nested scope endings,
notation, shadowing, strings, equation-style declarations and
section parameters can still cause false positives or missed matches.
