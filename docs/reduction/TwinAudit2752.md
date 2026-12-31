# Duplicate proofs in context

First pass over the 30 groups of ProofTwins2752 at 1ea72e74b9. Rank
numbers refer to its table. Base cee444f0a, supplemented by the pinned
signer and written sources for absent modules. No Lean was changed.

| ID | Stage | Owner | Evidence | μG | Layout bytes | Seconds |
|---|---|---|---|---|---:|---|
| W17.TW | 2 | astra-w17 | 30 groups, 63 declarations checked in context | 0 projected | 10523 direct trial | unmeasured |

**Direct** means the proposition is reusable without a mathematical
bridge. Two of these require making a private fact available. **Bridge**
means a proposed local conversion or common helper, pending independent
review. **False** means the existing proposition cannot be substituted
on the evidence inspected. This classification concerns forwarding one
theorem, not potential savings from redesigning a whole family.

Use the original screen's layout allowance of 96 bytes per forwarding
body. The B column counts only direct candidates. The separate bridge
column gives the body budget at stake before writing any bridge. A dash
means zero. There is no measured saving. Visibility changes, wrappers,
pruning, import order and kernel validation remain to be checked.

| Rank | Group | Verdict | B | Bridge B | Context controlling the verdict |
|---:|---|---|---:|---:|---|
| 1 | use_tight | False | – | – | Both quantify fuel n and implicit machine, lists and indices. The postcondition uses different UseOut.fair fields. |
| 2 | visit_join | False | – | – | Both child assumptions and the join result use the namespace's PricedVisit. Replacing just the result would also require lifting both hypotheses. |
| 3 | idle_step | False | – | – | Both PricedVisit arguments and the IdleClaim induction change cost predicates. The two branch-local next halves agree. |
| 4 | claimHw_of | False | – | – | ClaimHW differs in both the induction premise and result, including the fuel multiplier. |
| 5 | result, resultPrefix, priceResult | Direct after exposure | 5718 | – | Same OwnerMenu.Entry, Back, OwnerTip.Done and Result. The extra implicit entry state is unused. Expose one fresh public name in OwnerMenu2752. |
| 6 | use_entry2 | False | – | – | EntryOut changes its cost proof. The identical upper bound on blocks does not compare blocks to steps. |
| 7 | join_batch2 | False | – | – | joinSteps2 expands alike, but JoinBatchOut.fair changes. Completed and the capacity bound do not fix this. |
| 8 | fresh_turn_counted, fresh_turn1 | Direct | 3114 | – | Same Top.Mem, im and b, explicit Blocks argument, implicit lists and indices, dependent Lu[i] and Ru[j], Away and full postcondition. Forward UseTight to UseTurn. |
| 9 | claim0w_of | False | – | – | The ClaimHW premise and Claim0W result differ, including the latter's additive 100 versus doubled fuel expression. |
| 10 | visit_tip | False | – | – | Same Wf and tip, but PricedVisit requires a different predicate in the SimRun continuation. |
| 11 | Warm.basic, Flex.basic | Bridge | – | 2142 | Same Paired.History and Flex.Input. Warm.units can be 4 where endUnits is 8. Only try weakening the Warm weights toward Flex, with nonnegativity of M and the run multiplier. |
| 12 | regionPrice | False | – | – | PackedRow.together uses kernelCost. Temperature.together uses cost with a further sleeper parameter `ctx.dark - (ctx.common + ctx.extra)`. listPrice is also local. |
| 13 | three Window bounds | Bridge, partial | – | 2034 | Window, Later and Prefix have different reduction functions. Share the averaging tail after the local per-ticket bound, parameterized by the factor and its sign. Keep each local estimate. |
| 14 | Club.entry, InteriorClub.entry | Bridge, partial | – | 2000 | Included h has three different types. A half-width hit implies a full-width hit by size_pos. Positive uses a different lag, so only the first two are bridge candidates. |
| 15 | resume | False | – | – | OwnerOffer.Resumed.ctrl requires x3 = 0x100000. UpperOffer requires 0xb2000. Local Tree and saved also resolve separately. |
| 16 | answer_run and its primed copy | Direct after exposure | 1691 | – | Same LowerLeaf layer, Ports, scratch, writeHash, Signer.image and markPC. The extra Hash and d variables are absent from the type. Private back and its primed variant occur only in the witness construction. |
| 17 | terminalLaw | False | – | – | Reentry.History takes Stage, Paired.History takes Status. Released cases use different credit, availability and release hypotheses. |
| 18 | visit and visit_log | False | – | – | SaveTop.Visit, Source and cost are shared. Steps uses Signer.image versus SignerLog.image. The four helper runs in the proof are specialized to those images. |
| 19 | ready | False | – | – | Ready binds r to a local pad. Flex.t overrides the mean and its active coefficient depends on the cap. Shared.t is target .equal and active uses 2812/100000. Bounds changes too. |
| 20 | rows | False | – | – | Selects uses a local block versus the signer image. For ht0 and j = 2 the schedules already differ, 11800 versus 10611 in the second field. |
| 21 | links_run | Bridge | – | 1576 | Same slot, Linked and touched. Abstract the image in the seven-step block and pass CodeAt at 0x1054 for linkCode. Both versions have this premise. |
| 22 | step_cursor | Bridge | – | 1571 | Shared Selected and Visit, and no image in the type. The two private Cursor structures have the same seven fields. Expose one cursor and proof or convert the records both ways. |
| 23 | ring and verifier step | False | – | – | Row uses pc 19/40 versus 23/44, position versus ownIndex, and different saved-register invariants, including the verifier nonce. Images differ. |
| 24 | gridBound | False | – | – | The lets for tickets and rest match. Fine.grid selects Fine.group and a different quoteRate. At a = 3 and v = 4 the second components are 1/2048 and 4/2048. |
| 25 | lower | False | – | – | Carry and Answer come from different digest namespaces. Local prob unfolds to scans with different read and check functions. The induction's local allowances agree textually. |
| 26 | join_step2 | False | – | – | The explicit local F, le, re and functions shadow section variables alike. The same setPC witness leads to different JoinStep2.fair fields. |
| 27 | Heap.readback | False | – | – | Explicit j shadows the section j. Heap, Fields, limit and modulus belong to separate schedules. Identical field offsets are insufficient. |
| 28 | wholeContinue | False | – | – | WholeBudget.row requires lower below 768 versus reach above 256. The starts at b = 0 are 0 and 256. wholePending depends on this choice. |
| 29 | roleCount | Bridge | – | 1306 | The local D is the same complement. The local f closes over distinct rolePair maps because Sibling changes symbolGrant and symbolFlag. Abstract the role-to-rate map in the counting proof. |
| 30 | body_run | Bridge | – | 1286 | Share the identical five-field Cursor and parameterize the image via CodeAt at 4400 for the identical body words. Both sides already use the same symbolic body. |

## Checks on the proposed transfers

* For rank 8 the import chain is UseTight → UseLoop → UseTurn. For
  rank 5 the Complete path goes through ChildTip and ChildPacket to
  OwnerMenu2752, and WalkTip imports it directly. For rank 16 the
  existing path goes via JoinLeafFlags, JoinLeafDet, JoinLeafBuild and
  the lower-leaf chain to LowerLeafHash. Thus none needs a reverse
  import. Private proof-local lets do not become arguments.
* For the nine metered hits, ExactCost means cycles = steps + 147·blocks.
  Fair requires cycles ≤ 4·steps + 130·blocks and blocks ≤ steps.
  At one step, one block and 148 cycles the former holds and the latter
  fails. At one step, zero blocks and two cycles the converse fails.
  These are cost records, not claims about reachable executions.
  SimRun.conseq supplies a step upper bound, insufficient by itself.
  The old loop uses unitB with cX and cY, the meter uses unitCost with
  list lengths. A new execution invariant would be a separate task.
* At rank 11 the weaker Flex theorem precedes Warm in imports. A transfer
  in the useful direction would require moving code. Rank 13 cannot use
  a reverse import from WindowTotal to Later, since FuturePins already
  imports WindowTotal. At rank 14 FullWidth transitively imports
  PinFlexEntry. Positive.lag caps at 10, Flex.lag at 9. The bridge
  column for these partial hits is a ceiling for the screened group,
  not an estimate that every body disappears.
* Direct allowance totals 10523 B including 3114 B with no visibility
  change. The seven bridge ceilings sum to 11915 B before costs. The
  other twenty groups have zero forwarding credit, including all
  41457 B of the nine meter hits. Do not add these to existing credits.
