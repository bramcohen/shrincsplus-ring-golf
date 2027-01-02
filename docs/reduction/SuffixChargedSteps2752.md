# RL-41. The fee component

Transcribe Carbon3SuffixBillRepair2752 section 4 at f6d3747381 with the
following interface in the installed namespace.

```lean
theorem installed_rowFee_le_chargedCount
    (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    rowFee (LiveFees.r6Row S.B GD ω) (Q - 6) ≤
      ((installedChargedAsks S ω).card : ℚ) * floorQ
```

Here installedChargedAsks filters Fin (Q - 6) by the actual states at
the installed grid service. Accept a snapshot exactly for an ask with
frame q = none and either q = starQuery or cached q es = none. In
particular a cached star counts. Use a proposition with classical
decidability for the filter.

First prove the implication from a classified index for general B and
GD assuming only that upper cells are unframed. First asks use unframed
on Form. Star uses the padding low byte 255 and needs no cache premise.
HitMid and the nondeep HitDQ case carry cache misses and successful
decodes, so mdecode_none and qdecode_none force byte 231. DeepEvent
also carries a miss and has byte 231 by deepAt_some and deep_low.
HitUp uses the upper-cell premise and its miss. A frame would give a
message by frame_eq, hence byte 3 by msg_low. For the installed data,
gateFields identifies the upper set with the menu upper data. Apply
Physical.upper_low to get byte 0 or 4. This discharges the premise.

Each live kind has one tick by its row definition. Thus actionTable2752_valid
bounds its fee by floorQ. Unclassified indices have row 0 and zero fee.
Sum the indicator bound on Fin (Q - 6) using Fin.sum_univ_eq_sum_range
and sum_filter. No comparison between different runs is used. Injection
into posterior charged indices remains a separate obligation.
