# Bound the three lower first hits by a witnessed endpoint

A hard block bound needs an endpoint at or after the phase
start that satisfies the stop test. It does not need the
selected first stop to be that endpoint. By first-hit
minimality the selected stop is no later than the witness,
and `runBlocks_mono` transfers the upper bound. This
distinction lets the hard-cap proofs precede the exact
classification and ordering of the reports.

For HT2, HT1 and HT0 use their ordinary handoff PCs as the
three lower pass tests. A successful `Following` supplies
the next HT1 request PC, the next HT0 request PC, or the
ring entry `0x69cc`, respectively. A terminal state or an
open scan PC is an abort under the existing test.

Start at an actual row request. `evaluated_lower_report`
reaches either termination or the typed report, and gives
an increment at most the row's `rowCost`. In the tag-one
branch, `evaluated_lower_handoff` reaches `Following` with
zero extra blocks. In the tag-zero or tag-four branch use
`lower_back` then `Back.exit`. Replay the latter via
`FixedSegment.reach_after` with zero extra blocks. The
endpoint either is terminal or satisfies `Cut`: its `Ready`
branch gives an open scan PC, and its rejection branch
can be extended with `LogCap.reject` to a terminal state
with the same block count. In every case this supplies
the desired stop witness with no increase to `rowCost`.

The hard comparison for the phase charges from its own
start. If the request occurs at or after that start with
the same block count, the witnessed endpoint is also at
or after the phase start, and gives the cap on the
first-hit charge. The fresh paid launch supplies this
request premise for HT2. HT1 and HT0 still need the
identification of their reached starts with the preceding
typed handoffs. In order HT2, HT1, HT0, the actual row
caps are 2,100,738, 2,210,764 and 1,866,859. They fit the
joint record's 2,100,739, 2,210,765 and 1,870,411.

The owner report's generic 2,746,229-block bound is larger
than the three width-specific hard caps 2,061,372,
2,078,683 and 2,102,862. Use the existing exact owner
menu/bank accounting for that fourth field. The lower
hard-cap proof does not supply the good-case stage costs
or the failure and exceptional probabilities.
