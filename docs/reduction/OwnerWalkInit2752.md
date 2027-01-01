# Initial owner-walk invariant

For the installed owner start, choose the installed state as the initial
entry index in the rebased predicate from OwnerWalkResumeFrame2752.
`OwnerStart.tip_inputs st.search` gives the table and the two degree
bounds for that index. Initial liveness uses `Account.empty` and
`Cut.rootFresh 0`. No simulation across a resumed offer is needed for
this entry witness.

Use `Store.start` and `Ready.clearBanks` from the same installation.
The two root-child head banks have empty lists and each head points to
its own zero terminator. The head address formula, range and alignment
give access validity and injectivity. `cacheAtSeek` clears only the
active owner keys using the height read from the installed state.
The installed frame and ready registers supply `TreeRegs`, the
root's left pointer and both halves of the zero control word.
`Ready.emptyCursor` supplies zero controls for every resting internal
frame. For retained data, use the start retry and link, the source path
table and offer table transported to this state, and the decoded row
word. The initial frozen and position equalities are reflexive.

The initial count and PAD are measured by source inspection at
`e1c68838ba258e771e3325586e015ccac6b15418`, using
`DebitReadback.credit` and `startPad`: count 1,150,000 and PAD zero.
All other usage coordinates are zero by the definition of the empty
account. The first three `OK` fields reduce to the budget projections.
In the ordinary field, all terms except the slot charge and root
reserve cancel, so the excess of the budget over the potential is
`64 * (slotsF H - H)`. The following values are measured by exact
integer arithmetic from `caps` and `depthSum` in
`SignLogCapChildReserve2752`.

| Height | Slot capacity | Initial ordinary budget excess |
| --- | ---: | ---: |
| 4 | 54,916 | 3,514,368 |
| 5 | 56,420 | 3,610,560 |
| 6 | 63,620 | 4,071,296 |
