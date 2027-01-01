# Initial owner-walk invariant

Use the installed state as the fixed start parameter of
`LiveAt` and `entryAt` from `SignLogCapWalkReentry2752`.
The latter updates only PAD with the current state's value. At
startup, `entryAt_agree` and `entryAt_pad` supply the cache and
frozen reindexing. Initial liveness uses `Account.empty` and
`Cut.rootFresh 0`. The `LivePlus` wrapper also includes the table
and degree bounds from `OwnerStart.tip_inputs st.search`.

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

## Local edges and assembly

Use the port's existing `edge_offer` for both empty and paid
branches. On a continuation it updates the cache reference to
`entryAt t₀ t` and proves `LiveAt` at the same initial parameter.
The root-pending reserve increases by 38 and the paid debit releases
56, giving slack 18. These figures are measured from `reserve` and
the debit equation in `paid_edge` by exact subtraction.

Case-split the live witness's cut. The back cut at row one uses the
root rule. Any other back cut has row at least two from `At`. Root
fresh, root pending, offer, scan and down use their existing local rules.
The remaining rules in this port are seek, tip and pair. On a
tip the fixed table and degree premises come from the same
`Start.search` used by initiality. With all local rules supplied,
`walk_of_edges` gives the bounded segment and the top-segment caller
uses the same tree and mark. A remaining local rule is an open premise
until its Lean supplier is integrated and checked.
