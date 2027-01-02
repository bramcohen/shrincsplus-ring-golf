# From a clear measured row to a real handoff

The reverse cascade assumes rec0 is present. This does not follow
from clearAt by abstract selector logic. For example take no success
records and an empty zero predicate. Separation holds vacuously and
no selected output exists. In particular the keep test cannot be
treated as a test of rec0.isSome.

## Full block equality

For every j : PaidCell D p l, its query has first component zero.
Otherwise offerOf is none and classifyQuery is either framed or
other, depending on the frame test. Both have no HT address and
no placeOf, contradicting the row stored in j. The row address
indices index (layerNumber l) and judgeIndex l agree by cases on
l. Hence the query satisfies PaidRow and paidRow_direct applies.
On a fitted launch with direct agreement, shift_paidCell_eq_reference
now identifies the shifted block with the actual hash on **every**
cell. This proof concerns only the three upper blocks. The owner
row is outside its scope.

## One clear step

In the setup of ReaderPaidReverseCascade take l and the current
Chain at before, an incoming c, and a proof that every actual entry
there has target c.val. Suppose

    ¬ paidVisit p l (tau hb (layerNumber l).val (treeNumber p l) y)
        c (fun j => y j.val)

with p = x.p and y the shifted table. Take Payment.search on the
incoming checkpoint from Chain.facts. Build TaggedLeaf using
entry.builderInputs, entry.commonBuild and taggedLeaf_of_builder
at the actual endpoint schedule. If the physical tree misses,
the launch, entry, full block equality, identical address, target,
tagged leaf and this miss witness paidVisit. This contradicts
the hypothesis. Thus Search.handoff_of_tree gives a HandedAt.
Apply paid_record_with_rows to this same hit. Its seen map matches
the measured block by full equality, so select_of_success gives
a selected b and the outgoing residue at the physical row. Rewrite
it by the handoff step. This proves the step without requiring
a selected success in advance.

## Threading

Start at Chain.top with the selected top record and carry from
top_record_of_fitted_launch. For each of ht2, ht1 and ht0 the
preceding selector equality makes Step.tag present with the correct
tree and c. A paidVisit would witness the corresponding W by that
tag, contradicting the appropriate conjunct of clearAt. The
representatives and the entry targets are those of
ReaderPaidReverseCascade. Thread the actual handoffs by Chain.mid
and Chain.low. The last one supplies RingCut and the selected rec0
identifies the owner residue by clear_ownerCarry_of_rec0. Thus
the full measured keep hypothesis suffices for the paid stages by
mem_keep_decisions_iff, retaining its owner success for later use.
