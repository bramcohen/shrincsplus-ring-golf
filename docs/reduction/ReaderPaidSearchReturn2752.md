# From a successful tree run to a physical handoff

In Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment,
for fixed x : Paid, d w u s t : MachineState and l : Layer, prove

    theorem Search.one_of_tree
        (r : Search x d w l (input x l) u s t)
        (hit : (treeRun x.h u l).1.pc = successPC l) :
        t.getReg .x10 = 1

The physical run starts at u, before the entry prefix. The
equivalence flag by itself concerns a different run. Split on
the result bit (result x l).2.1 = true. In the positive case use
r.tag. In the negative case r.compare.2 and flag force zero at
the report. Apply LogRows.extend_zero to the report prefix,
r.report.back and this zero. Prepend r.entry.pre. The prefix
to the miss now has length j+(i+4), where j+reportSteps l is
at most A5.allowance l and i ≤ reportSteps l by r.path. Each
of the three allowances plus four fits CYCLE_LIMIT. Finish the
prefix at the miss endpoint. Its observed PC contradicts hit
by the three concrete PC comparisons.

Consequently r.carry (r.tag.mpr (r.one_of_tree hit)) supplies a
HandedAt for this same search. Its step identifies the physical
target after the tree with the result residue. In particular the
residue equality returned by fitted_entry_success_of_matched
passes to (result x l).2.2 with no selection or determinism
assumption about another entry.

## Three-step invariant

At each stage retain Chain x d w l u and the selector residue
prescribed for the caller. From Chain.facts and the common launch
take Payment.search. At ht2 the entry's prior identifies the caller
with w. At ht1 and ht0 entry.target forces equality to input x l
because the top alternative is impossible. The preceding handoff
identifies that input with the selected residue. Thus a matching
record can be used on exactly this entry. Use the theorem above
to obtain the next handoff. Chain.mid and Chain.low extend the
invariant. At ht0 package the final chain and handoff as RingCut.
This is conditional on the launch, arrival, first target and
matching records. It does not presuppose the RingCut it produces.
