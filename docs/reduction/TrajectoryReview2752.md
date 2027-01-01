# One trial for the writer and the release

Conditional review of NonceJoint2752 §3 at 40047e9e7 with the
scope, winning, issue and alarm notes at that commit. The targets
are the arguments of ReaderPopulation2752 at b15134d40, applied
at line 287. The hypotheses include the OnDraw realization and
reached physical comparisons for that realization. This does
not provide either the catalog or the population law.

## From advance back to the writer

For 8.5 specialize NoncePanelPrior2752.issue_advance at 82f9d3cd9
to the ordinary selector and the priced Match of 5.6.4. For each
sign node use the supplied opening and pack at the issued key of
its actual output. The bind in the statement uses the row at that
very key and invokes pack with the same argument. In particular
the continuation and the release flags in supply are fixed by
the node equation. This gives Agree (i+1).

For 8 and 1.1.1.13.4 a necessary direction is the following
in the context of Uniform2752NonceTrialStep at 0254befc1.

~~~lean
theorem writer_of_next (ag : w.Agree u) (next : w.Agree (u+1)) :
    ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x u) := by
  unfold CappedWriter.Trial.Agree at ag next
  rw [real_succ, run_succ, ag] at next
  exact fun diff => diff next
~~~

The two sides of next after rewriting are the two sides of
the inequality in PlayerPathReal.Diff line 65. No inverse for
the machine step is used. Apply scope_writer of
[TrialScope2752](TrialScope2752.md) at the agreed grid prefix.
Its first conclusion supplies ag for both 8.5 and writer_of_next.
Compose the latter with the forward implication on Diff to
exclude grid disagreement. For fits use Trial.fits after OnDraw
rewrites, with no agreement hypothesis. For hIL use launch_on_draw
without Keep or either exclusion. The launch witness changes
only in its prefix equation, leaving Active and Fits fixed.

## The dependent argument of Installed.writer

For 1.1.1.13.5.7 assume the physical comparisons in NonceWinning,
NonceIssue, NonceAlarm and ReaderLaunchWitness for this same run.
Use the six premises of release_pair at 0254befc1 lines 136ff.
Write H for the grid destination and es for the history projection
at N. Obtain Machine by the full oracle replay of NonceWinning,
using agreement at N. Retain m, d, need, the log and the ordered
query suffix from that replay. Membership alone would lose the order.
Take xs to be the sd projection of historyCore at es and take y
to be the projection of H at the message query of d. Thus both
equalities in Installed hold by reduction.

Define present and rows from the ordered comparison for this d
and es. For any proof a of the actual reads, specialize the
literal supplier to S = (rows a).steps a. Use present a for
writer_of_issued. Its ag is the full prefix premise, small follows
at each prefix by scopeWalk, clear by the two exclusions and off
by projecting the exclusion of I or L onto I. Use the prior
opening comparison for lookup and the literal comparison for
bind at S. This gives exactly SameOpening at the dependent index
in line 123. A separately chosen packet with equal final bytes
would not discharge this field. If the supplier uses Machine.actual
as its read proof, proof irrelevance identifies it with a.

Finally use covered for point2752 and the inclusive endpoint fold
for alarm with the same table and starts as in historyCore.
These are implications, so construction of the pair requires no
event hypothesis. Package Machine and the inhabited Installed
before applying [ReleaseChoice2752](ReleaseChoice2752.md).
This review checks the application given the physical suppliers.
It gives no independent proof of the literal comparison.
