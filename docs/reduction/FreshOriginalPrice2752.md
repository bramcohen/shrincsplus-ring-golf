# RL-02. Original-domain price using submission termination

Fix any finite D covering the plan tree and each installed signing
footprint at sk. Work on those same tables throughout. Assume
images2752.Termination, already a separate goal of the submission.

For g and m take the hash extend D ∅ g. Specialize termination to
.sign and (sk,m), then rewrite run_cycles. If the execution at
CYCLE_LIMIT had unfinished exit, execute_unfinished_steps_le would
give at least CYCLE_LIMIT cycles. Thus runOpen at that endpoint is
false, uniformly in g and m. This argument needs no bound on the
number of live cuts. In particular SetupTrace.terminal, which says
only that a cut is absent, is not the justification for this step.

Apply hfresh_live_domain for each message, index below 2^25 and
level, with the resulting endpoint fact. The stage supplier now
takes q in D with q.val = scanQuery of a live representative.
The other premises are the two call gaps and coverage. Use the
same sheetInner at every message. The frozen inequality follows by
frozen_of_segments and the two inner inequalities and owner cost
by the sheetInner lemmas. With the skip bound this gives StageLaws.
Pass the given setup and replay on these very traces, the two
footprint inclusions and the fixed KeygenTie estimates to
sign_price_of_msg_traces. The conclusion is the installed mean
sign price bound 2^16. This is conditional on termination, setup,
replay, skip, the gaps and the stage data and introduces no new
certificate requirement for scan coverage or fuel.
