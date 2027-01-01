# Bounded first-hit times for the fresh signer stages (RL-02)

Use the existing Chain.stageEnd and the installed-sign context of
SignLogCapMomentTail2752. The stage test StopC is the disjunction
of a closed run or fuel, the stage's Next predicate, and the same
next-cut predicate at every stage. FailC is the first or the last
alternative, so it implies StopC at every stage index. Let
e0(g) be a bounded initial scan time. For an eligible live row it
is cutTime+13, justified by FreshScanBoundary2752 under a terminal
run at CYCLE_LIMIT. Dead rows may take zero. Denote the successive
Chain.stageEnd times by e_k.

All e_k are at most CYCLE_LIMIT. Induct from the bound on e0.
If e_k is bounded, CYCLE_LIMIT is a time at or after it where
StopC holds by the fuel alternative. The least stop is therefore
at most CYCLE_LIMIT. Chain.stageEnd_mono supplies the four
monotonicity fields in the concrete StageTimes with

    tScan = e_0
    tHT2  = e_1
    tHT1  = e_2
    tHT0  = e_3
    tOwn  = e_4.

The common failure alternative gives collapse. If it holds at
e_k, then e_k itself is a candidate for the next stage. The
least stop cannot be earlier than its starting point, so
e_(k+1) = e_k. Inducting yields equality with e_k at every later
boundary. This proves the time-collapse conjuncts of
hstop_of_collapsed_times once each succ flag has been identified
with passage. It does not on its own show that the next fee costs
no extra blocks, or bound the value at the next cut.

For replay, fix rows x and y with the same start time and equal
replayed run records at every step through e_r(x). Here the run
records must include the common context used by StopC, not just
the final machine state. Induct on k ≤ r. By the induction
hypothesis the starting points e_k agree. At the reference
e_(k+1)(x), StopC holds. Replay implies it also holds for y there.
At any earlier candidate for y after that common start, replay
would give an earlier candidate for x, contradicting minimality.
Thus the first hits agree. The reference case has a hit because
of the bounded fuel alternative; no fallback of firstAfter
is used.

The actual stage-specific Next predicates still have to identify
the intended HT1, HT0, Owner and terminal endpoints. The bounded
and collapse arguments use only the shared fuel/next-cut branches
and do not assert those endpoint identities or any cost estimate.
