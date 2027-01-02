# Last-level exclusion at the reached HT first stop

Let `n < s.val`, let the cut be at paid level 14, and let `a = e n g` be
the canonical start of the current shared stage. Write `k = s.val - n`.
This is 1 or 2, so the current request is HT0 or HT1. Assume that the start
is a physical `StageEnd` for `layerOfNat k`. At `n > 0` this fact follows
from the preceding pass via `sharedNext_iff_stageEnd`; at `n = 0` it is the
successful shared-prefix outcome.

A putative Ready at `e (n+1) g` makes the global execution open at that
time by `ready_run_open`. The stage times are nondecreasing, and
`runOpen_down` therefore makes the execution open at `a` as well. The
`StageEnd` witness supplies the original `ScanAt`, selected place, decoded
caller, current `Request`, and count tables. Apply
`last_ht_request_stop_window` to obtain the physical following or rejection
time `b`, with `a ≤ b` and no unchanged Ready from `a` through `b`.

This time is a candidate for the canonical `StopC`. If it is outside the
fuel, the stop is immediate. Otherwise a following state gives `Next n`
by `sharedNext_iff_stageEnd` using the original selection witnesses. A
rejection at PC `0x136c` is the rejection alternative of the cut with
paid count 15, whose `Active` condition fails. Therefore the least stop
`e (n+1) g` is at most `b`. The supposed Ready lies in the excluded interval.

This bounds every reached HT stage after its actual request has been
established. It uses neither the defect-mass conditions nor a cost estimate
at the next stage. The initial prefix branch still needs to exclude an
unchanged Ready before a physical request has been reached.
