# Transfer a stopped prefix to the signing interpreter

Fix an image (I), answer function (h), stopping predicate, and start state (s).
Let ((t,c)) be the evaluated result of `selfRunUntil I stop k s`.
For every (F \ge k), executing from (s) with fuel (F) gives the same exit
and state as executing from (t) with fuel (F-c.steps). This is an equality
of terminal projections. The prefix can charge cycles and compressions.

Use `KeygenPath.selfRunUntil_sim` at fuel (F). For a reported pair ((u,d)),
choose the continuation `execute I (F - d.steps) u`. The postcondition
identifies the reported pair with the actual state and cost. Thus the
continuation on both sides of the simulation is the same oracle computation.
Every oracle execution simulates itself with equal state and exit, by
induction on its oracle computation. The pure case follows by reflexivity.
The query case uses the same query and the induction hypothesis for each
answer. The state and exit are invariant under charging the prefix cost.

Evaluate the simulation at (h), then evaluate the bind. This gives the
claimed equality with residual fuel (F-c.steps).

For an `Issue.Prefix I h stop s t n`, the prefix equation at zero remaining
fuel identifies `observe I h stop n s = (t,n)`. Apply the transfer with
(k=n), (F=f+n). Thus an ordinary execution with fuel (f+n) has the same
exit and state as one with fuel (f) from (t). Different stopping predicates
can be used for successive segments because both conclusions concern the
ordinary interpreter. For segments of lengths (n,m), use fuel (f+m) in
the first application and (f) in the second.

For startup the stop run already uses `CYCLE_LIMIT`, so use the first
statement directly at that fuel. Its returned state and step count come
from `LogCap.startup_first`. Drop the certified step count from the original
fuel, then transfer each dispatch, query, launch, handoff and owner suffix
in order. The final halt instruction needs one unit of remaining fuel.
