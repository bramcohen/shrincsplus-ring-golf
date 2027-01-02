# Assemble the concrete fresh width data at the first hits

Use the installed post-scan boundary and the four consecutive
first hits as `StageTimes`. The lower three pass predicates are
supplied by their actual report paths. The fourth uses
`Opening.SelectedReturn`. All four share the observable abort
test of terminal execution or return to the scan PC, with the
fuel limit added by the first-hit construction. Use these same
boundaries and success predicates in `JointStageCouplings`.

For a live representative and a width, build the exact `AtWidth`
record consumed by `FreshCut.price_width`. Its scan component
follows from `scanTime_live`. At a reached failure, settlement
needs the open paid-return witness only if the first stop is open
at the scan PC. An already terminal result and a fuel-limit stop
already have settlement proofs. At a passed owner stage the
typed selected return supplies closing automatically. Thus
`hstop_of_settlement` can price each failure under its preceding
successes. Asking for a paid failure report at an unreached phase
would require a physical row that did not execute.

For the physical membership used in stage three, transport
the live representative's transcript to its cut class by
`view_iff_kap`. On that same cut `cut_hq`, `cut_hmark` and
`cut_hfs` identify the frozen query, mark and history. Evaluating
the hash at the finite query coordinate then identifies
`PhysSelect.kind` with the actual `.fresh w` result. Use this
membership and the supplied `JointStageCouplings` with
`StageData.ofJointCoupling`. This constructs the exact width data
on the same installed trace, with the existing budget constants.

The two proof obligations on the report side are concrete: the
chosen lower phase pass tests must agree with their paid report
paths, and an open first stop at the scan PC after a reached
failure must be the paid `Ready` state at `i+1,j+1`.
The joint coupling record still requires a causal call schedule,
pointwise good-case domination and the corresponding exceptional
mass bounds. The assembly does not derive any of these from the
numeric caps, and the whole-run termination bound remains a
separate input to the installed stage construction.
