# An exact cylinder at a reached shared stage

Fix a message, scan `i`, paid level `j`, cut class `c` and shared
stratum `s`. Use the shared entry event of `TailEstimates`, the
installed `sharedNext` schedule, the stage-end times `e k`, and
the stage observations `Obs k` of `Chain.stageObs`. The reach
event at stage `n` requires the shared entry and passes at all
stages `k < n`.

Take a reference table `g` satisfying reach at stage `n), and
let `T = e n g`. Let `S` be the coordinates of the finite table
`D` in the following union:

* The keygen calls on `g`.
* The signing calls through time `T` on `g`.
* The seed coordinate and the scan coordinate of `i` on `g`.

Then the intersection of reach at stage `n` with
`Obs n h = Obs n g` is exactly `Cyl S (fun q => g q) h`. The
last two coordinates make the context explicit even when a
boundary stops before the scan answer is revealed. If a query is
outside `D`, both extended hashes already agree on it.

## Agreement on the cylinder implies reach and equal observation

Agreement on the keygen and signing calls gives equality of their
call lists and revealed tables by `calls_on_calls`. Equal
reveals at `T` give agreement of the evaluated run and reveals
at every smaller time by `runAt_det` and `obsAt_mono`. The
named seed coordinate fixes the seed reply. Index congruence
then fixes the scan coordinate, and the named scan coordinate
fixes its reply.

The live current cut is at or before the prefix end `e 0 g` by
`le_e0C`, hence no later than `T` by stage-end monotonicity.
Apply `cutsG_agree` using the identical reveals at `T),
keygen view and seed reply, obtaining the same current cut and
cut class `kap`. In particular the keyed mark and the selected
history agree by `fsAt_class`. The common scan reply fixes
`kindAt` and `stratAt`. Thus the new table satisfies the same
shared entry event and the entire `ctxOf` agrees, including
its entry-event component.

The prefix endpoint exists on the reference run. Apply
`prefix_segment` from the live cut using `lower_supply`
at each counted row and then `FixedSegment.reach_after`.
This supplies a `hitAt` candidate for the least time in
`prefTime`. Its least candidate time is `e 0 g ≤ T`.
The two candidate predicates agree up to `T`: the old cut time
agrees, the run states and exit flags agree, and `stop_congr`
transports the prefix stop across the shared seed and scan
answers. The `Nat.find` comparison `Cuts.find_agree` gives
`e 0 h = e 0 g`.

Induct on `k ≤ n` to show equality of stage-end times. After
the common start of stage `k`, its next stop exists because an
endpoint at or past the fuel limit satisfies `StopC` through
`¬ openC`. On the reference run the least stop is at most `T`
when `k+1 ≤ n`. Up to `T`, `runC` agrees on both tables by
run equality and context equality. Therefore the candidate stop
predicates agree up to `T` and `Cuts.find_agree` gives the
same least stop. At each common endpoint `PassC) agrees, so
reach is preserved. The time list and the observation at the
common time `T` agree, proving equality of `Obs n`.

## Equal observation implies agreement on the cylinder

From `stageObs_times` with `k=n`, the two stage-start times
agree. Equality of the observation at that time gives equality
of the signing reveal, the keygen view, the seed reply and the
scan reply. Equality of a reveal pins every coordinate it
reveals on the reference run, since its entry is `some (g q)`.
The two named replies pin the remaining coordinates: the scan
coordinate is the same on the two tables by seed agreement.
This is exactly agreement on `S`.

An observation class missed by the reach event contributes zero.
For a witnessed class, the exact cylinder removes the need for
a separate partition assumption at the entry to a shared stage.
The physical ordinal request map and its weighted good-cost and
defect bounds inside that cylinder remain separate obligations.
