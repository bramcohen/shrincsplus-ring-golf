# Missing output on the actual top pair

## Approach

Prove the contrapositive of `TargetStages.ActualCover` at a fixed hash.
If the abstract physical loop issues, follow the loaded sign execution
to a successful exit. Use a bound on interpreter steps since
`Submission.run_output_eq_none_iff` reads the exit at that fuel. A bound
on compressions alone allows an early rejection.

## Estimate

A skip needs at most 72 + 2 + 322 = 396 steps by `SkipRun`. A selected
digest reaches the paying state in at most 72 + 2 + 1 + 314 = 389 steps.
Decoding and following the saved path to HT2 adds at most 5,833 steps,
leaving that entire part within 6,222 steps. Reserve 396 per digest and
a separate allowance per selected visit. For example, allowing 2^30
startup steps and two billion steps per visit including the 6,222 gives
66,361,296,896 steps, leaving 2,358,179,840 below the interpreter limit.
The proof keeps the allowances as parameters. This example checks the
arithmetic only. The bounds on the startup and lower paths are inputs.

## Proof

A prefix of at most b instructions preserves the exit for every residual
fuel after adding the exact length of the prefix. These relations compose.
An ordinary step sequence and a valid hash call both give this relation
because charging leaves the exit unchanged. The stopped startup program
has this property by induction on its step bound, including when the
stop is already true or an instruction is invalid.

Induct on remaining digest fuel n with k slots and an actual live state.
The budget is 396n plus k times the selected allowance. The abstract
success premise excludes either zero counter. The loaded message gives
the identical digest query in the machine and the abstract visit.

* On a skip use the exact skip execution. Success of the suffix forces
  positive remaining digest fuel. The skip invariant preserves the log
  and restores a live state with unchanged history and slot count.
* On selection use the physical route, coordinates and log scan. Its
  exclusion branch contradicts selection. From the paying state decode
  and walk the saved HT3 path. At HT2 use the local paid path evidence.
  If the stage model succeeds it must reach a successful exit. If it
  fails at a stage and the remaining counters are positive it must
  resume with that failure prepended. No resumption is required at zero.
  The abstract retry success premise rules out those zero cases.

The actual pair determines the mark for this induction. The startup must
establish the live state with empty history and a zero failure log.
The local paid evidence must concern the same reachable states and hash.
Agreement with the guarded visit follows from the startup and reached
query predicates in `SignLogTargetMatch2752`. Finally apply the induction
at the loaded state and the interpreter limit, then use
`RetryPrefix.gaveUp_iff`. The separate cycle-cost obligation is unchanged.
