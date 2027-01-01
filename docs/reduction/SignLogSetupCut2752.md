# The initial fee on the concrete signing trace

This is the setup witness for CERT.3.2.2 on the same segment trace as
CERT.3.2.8. Source statements were checked on bundle e at
`7bb3d51cd0911d6710477e3394e0d5f4b9f1e1a7`. The constants below are
exact, measured by inspecting the cited definitions. The path-to-segment
argument below is paper work.

## Construct the trace

Fix a key, message and table, and write `x` for their message/table
sample. Use `treeK sk` and `markK sk` from
`SignLogCapMomentWitness2752`. For each fixed message, supply
`CertificateSegments` by restricting `fee0`, `stepFee`, `live0`,
`nextLive` and `kindAt` to that message, with the same `readyOf`
throughout. Restriction commutes with `segmentLive` and `segmentFee`
by induction on the cut index. Thus `sheet_trace` has the concrete
`msgTrace` fee, liveness and kind. Lifting to `traceOfMsg` retains
these fields pointwise. `SetupTrace` has no field involving `inner`.

## Charge the ordered top path

In `SignLogCapMomentTopTrace2752`, `top_call_trace` gives an installed
`Path` from `Signer.Entry.treeState z` to the top return, with the
ordered query list of `topTree sk` and a `PackedTopBack` there. Its
state and mark agree with `treeK sk x` and `markK sk x` by
`keyed_top_state` and `markK_eq`. The path is available in both the
hit and miss cases.

The following conversion uses all three fields of `Path`. Given a
`FixedSegment` continuation at the endpoint with block allowance
`b`, the whole path has a `FixedSegment` with block allowance
`listBlocks qs + b` and some natural residual allowance. Prove this by
induction on the `LivePath`, generalizing the query list.

* At length zero, `TracePrefix.zero` makes the list empty. Use the
  continuation directly.
* At a positive length, `Prefix.split` gives that the start is
  outside the cut. In an ordinary step, use `Prefix.ordinary` and
  `TracePrefix.ordinary` and cancel them from the given prefixes.
  The list is unchanged because the cancelled prefix is empty. Lift
  the induction result through the one ordinary `Steps.step`.
* In a hash step, similarly cancel `Prefix.hash` and
  `TracePrefix.hash`. The list is the current `hashInput` followed
  by the remaining trace. Lift the induction result through
  `FixedSegment.hash`, then use `listBlocks_cons` and associativity.
  Each repeated query is charged at its position in the list.

Use `top_exit` of `SignLogCapEntry2752` as the continuation.
It gives a segment to `Ready z tree h mark 0 0` with at most one
compression block, including the closed miss branch. The caller's
four ordinary instructions are accounted for by
`Signer.Entry.setup` in `entry_at_cover_price`. They add zero
compression blocks. The segment from the initial state therefore has
allowance `listBlocks (calls h (topTree sk)) + 1`.
By `compBlocks_eq_listBlocks`, `KeygenTie.model` and
`compBlocks_map`, this allowance is exactly
`treeCost KeygenTie.plan sk x + 1`.

## Bound the fee recorded at cut zero

Apply `FixedSegment.reach` to obtain a fuel `k` at which the
evaluated run has this block bound and is either ready at level zero
or has exited. Let `L = CYCLE_LIMIT = 2^36`, from
`ShrincsGolf/Parameters.lean`.

* If `k ≥ L`, `runBlocks_mono` gives the bound at `L`. The
  initial cut fee is either that total or a prefix fee at a time
  strictly below `L`.
* If `k < L` and the run is unfinished and ready, `k` is a
  candidate in `Cuts.cutAt` at zero. Its least witness is at most
  `k`. Its payment count is zero, so the guard of `Cuts.status`
  holds. Charge the prefix to the least witness by monotonicity.
* If `k < L` and the run has exited, `evaluated_execute_split`
  and the stopped branch of `resume` make the compression count
  at `L` equal to the count at `k`. Bound the initial fee by that
  total, whether an earlier ready cut exists or the fee uses the
  total directly.

At cut zero the payment count is zero whenever the status is live,
by definition of `Cuts.cutAt`. At cut `2^25`, `trace_guard`
and `terminal_of_guard` give status `none`. This cut bound is
measured from `SignLogCapMomentTrace2752`. The terminal fee equals
the actual signing charge by `trace_fee_terminal`. Together with the
initial fee bound these supply the four fields of `SetupTrace` on
the canonical trace.

The path conversion and these field applications remain to be
checked in Lean. Skip still needs the local skip and live unread
class laws for this trace. Replay additionally needs the tail fiber
bound. The setup argument uses no assumption about those laws.
