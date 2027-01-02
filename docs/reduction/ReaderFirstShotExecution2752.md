# Compose the first-shot execution at signing fuel

Let `x` be the particular paid caller, `w` its HT3 launch checkpoint,
and `v` the physical owner RingCut returned by the clear-first-shot
argument. Keep the witnesses from `firstPaidArrived_with_dispatch` and
`physicalLaunchGoal` in that argument. Their two certificates pay for
the exact transitions from the actual signing input to `x.t` and then
to `w`, with bounds 4416150426 and 5833.

For one physical handoff `HandedAt`, concatenate its search entry prefix,
search report prefix, and tree prefix. If their lengths are (k,i,j),
the corresponding fields give

    k + reportSteps l ≤ allowance l
    i + Retry.allowance x.p l ≤ reportSteps l
    j ≤ Retry.allowance x.p l.

This is the same calculation used in `Search.pass`. The endpoint is the
handoff's incoming checkpoint for the next layer, before its reveal
suffix. There is no extra reveal charge at that join because the next
handoff's search entry starts at that exact checkpoint. The two constructors
of `Chain` below its top case supply the HT2 and HT1 handoffs. The
`RingCut` witness adds the HT0 handoff. Summing their allowances yields
2093000913. The three stopped paths may have different stops. Apply
`execute_through_prefix` to each at its own stop predicate, carrying the
ordinary interpreter's remaining fuel from one result to the next.

The owner certificate from the actual RingCut retains the exact successful
halt and its salt with bound 700000359. Thus the spent steps up to the
halt, plus one to perform the halt ECALL, are bounded by

    4416150426 + 5833 + 2093000913 + 700000359 + 1 = 7209157532.

This is below `CYCLE_LIMIT = 2^36`. The exact spent counts and the
residual inequalities justify the intermediate natural-number subtractions.
In the remaining positive fuel, `execute_halt` gives success with the
halt state unchanged. Apply `Submission.run_output_of_success` to read
the actual signature. The first-shot witness retains the same key,
message, and hash as the caller, and the owner certificate identifies the
returned salt with that caller's salt. The active owner observation and
the actual first selection remain premises of this implication.
