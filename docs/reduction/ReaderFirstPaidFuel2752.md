# Keep the first paid caller's fuel certificate

Use the same construction as `firstPaidArrived` and retain the step
witness returned by `dispatch_banked`. In that construction, the old scan
state is exactly the evaluated startup state `x.v`. The enumeration begins
at index zero, and the certified dispatch lands at the exact paid state
`x.t`. Keep the equality `x.old = x.v` and the witness

```lean
∃ n c, Steps SignerLog.image (LogCap.reply x.old x.a) n c x.t ∧ c ≤ 413
```

alongside the existing `Arrived` proof. The old theorem follows by
projecting the certificate away. Selecting the correct dispatch constructor
uses the same computed selection equation as the old proof.

The bootstrap count follows from `x.returned.boot`. Its room inequality
bounds the evaluation of `bothRun` plus 33 steps by 4416150000. The
`boot_before_scan` result identifies that boot result and its step count
with those of `bootRun`. Transport the state's register and memory premises
along this equality, then use `startup_first` to bound `frontSteps` by
4416150000. Its state and count are those of the scan-stopped interpreter.

The stopped-run transfer at `CYCLE_LIMIT` yields the exact terminal
projections of the ordinary interpreter with `CYCLE_LIMIT - frontSteps`
fuel from `x.old`. Apply `LogCap.call x.scan` to take 12 ordinary
instructions and the single hash instruction. Its query identity gives the
reply `x.a` under `x.h`, and the resulting state is `LogCap.reply x.old x.a`.
The retained dispatch takes at most 413 ordinary instructions by
`Steps.le_cycles`. Thus the remainder after the path to `x.t` has fuel
`CYCLE_LIMIT - (frontSteps + 13 + n)`, with the deducted count at most
4416150426. The HT3 launch subsequently spends at most 5833 of this fuel.
