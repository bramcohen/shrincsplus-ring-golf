# Retained bank at the first canonical live scan

A stopped `Prefix im h C s t n` excludes `C` from the actual states
at every raw fuel `k < n`. Prove this by induction on `n`, using
`Prefix.split` for the first instruction and `Prefix.cancel` for the
shorter prefix. At zero raw fuel the state is `s`, and `split` gives
`¬ C s`. At successor fuel the first instruction either executes
ordinarily or takes a valid hash response. The corresponding raw
evaluated-execution equality gives the state of the shorter run;
charging cycles and compressions leaves that state unchanged.
This also proves the claim for the final state when its raw fuel is
precisely `n` and the endpoint is compared with `observe` at zero.
The stronger `TimedCalls.of_stopped` already supplies unfinished
state equality at `n` when the exact tape is present.

For the installed signer startup, retain the actual scan-stop prefix
from `startup_first`. Its proof changes the boot prefix to the
weaker `scanStop` predicate using `less_stops`, then appends exactly
33 ordinary instructions from the boot checkpoint to `firstScan`.
It supplies both stopped witnesses before using `finish` to identify
the evaluated startup state. Keep those witnesses with the same
observed length and tape, since the subsequent API's `ExitLink`
would only retain exit status equality.

At a live first canonical cut, `canonical_paid_startup` identifies
the root pair, tree and mark. The proof of `Returned.initialKept`
already obtains `ScanKept` at the very state
`evalWithAnswerFn h (startup sk m)`. Expose this particular state,
rather than an existential state constrained by exit status alone.
Its `BankFrom` follows from `banksAtBoot` and `Returned.keptBoot`,
transported across `first_mem`. Its `Ready 0 0` is exactly the one
proved by the same `boot_front` invocation.

Use the stopped startup trace to identify the raw execution at the
observed fuel `n` with that startup state. The boot time bound and
33-step suffix put `n` strictly below `CYCLE_LIMIT`. Thus `n` is a
witness for the existential defining cut zero. If the minimum were
earlier, its Ready state would have `pc = 0x1238`, which is `scanStop`.
The prefix exclusion rules that out. The canonical cut time is `n`,
so it has the exhibited `BankFrom` and `TopBank` witnesses. This is
an initial invariant, while bank preservation through later scan
edges is a separate required induction.
