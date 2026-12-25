# What `Uniform2752PaidBridge` leaves: the four fields of `PaidFacts2`

`Uniform2752PaidBridge` builds `bridge2 T mark visit m s` (state: history of failed places plus the
tape of salt answers so far) and proves `visit_eq_attempt`, `next_paid`, `next_counters`,
`access2_start` (now with `ready_start : ∀ x, cj.ready (2^25) 26 [] x` as an argument, as in `gives_up_run`; it is `readyStrong_start` for the strong candidate), `PaidFacts2.moves` and `PaidFacts2.bound`. It covers `loop`, `access`, `start`
and `valid` of `PaidSignPrefix.PrefixEvidence`, given the four fields of `PaidFacts2`. Not covered:
`paths` and `initial`.

| field | statement | where it comes from |
|---|---|---|
| `ready_tape` | `ready n k fs (g, w)` does not change when `w` is replaced by `w'` that agrees with it on the entries `i < 2^25 - n` | the definition of `ready` in the `RunJob` of the candidate: if `ready` is a condition on `(n, k, fs)` and on the locked coordinates only, the field is `fun _ _ _ _ _ _ _ h => h`. It fails if `ready` constrains the tape beyond the entries already drawn. For `candidate_strong` (`ready := ReadyStrong`): `good` and `Established` read `x.1` and `x.2 (pos n')` at attempts `n' ≥ n` and the table of `x`, so the field holds if those tape entries are the ones with `i < 2^25 - n` untouched by the redraw; the orientation of `Refresh.pos` against `n'` is the open check |
| `empty` | `1 ≤ V 0 k st` where `ready 0 k st g` | `Alias29.SignRetry.PaidLoop.Allowance.history_stop` (`RetryHistoryPrices`) with `V n k st := historyValue slots k`: it says `1 ≤ historyValue slots k` for every `k` |
| `stop` | `1 ≤ V n 0 st` where `ready n 0 st g` | the same `history_stop` |
| `paid` | `(access2 cj).Paid (loopAt T mark visit m s D) V` | one step of `history_step` (`RetryHistoryPrices:80`) at `V := historyValue slots`: it needs `Prices` (cost of a visit, `blockRate BUDGET_SIGN ^ 2500000` and `strictOffers * blockRate BUDGET_SIGN ^ 3021005`), the skip bound `E[skipped] ≤ 1 - nonSkip slots (k+1)` and the retry bound `E[retried] ≤ retryCap slots (k+1)`. The two bounds are the rates of the candidate job (`GiveUpRates` / `GiveUpRun.rates_run`: the probability that a visit fails or skips given the locked part); `Prices` is the cost of the candidate visit per call. The constants `nonSkip`, `retryCap` and `value2752` are the 2,752 ones already on main |

`initial` (`E blockRate^setup * value 2^25 slots start ≤ 2^16`) is `initial_of_keygen` / `initial_of_tree` (`PaidRetry2752`), which takes the setup charge of the signer.
`paths` is the per-image fact that every machine run of the signer is a `Path` of the loop: the
bridge from machine paths to the visit program (a trace-carrying `Prefix` and an induction per image).

Hypotheses behind the strong candidate that the facts above sit on (see `GiveUpFields.md`): `Loaded`,
`outside_fail`, `outside_full`, `sep`, `inBase`, `family`, `fresh_visit`; for the sign run the cover
of `Signing.joint` (the `paths` field, the machine-path bridge) is the remaining per-image item.
