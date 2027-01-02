# The continuation quote at a shared-tail failure

At a live cut `i,j`, the definition of `Cuts.cutAt` gives just two
possible payment levels for the next live cut. It uses either the same
level `j` or the incremented level `j+1`, with a preference for same
level at the chosen earliest time. A missing or inactive next cut gives
`none`. This fact uses the definition of the cut, independently of
which machine route reached it.

## All nonfinal paid levels

For `j.val + 1 < 15`, each of the fourteen adjacent pairs in
`quotes15` is increasing. The finite test can compare
`valAt quotes15 j ≤ nextValAt quotes15 j` directly, with the
nonfinal-level guard. If the successor keeps level `j`, use this
inequality. If it increments, use `nextVal_eq_val_succ`. If the
successor is absent, use `nextVal_ge_one`. This proves the
`hfailV` continuation bound at every nonfinal level, for any
sample live at the current cut. No failure or payment premise is
needed at these levels.

For the final level, `nextValAt quotes15 j = 1`. If the next cut
keeps level 14, its quote is `93187057959 / 1000000`, which
exceeds 1. The abstract cut with a live `(i,14)) followed by
`(i+1,14)` is a counterexample to the unguarded continuation
inequality. The final-level statement therefore needs to exclude
a same-level successor on the paid failure route. Level 15 itself
cannot be live.

The first concrete interface is:

```lean
theorem shared_successor_value_le {i : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (last : j.val = 14 → liveAt sub sk tree mark (i + 1) x ≠ some j) :
    (liveAt sub sk tree mark (i + 1) x).elim 1 sheet15Flow.value ≤
      (nextValAt quotes15 j : ℝ)
```

One may discharge `last` at the final guard boundary directly.
If the next scan guard at level 14 is inactive, any claimed
same-level successor contradicts `trace_cut_ready` and
`Ready.active`.

## Localizing the final-level witness to an open failure endpoint

Let `t` be the `FailC` endpoint of a reached stage. The existing
`quietC` lemma excludes any next cut strictly before `t`. Any
hypothetical next live cut at the same level has a time `m` after
the current cut, before `CYCLE_LIMIT`, and with `m ≥ t`.

* If `t ≥ CYCLE_LIMIT` then this interval for `m` is empty.
* If execution has stopped at `t`, openness at `m` would imply
  openness at `t` by `runOpen_down`.
* If `t` is the rejection state at PC `0x136c`, the run adds
  zero blocks after `t` by `runBlocks_eq_at_reject`. Open and
  Ready at `m ≥ t` would add one block through `m+13` by
  `ready_clock`, a contradiction. This also excludes rejection
  with the opposite count's guard, without reasoning about which
  count triggered it.
* If the endpoint is open and Ready at `(i+1,j+1)`, it is a
  candidate for the earliest next cut. Its time is strictly after
  the old cut because one machine state cannot be Ready at both
  consecutive scan indices (`not_ready_succ`). Earlier candidate
  times are excluded by `quietC`, so `Cuts.next_at` makes the
  next cut time exactly `t`. At time `t`, Ready fixes the paid
  slot to `j+1`, incompatible with the value `j` required by
  any same-level Ready there.

At level 14 the last case is itself impossible, since Ready includes
`j+1 < 15`. Consequently only the open same-level Ready disjunct
of `readyC` remains to be excluded at a final-level shared failure.
No interval-wide machine invariant is needed for this continuation
bound. The proof does not establish that last local exclusion or
the conditional pass and fail weighted costs.
