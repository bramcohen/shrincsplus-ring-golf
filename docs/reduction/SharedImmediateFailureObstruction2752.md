# A failure already visible at the stage start saturates its conditional mass

The installed failure bound is checked on each nonempty reached
observation class. It charges each failure by the block-rate power
for its stage. A proof that bounds only misses of genuinely started
rows must separately account for the scheduler's possible immediate
failure at the initial prefix stop.

Fix a representative `g₀` of a reached class `E` at stage `n`.
Suppose `FailC n` already holds at `e n g₀`, before advancing
the stage clock. Since `FailC` implies `StopC`, the first stop
at or after that time is the same time. In particular the observed
compression delta is zero and the weight is one.

For any `g ∈ E`, the observation equality fixes both `e n g`
and the run plus context at that time. This is exactly
`Chain.stageObs_atEnd` with `hdetC`. Apply it to the `FailC n`
predicate, so `FailC n` also holds at the start for `g).
Consequently the stage ends immediately in failure with weight one
for every member of the class. Off the class both indicators are
zero. The failure expectation is exactly the class mass.

The class mass is positive in the uniform finite table space because
it includes `g₀`. Thus a bound by `Fₙ` times that mass implies
`1 ≤ Fₙ`. In particular a coefficient below one cannot cover an
immediate failure on any reached observation. The smallest abstract
counterexample to ignoring this case is a singleton sample space,
one reached observation, a failure already true at entry, and zero
compression delta. The two sides of the proposed bound are then
`1` and `Fₙ`.

This is a conditional obstruction for the installed schedule. It
does not assert that such a class occurs on the installed image.
One must establish its absence, or handle the prefix's already
terminated branch in the global accounting before applying the
per-row estimates. The fact that the hard-cost theorem permits an
immediate zero-cost stop does not discharge that conditional
failure estimate.
