# Refreshing the honest signing loop

The retry calculation in [§3.2](CHECKLIST.md) needs a local average over the next
message answer **and** the outside answers used by a selected visit. A fixed
outside table can force every selected visit to retry. The proofs in
`Uniform2752.Refresh` retain what the loop has already observed while averaging
over the other coordinates.

## Which coordinates change

Take a finite query table `D` containing the seed and the message family.
[RefreshWire2752.lean](../src/RefreshWire2752.lean) proves `tapeRefresh` at
2²⁵ attempts. It uses `SaltWire.tape_expect` to pass from the single table with
its seed-selected, consecutive salt queries to an outside table and a uniform
tape. The integrand sees the outside table with the message family hidden.

With `n + 1` attempts left out of `N`, the current tape position is
`N - (n + 1)`. Fix the counters, history, a set of protected outside coordinates
`locked` and a function `keep` from the new salt answer to sets of coordinates.
Each `keep a` must include `locked`. In particular, protect the seed if the
history already uses it. A refresh takes an independent answer `a` and an
independent outside table `u`. It replaces the current tape entry by `a` and
copies each outside coordinate beyond `keep a` from `u`.

[Refresh2752.lean](../src/Refresh2752.lean) proves `refreshMean` by exchanging
the tape entry first, then exchanging the outside coordinates selected by
that new entry. Each exchange is a permutation. The joint uniform average
therefore stays the same for any integrand. `refreshFree` gives pointwise
agreement on the earlier tape prefix and the locked coordinates. For a
signing charge that averages the salt draw separately, `paintMean` and
`paintFree` supply the outside-table part alone.

## Checking a visit

[RefreshFrame2752.lean](../src/RefreshFrame2752.lean) compares the actual
`Loop.step` with `frame`, which redraws every unlocked outside coordinate
and hides the future part of the tape. `Free.frame_eq` shows that the frame
depends on the old environment only through its retained prefix. For
`eqFrame` the message words must be loaded, the attempt live, and
`N ≤ 2^64`. Two local checks connect the step to that frame.

- `Visible` identifies the outside answers and the salt answers through the
  current attempt. `prefix_visible` supplies a concrete oracle.
- `Covers` checks the seed and the selected visit's footprint. Each accessed
  outside entry in the table must be locked or redrawn. Message queries can
  reread the current or any earlier slot.

For a continuation, `Free.previous` and `Free.step` preserve earlier
observations and the full decision when the next protected set includes the
previous set and covers the selected reads. Applying these lemmas to a
signer still requires its read sets, history invariant, local average rates
and charges, and a link to its actual execution.

[RefreshExample2752.lean](../src/RefreshExample2752.lean) checks one visit at
2²⁵ attempts. This test skips on a zero message answer. Otherwise it reads
one outside query chosen by that answer and retries on zero. `Check.rates`
gives skip probability 2⁻²⁵⁶ and retry probability at most 2⁻²⁵⁶. A later
attempt must protect that query if the observed history uses its answer.
These are rates for the test job only.
