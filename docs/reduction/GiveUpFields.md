# Fields of `CandidateJob` and their 2,753 analogues

`src/Uniform2752GiveUpRates.lean`, structure `CandidateJob`. The analogues are modules of the
2,753 proof (private tree, names as in `Uniform2754ChainService…`); none of them is on main yet
except the loop's read condition, now `VisitReads` and `local_loop` in `Uniform2752LoopTail` (formerly `Reads`, `local_step` in `Uniform2752LoopTape`). Types were read, not checked against the 2,752
job.

| field | what it says about the candidate | 2,753 analogue |
|---|---|---|
| `locked fs` (data) | outside coordinates that stay equal after the failures `fs` | the raw clause of `SaltMachineNewLocks.Free n fs z y`: every coordinate except the cursors of the remaining attempts and the `spot`s of `examines` for places not yet `used fs` |
| `keep fs a` (data) | outside coordinates left in place when the fresh digest is `a` | `SaltMachineNewCycle.exchangeAt`, `give`, `late`, `putAt`, `putAway` (the mask chosen by the new answer, `Steady`) |
| `ready n k fs x` (data) | history invariant at remaining fuel `n`, slots `k` | `NewCharge.Context` / `Plan.frame` with the slot guard `j < 26` of `NewLoop.loop` (not yet on main) |
| `seed_locked` | the seed query is protected after every history | `Free.salt`, `Free.baseEq` (the hidden salt query agrees, so the base salt is unchanged) |
| `safe` | a fresh digest keeps everything locked | `SaltMachineNewLocks.refreshFree` (the refreshed sample is `Free … (n+1) fs z`) |
| `grow` | a new failure only protects more | `Free.mono` with `sub : gs ⊆ fs` and `Free.cons` (more history, more `used` places, more coordinates required equal) |
| `ready_start` | every initial environment is ready | `NewLoop.loop` starts at `[]` with all `2^26` attempts; no constraint at the start |
| `ready_next` | readiness passes to the history that the decision produces | `NewLoop.transition` / `planned`, with `Free.cons` for the retry case |
| `ready_length` | a ready history with `k+1` slots left has fewer than 26 failures | `hj : j < 26` of `NewLoop.one` (slots used equals `fs.length`) |
| `move_covers` | the selected visit reads, at the environment itself, only the current/earlier message answer or a coordinate protected by the next history | `SaltMachineNewLocks.Free.here`, `digest`, `packets` (reads of `examines s k` are locked once `s` is used); main: `Uniform2752LoopTape.Reads` and `local_step` |
| `fresh_covers` | the same on the repainted environment, redrawn coordinates counted as free | `SaltMachineNewCycle.putAt`, `putAway`, `exchangeBack` (a read at `examines` is exchanged, a read elsewhere is not) |
| `fresh_visit` | a fresh place that fails on the frame is covered by a `FreshRetry.Visit` | `NewLoop.planned` (frame of a selected place) with the stage failure rows of the retry bound in private `SaltMachineNewSparse`; main: `FreshRetryRows.Visit` and `Visit.le` |

## `Reach` in `Uniform2752GiveUpJob` (the fields that remain)

`GiveUpJob` defines `locked`, `keep` and `ready` and proves eight of the nine facts above
(`seed_locked`, `safe`, `grow`, `ready_start`, `ready_next`, `ready_length`, `move_covers`,
`fresh_covers`). What remains is `Reach`, with four fields:

| field | meaning | 2,753 analogue |
|---|---|---|
| `foot p` | outside coordinates a visit at place `p` may read | `examines`, `spot` (`SaltMachineNewCycle`) |
| `outside` | a visit at `p` reads outside the message family only inside `foot p` (and inside `D`), for any salt and digest | `Free.here`, `Free.packets` |
| `family` | `Loop.VisitReads` at every hash: for every digest and place a visit reads message-family entries only already revealed. It is stronger than the former `Reads`, which asked it only for the selected place at the actual digest | `Free.digest`, `cursorEq` |
| `fresh_visit` | a fresh place that fails on the frame is covered by a `FreshRetry.Visit` | stage rows of the retry bound |

Outside `Reach`: `Loaded s m`. For `gives_up_tail`, `sub` and `covers` hold for
`tableOf s m mark visit` and `loc` comes from `Loop.local_loop` with `family`.

## `RunReach` (the fields after the stage-order repair)

`Uniform2752GiveUpRunReach` replaces the footprint of a failed visit by the calls of its own run.
A visit that stops at its first failing stage never read the rows of later stages, so only
`foot p stage` is locked; the rows of a later place that overlap them stay free and are repainted.

| field | meaning |
|---|---|
| `base` | coordinates held fixed from the start (the key event, for a signer) |
| `foot p st` | where a run at `p` that stops at stage `st` calls outside the message family |
| `full p` | where any run at `p` calls outside the message family (protected only for a redraw) |
| `outside_fail` | a run with result `inl st` calls outside the message family only inside `foot p st` |
| `outside_full` | any run at `p` calls outside the message family only inside `full p` |
| `family` | `Loop.VisitReads` at every hash (needed at every hash by `Loop.local_loop`) |
| `fresh_visit` | a fresh place that fails on the frame is covered by a `FreshRetry.Visit`, over the locked part `lockedRun` |

`Uniform2752GiveUpTable.TableReach` asks `outside_fail` only at `RetryPrefix.table s x` and
`outside_full` only at `Refresh.prefixHash s n z`, the tables the proofs use. Remaining outside the
structure: `Loaded s m`; for a signer `inBase`, `sep` and the cover of the sign run.
