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

## What remains in the Gate form (`Uniform2752GiveUpReady`, `Uniform2752GiveUpRunReach`)

`candidate_strong` (end of `Uniform2752GiveUpReady`) has `ready := ReadyStrong`
(`(fs.length + k = 26 ∧ n ≤ 2^25) ∧ Established n fs x ∧ good x`, with
`good x := evalWithAnswerFn (extend D ∅ x.1) lost = false`). Proved there: `readyStrong_start`
(`ready_start`, now an argument of `gives_up_run`, not a `RunJob` field), `readyStrong_length`,
`readyStrong_next`, `family_part_gate`, `Gate.good_table`, `Gate.good_free`, `Gate.ungated`. What
is still assumed, one row each:

| hypothesis | where | meaning | where it would come from |
|---|---|---|---|
| `Loaded s m` | argument of `gives_up_run`, `gives_up_job_gate` | the message family is loaded at the start state | the signer's start state (`initialState`), one proof per image |
| `foot`, `full`, `base` | `RunReach` data | outside coordinates a visit at place `p` may read after stopping at `st` (`foot p st ⊆ full p`) and the base set | `examines`, `spot` of the 2,753 cycle; per-image digest layout |
| `outside_fail` | `RunReach` | a run that stops at `st` calls outside the message family only inside `foot p st` | per-image: the visit's key coordinates; generic induction `Uniform2752TraceImage` (`BodiesT`, `trace_end_calls`) once the image has a `Counter.Bodies` instance; address-separated visits only |
| `outside_full` | `RunReach` | any run at `p` calls outside the message family only inside `full p` | same |
| `sep` | `Gate` | the key event `lost` does not read the message family | `Signing`: `lost` is a predicate of the key, `footprint (liftM lost)` avoids `message s` |
| `inBase` | `Gate` | the key event's reads lie in `base` | `Signing.inBase` (`base` is built to hold them) |
| `family` | `Gate` | `VisitReads` at every hash where `lost = false`: a visit reads message-family entries only already revealed | `Loop.local_loop` data, per image: `Free.digest`, `cursorEq` |
| `fresh_visit` | `Gate` | at a `ReadyStrong` state, a fresh unused place that fails on the frame is covered by a `FreshRetry.Visit` | H3: stage failure gives `(row i).fails w` for the retry-bound rows; needs the image and the digest layout (`FreshRetryRows.Visit`, `Visit.le`) |

Stated limitations (header of `Uniform2752GiveUpReady`): `fresh_visit` stays false if a visit reads
key coordinates deterministically at a good table; the `foot`/`full` fields are for
address-separated visits (a call whose address does not name the place puts place-independent
coordinates into the foot, locked for every later place). For `lost := pure false`
(`Gate.ungated`) `good` is always true, `sep` and `inBase` are trivial, and only `family` and
`fresh_visit` remain.
