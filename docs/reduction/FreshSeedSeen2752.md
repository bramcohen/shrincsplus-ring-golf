# Seeing the seed at live signer cuts (RL-02)

The concrete fresh-price adapter `FreshCut.hfresh_of_stages` needs
`FreshCut.SeedSeen` at live cuts. For the installed keygen root, this follows
from `LogCap.BootPaths sk m` and a selected root pair on the live sample.
The proof uses the saved seed slot in the boot specification and does
not need the full list of boot calls.

## A seed call in the stopped boot run

Write `z := LogCap.tailEntry sk m`, `r := SaltWire.seed z` and
`top := Top.root Top.scanFull sk`. Fix an oracle `h` with
`evalWithAnswerFn h top = some p`. If `r` is already among the calls
of `top`, it is already visible to the fresh transcript.

Otherwise suppose also that `r` is absent from the calls of
`LogCap.bothRun sk m` under `h`. Replace only its answer to form
`h'`. Choose the new answer to be `1#256` if the low 64 bits of
`h r` are zero, and `0#256` otherwise. The low 64 bits have
changed in either case. Because `h'` agrees with `h` on the
calls of `top` and `bothRun`, `Asked.eval_on_calls` gives the
same selected pair and the same boot endpoint for both oracles.
Apply `BootPaths` to each oracle at that pair. Both boot frames
have the same memory at `0x18e0`, but their `saved.lo` fields
identify it with two different low words. This is impossible.

Thus `r` occurs in the calls of `bothRun` or of `top`. This
argument keeps `h'` an arbitrary hash. It does not require
changing an element of the chosen finite table `D`.

## From the stopped boot trace to a live cut

For a stop predicate `stop`, an image `im`, arbitrary hash
`h` and state `z`, let `E := evalWithAnswerFn h (Riscv.execute im T z)`.
If `T ≤ L`, `E.exit = .unfinished` and `stop E.state`, then
the stopped interpreter returns a state satisfying `stop`, and

```lean
theorem stopped_calls_prefix (h : Hash) (im : Image) (stop : MachineState → Prop)
    (T L : ℕ) (z : MachineState) (room : T ≤ L)
    (live : (evalWithAnswerFn h (Riscv.execute im T z)).exit = .unfinished)
    (atStop : stop (evalWithAnswerFn h (Riscv.execute im T z)).state) :
    let run := KeygenPath.selfRunUntil im stop L z
    stop (evalWithAnswerFn h run).1 ∧
      Uniform2752.Asked.calls h run <+: Uniform2752.Asked.calls h (Riscv.execute im T z)
```

To prove this, induct on `T`, generalizing `L` and `z`.
When `T = 0`, the initial state already stops and the stopped
list is empty. For positive `T`, the same conclusion holds if
`stop z`. In the remaining case `L` is positive. The first
instruction of the two runs is the same. If it is an ordinary
successful step, the runs have no initial query, advance to the same
state, and satisfy the induction hypotheses with both fuels reduced
by one. If it is a valid hash step, both lists prepend exactly that
query and advance with the same answer, so prefix is preserved by
prepending. A missing fetch, a failing ordinary step, or a halt or
invalid ECALL makes the full execution terminal, contradicting
`.unfinished`. The successful branches preserve the terminal
state and exit of the remaining execution since charging changes
only counters. The instruction analysis is the same as in
`calls_execute_prefix` and `HT3Clear.transported`.

Now take a live table `g`, use `h := hashOf (m,g)`, and let
`T` be its cut time. `Cuts.segment_status`, `Cuts.status_some`
and `Cuts.cutAt_spec` give `T < CYCLE_LIMIT`, an unfinished run
at `T), and `Ready` there. The `ScanAt.pc` field of the
ready witness gives `LogCap.scanStop` at that state. At the
selected pair under `h`, `BootPaths` gives the boot frame and
fuel bound. Instantiate `LogCap.startup_first` using the frame's
stack base, counter and paid fields, transported with
`boot_before_scan`. The calls of startup equal those of
`bothRun`. Unfolding `startup` removes its final pure bind and
identifies its call list with the stopped list in the prefix
lemma. The fixed-fuel list on the right is exactly `readAt` with
the same ready witness, cut and installed sign image.

Therefore the seed is read by `top` or appears in `readAt`,
and either disjunct supplies `SeedSeen`. The exact bridge is

```lean
theorem seedSeen_of_bootPaths {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (paths : LogCap.BootPaths sk m) (i : ℕ) (j : Level) (g : D → BitVec 256)
    (picked : ∃ p, evalWithAnswerFn (hashOf ((m, g) : Sample D))
      (Top.root Top.scanFull sk) = some p)
    (live : liveAt SignerLog.sub sk (keyedView tree0 (Top.root Top.scanFull sk))
      (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g) = some j) :
    FreshCut.SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g
```

## Excluding a root miss at a live cut

The selected-pair argument can be supplied at every live cut using the
installed miss path. In the proof of `top_call_trace`, expose the
following additional result for its same endpoint `t`:

```lean
evalWithAnswerFn h (topTree sk) = none → t.getReg .x10 = 0
```

The proof already obtains the `walk_status` result `out` and uses
this exact implication inside `top_exit_packed`: `root_none` converts
the mapped root miss to a full-pass miss, and `out.miss` gives the
zero flag. The present existential postcondition only retains the
packed endpoint, whose hit implication cannot recover the zero flag.

Under a root miss, prepend `enter_quiet` to the path's `observed`
component. Its stop predicate `topCut` is `CapBootRange.either`,
the union of the boot and scan PCs. This gives the prefix expected
by the reject-path part of `BootProof.missResult`. The zero flag gives
the four ordinary steps from the returned state at `0x1010` to the
halt ECALL at `0x1374`, through `0x1014`, `0x136c` and
`0x1370`. None of these PCs satisfies `either`. Thus the
composed stopped-interpreter prefix ends at the halt ECALL by
`Prefix.finish` using `Endpoint.inr`. If its length is `n`,
choose fuel `L := max CYCLE_LIMIT n`; this argument does not depend
on tightening the top step bound.

If there were a live cut, `Cuts.cutAt_spec` and `ScanAt.pc` would
give an unfinished fixed-fuel execution at time `T ≤ L` at the scan
PC. Apply the stopped-interpreter induction with predicate `either`.
Its endpoint must satisfy `either`, whereas the proved endpoint
is `0x1374`. This contradiction excludes a root miss at any live
cut. Classifying the root result now supplies the selected pair in
`seedSeen_of_bootPaths`. Combining the two lemmas requires the
successful boot frame and fuel bound, without the paid continuation
field of `BootPaths`. Its `common` premise alone is an upper
restriction on queries and cannot prove membership.
