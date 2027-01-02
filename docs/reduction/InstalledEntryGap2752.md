# Physical entry gap for the installed signer trace

RL-08 and CERT.3.2.7.U at bundle-0101e
`33f042b0a8f9754b9c9351da8061e64df52cc118`.
The newly merged `6ffe2e723` supplies the ordered top trace that
LiveScanPrefix2752 identified as missing. Use the canonical
`topTree sk`, `treeF sk` and `markF sk` of
`SignLogCapMomentWitness2752`. At a live sample the intended goal is

```lean
theorem entryGap_installed {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk (treeK sk) (markK sk) i ((m, g) : Sample D) = some j) :
    EntryGap sk (topTree sk) m (treeF sk) (markF sk) g
```

## Keep the prefix's boot endpoint

In the proof of `top_call_trace_with_boot`, the successful
`BootProof.from_choice` branch already returns the frame and the span
at its final state. Expose them as an additional conclusion in a
variant of that theorem. In the success branch the inner existential is

```lean
∃ u k, TracePrefix h topCut (t.setPC 0x1018) u k [SaltWire.seed z] ∧
  LogCap.BootFrame z t h p u ∧ LogCap.BootSpan z u
```

The original theorem is recovered by forgetting the last two conjuncts.
Compose the four quiet entry steps, `topPath.trace`, the quiet return
instruction and this singleton trace. The result is a `Prefix` and a
`TracePrefix` under `either := bootStop ∨ scanStop` at the common
boot endpoint (u), after (4+n+1+k) steps.
For the state prefix, also retain the existing state `Prefix` returned
by `from_choice` in this inner existential, at exactly the same (u,k).

Because `frame.pc` is `bootStop u`, `Prefix.finish` and
`TracePrefix.finish (Steps.refl u)` at fuel (4+n+1+k) give the
actual elapsed state and calls of the stopped computation. Apply
`less_stops` to that computation with the later predicate
`scanStop`. Substitution of these exact reports gives the prefix pair
for the same (u,k)-total and query list under `scanStop).
Apply `LogCap.scan_suffix` using the frame's stack, counter and paid
fields. That appends 33 steps and zero requests.

## Read the same trace in fixed fuel

Use the following exact lemma for the installed image. Here `Prefix`
and `TracePrefix` are those of `SignerLog.Scan.TargetStages.Issue`.

```lean
theorem fixed_of_trace_prefix {h : Hash} {stop : MachineState → Prop}
    {s t : MachineState} {n : ℕ} {qs : List Query}
    (pre : Prefix image h stop s t n) (trace : TracePrefix h stop s t n qs) :
    let r := evalWithAnswerFn h (Riscv.execute image n s)
    r.state = t ∧ r.exit = .unfinished ∧ calls h (Riscv.execute image n s) = qs
```

Induct on (n), generalizing the start state and query list. At zero
`Prefix.zero` and `TracePrefix.zero` identify (s=t) and (qs=[]).
At a successor `Prefix.split` produces the actual ordinary step or
valid hash instruction and shows the stop predicate is false at the
start. In each case construct the corresponding one-step `Prefix`
and `TracePrefix` using the same instruction and hash. Their
`cancel` lemmas expose a common residual start state and shorter
trace. The fixed-fuel step theorem charges the cycles and blocks of
the first step, preserving the residual state and exit. The call
equation appends the empty list for an ordinary step or prepends
`hashInput s` for a valid hash. These are exactly the two first-step
trace lists returned by the cancellation lemma. This proves the
fixed-fuel statement, without a monotonicity claim for the query list
of a run with an arbitrary stop predicate.

## Classify the prefix and identify the ready state

`Top.root_scanFull_tree sk` and `Calls.mem` show that every element
of `calls h (topTree sk)` has the low tag less than 2. If its first
word equalled 3 its low tag would be 3, a contradiction. The sole
remaining query is the seed. Thus the fixed-fuel prefix through
`firstScan u`, with length (T=4+n+1+k+33), has the classification
required by `entryGap_of_ready_prefix`.

From the supplied live cut `live_root_selected` gives the successful
top pair (p). `keyed_top_state` identifies the top return with
`treeK sk`, and `markK_eq` on that success identifies the mark.
Use `boot_ready` with the frame, its preserved padding span and the
two quotient bounds from `Top.root_small`, exactly as in
`SignLogCapRowBoot2752.launch_ready`. It supplies readiness at
index and paid count zero at the fixed endpoint.
If (T < CYCLE_LIMIT), apply `entryGap_of_ready_prefix).
Otherwise every actual zero cut has time (n_0 < CYCLE_LIMIT ≤ T)
by `Cuts.cutAt_spec), so `calls_execute_mono` transfers the same
classification to it. This second argument needs no bound on the
size of the top walk. The separate transition classification between
subsequent scan cuts remains open.
