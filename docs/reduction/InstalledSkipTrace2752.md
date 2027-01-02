# Calls through a skipped scan transition

RL-08, StepAt skip case, at source
`33f042b0a8f9754b9c9351da8061e64df52cc118` plus the fixed-fuel
projection in `6794d2b3a`. The result covers both a direct miss and
a rejection by the existing history. There is no added fee.

Fix the typed sample (x=(m,g)), its exact hash, and a pair of reached
cuts `cutsG ... g k = some (n,j)` and
`cutsG ... g (k+1) = some (n',j')`. Assume
`d : ScanAt entry tree h mark fs k j (runState sub sk x n)` on the
same entry, tree, hash and mark as those cuts, and
`select' mark fs (h (SaltWire.index entry h k)) = none`.
The result of `next_cut_calls_of_skip` is

```lean
∀ q ∈ callsG sk m g n',
  q ∈ callsG sk m g n ∨ q = scanQuery sub sk k ((m, g) : Sample D)
```

In particular both alternatives are allowed by `StepAt`.

## The exact local trace

The `ScanAt.tail` proof in SignLogCapVisit2752 already proves that
all steps after its one scan query and before the next cut or pay
entry are ordinary. Retain the additional implication
`select' mark fs a = none → Cut (Ready entry tree h mark) (k+1) j t`
for the same returned endpoint and ordinary steps. In each of the
two branches returning a Cut, return that proof as the implication's
result. In the branch returning a Pay, the existing `sel` from
`ScanAt.history` gives a specific selected place, so the hypothesis
`none` contradicts `sel`.

Reconstruct the `TFixed` used in `LogCap.scan`, with the Cut as
its postcondition in the skip case. Its indexed request list is
`[SaltWire.index entry h k]`; its first ordinary segment is the 12
instruction `ScanAt.call` preparation. This preserves the existing
untraced `LogCap.scan` statement.

Any `TFixed image h post s qs b o` gives, for some (t,d),
`post t ∧ Prefix image h (fun _ => False) s t d ∧
TracePrefix h (fun _ => False) s t d qs`.
Induct on `TFixed`. The `next` and `weaken` cases are immediate.
For `steps`, each instruction gives an ordinary pair with empty
trace under the false predicate and the two prefix operations compose.
For `hash`, `QueryAt.input` identifies the actual query with the
list head, and `Prefix.hash` and `TracePrefix.hash` prepend that
exact step. Projecting to the real interpreter preserves the trace.

## Attach to the already elapsed run

The proof of `Cuts.cutAt_spec cut` gives that the first cut is open.
On the real image every fetched instruction agrees with itself and
never satisfies the false cut predicate, so `HT3Clear.transported`
gives the Prefix and TracePrefix of the original run through (n)
with trace `callsG ... n`. Append the local traced skip segment of
length (d) and project by `fixed_of_trace_prefix`.
The resulting list at (n+d) is exactly
`callsG ... n ++ [scanQuery sub sk k x]`.
The positive (d) follows since a zero-length TracePrefix has an empty
list.

The second cut's payment count is either (j) or (j+1), by unfolding
the successor case of `Cuts.cutAt). Its ready predicate implies
`Active (k+1) j'`. The inequality (j≤j') implies
`Active (k+1) j) using the defining count and fuel inequalities.
The terminal disjunct of Cut therefore cannot hold at the returned
endpoint. The endpoint is an open Ready at ((k+1,j)).
If (n+d) is within fuel, it is a witness in the successor
`Nat.find` definition, so (n'≤n+d). If (n+d) is at or above
fuel, (n' < CYCLE_LIMIT) already implies that inequality.
Use `calls_execute_mono` from (n') to (n+d) and list membership
in the displayed concatenation.

This supplies the branch with selector miss on the actual first
cut state. Establishing that condition from the trace classifier, and
classifying the requests of the paid child and owner segments, are
separate obligations. `FixedSegment` counts the paid requests but
does not itself constrain their first words.

## Use the installed trace kind

The selector condition in the first statement is supplied on a live
cut by `kindAt ... k x = .skip`. The witness is specifically
`fsAt ... k x`. The theorem `fsAt_scanAt` supplies the matching
physical state, and `cutAt_of_live` identifies its cut time and level
with the given pair `(n,j)`. A case split on `physKind` shows
that `kindAt = .skip` forces `physKind = .skip`.
Then `SignerLog.History.kind_skip` gives the needed selector equality
with the same failure history and scan reply. The resulting
`stepAt_of_live_skip` concludes `StepAt ... k`, by applying
`next_cut_calls_of_skip` to each pair of cut witnesses and inserting
the two resulting alternatives on the corresponding sides of
`StepAt`.
