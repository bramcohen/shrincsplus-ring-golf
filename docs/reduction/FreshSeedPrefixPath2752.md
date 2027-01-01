# The installed seed call in every live signer prefix (RL-02)

The seed hypothesis of the concrete fresh-price adapter follows from the
installed return and boot traces. This gives the unconditional version of
the bridge from `FreshSeedSeen2752.md`; no `BootPaths` input or paid path
is needed.

Fix a sample `x = (m,g)`, hash `h = hashOf x`, and any live cut of
`SignerLog.sub`. Set `z := LogCap.tailEntry sk m` and
`r := SaltWire.seed z`. The cut gives a fixed-fuel execution at time
`T ≤ CYCLE_LIMIT` that is unfinished and whose state has scan PC
`0x1238`. In particular its state satisfies `CapBootRange.either`,
the stop predicate that accepts either the boot or the scan PC.

The already proved root-miss exclusion supplies a pair `p` with
`evalWithAnswerFn h (topTree sk) = some p`. Use the same
`walk_status` endpoint from the proof of `top_call_trace`.
`out.toExit.success front` supplies the successful return flag,
the identity of the chosen pair, the `Chosen` state and the
preserved front. From `BootProof.top_of_front` and the hit flag
obtain the empty log, preserved seed-input words and boot span.
Now `BootProof.from_choice` gives the exact singleton
`TracePrefix` labeled `[r]` from the state with PC `0x1018`
through the successful boot. Retain this trace as the successful
branch of the top-return theorem. Its step bound and paid data are
irrelevant here.

Compose these four `TracePrefix` values, all with predicate
`CapBootRange.either`:

1. The four entry steps from `BootProof.enter_quiet`.
2. The top path's `trace` from the successful return theorem.
3. The one return-branch step from `BootProof.leave_quiet`.
4. The selected boot's singleton trace from `BootProof.from_choice`.

The composed trace starts at `z`, has some length `N`, and its
call list contains `r`. Choose the comparison fuel
`L := max CYCLE_LIMIT N`. By `TracePrefix.contains`, the
stopped run with fuel `L` reads every query in the composed list,
including `r`. The fixed-fuel live cut has `T ≤ L` and satisfies
the same stop predicate. Apply `stopped_calls_prefix` to include
the stopped call list in the actual calls through `T`. This is
the `readAt` list used by the installed transcript, so its
sign-side disjunct supplies `FreshCut.SeedSeen`.

The comparison fuel `L` is only used in the stopped run. The
fixed-fuel execution remains at the original live cut time `T`.
This is why no numerical bound on `N` against the deployed fuel
or cycle cap is needed.

```lean
theorem seedSeen_on_live {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt SignerLog.sub sk (keyedView tree0 (Top.root Top.scanFull sk))
      (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g) = some j) :
    FreshCut.SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g
```
