# Split the final Step9 check into two windows

W17.PK9 · stage 2 · astra-w17 · proof and pilot design · 0 μG,
0 production B and 0 measured seconds saved.

The control checks `runHit stage9 z9 56 18 2 = true`, the
statement of the existing `s9k56f2`. Use the same Run import
as the existing Step9 file. Keep the original theorem and
its consumers unchanged. The bisected pilot checks precisely
the same proposition with two smaller opaque theorems.

For `g : Wide` and natural numbers `z lo a b f`, prove

```lean
theorem runHitAppend (g : Wide) (z lo a b f : Nat)
    (left : runHit g z lo a f = true)
    (right : runHit g z (lo + a) b f = true) :
    runHit g z lo (a + b) f = true
```

Unfold `runHit` in the goal and hypotheses. By `List.range_add`,
the index list is `List.range a ++ (List.range b).map (a + ·)`.
By `List.all_append`, the test is the conjunction of the two
list tests. By `List.all_map` and associativity of addition, the
second test uses index `(lo + a) + i`. Substitute the hypotheses
to get `true && true = true`. The proof is valid at zero lengths.

For the instance take a = b = 9 and use closed checks from
56 and 65 at column 2. The combined range contains exactly the
same 18 indices as the control. Keep the proofs opaque so the
combined theorem can use them without repeating the large reduction.

Build each arm in its own worker under the same Linux settings
and cache condition. Both import the same helper so that its
load cost is shared across the comparison. Record the helper
separately and exclude it from arm timings. Compare successful
arm RSS, elapsed, user and system CPU at the same Lean memory
setting. Preserve failures and axiom reports. These single-window
pilots can detect a large individual check. The 24-check original
file may also accumulate live memory, which needs a separate
matched full-file experiment.

## Measuring declaration replay

Use an instrumented build of the pinned comparator and preserve
the uninstrumented build for a timing control. In its checked
replay loop, record only actual kernel insertions. Just before
and after each insertion record the declaration name, ordinal
and monotonic time. Include nested additions in the sequence and
record exceptions and the last started declaration. Flush each
start record so a killed process still identifies its active check.
Keep the source archive, export digest, comparator revision,
instrumentation patch and replay order together.

From outside the verifier unit record `memory.current`,
`memory.peak`, `memory.events` and `memory.swap.current` from
the same cgroup. Sample on declaration events as well as periodically.
For peak attribution, an external observer can open a resettable
`memory.peak` descriptor where the guest kernel supports per-open
reset. In a diagnostic run synchronize start and finish with that
observer. At start capture live bytes and reset the descriptor.
At finish read that interval's high-water mark and live bytes.
Keep a second descriptor open without resets for the whole unit.
Report the interval peak and the increase over live start separately.
If reset is unavailable, use sampled interval maxima and label
them as lower estimates. A global peak that never decreases
cannot attribute a peak below the previous record.

First replay the isolated control and bisected exports. Then
run the same instrumentation on the packed export to include
the actual accumulated environment and export data. The 24 GiB
zero-swap cgroup is the acceptance condition. Report a killed run
with the last active declaration and memory event counts. Phase
timing for the resource gate comes from the uninstrumented run.
