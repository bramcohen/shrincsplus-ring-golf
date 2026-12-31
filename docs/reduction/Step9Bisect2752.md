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

## Linux pilot result

At `02d1bcb26a`, both arms built at `-M 24000` with 77 modules
and zero failures. Their dependency source hashes and traces match.
The helper built in the first arm and was cached in the second, so
the table uses only the target process logs.

| Target | User s | System s | Elapsed s | Peak RSS KiB |
|---|---:|---:|---:|---:|
| Control | 1.24 | 0.18 | 1.52 | 1,590,484 |
| Bisect | 1.37 | 0.17 | 1.59 | 1,546,044 |

The bisect reduced RSS by 44,440 KiB (2.79%) in this one trial.
The control and two half checks used `[propext]`. The composed
proof used `[propext, Quot.sound]`. SHA256 of the control log
is `b557c4f513d61e7f543e1225d0a9d974f09cd202a962bf1c22129a872d726290`.
SHA256 of the bisect log is
`f57dd3a0a30ac1f571d106375d40a534802111402996ad7c160634a355a60628`.

Both arms have the same Run dependency trace as the historical full
Step9 trial that reached 37.976 GiB. The last length-18 check alone
uses about 1.52 GiB before any split. A different theorem can be
expensive, or memory may accumulate across the 24 checks. Test the
original bodies in four groups of six to distinguish those cases
before applying window bisection broadly. Comparator replay remains
unmeasured.

## Full-file comparison

The next comparison retains all 24 windows, in the original order
of six, nine, fourteen or eighteen cells. Each arm has the same
24 public propositions in its own namespace, the same RunHitAppend
import, and the original options. For the bisected arm, take the
first window of length floor(n/2) and the second of length n−floor(n/2)
starting at lo+floor(n/2). Apply the proved append identity to each
pair. The eight lengths total 74 per column and 222 cells in each
arm. The old index range is covered exactly, including its last
index 73. The control uses 24 closed decisions, the bisect uses
48, and neither changes the arithmetic or assumes that memory
scales with the number of cells. Put axiom reporting after the
theorem sequence in both arms.

Run the two targets serially at the same Linux memory setting.
Retain failed process logs. Compare the RSS and limit exits against
the isolated one-window pilot and the historical full Step9 log.

## Localizing the full-file memory failure

Both full-file targets at `d302f77161` were killed at the guest
cgroup cap of 24,000 MiB. The control reported 24,521,108 KiB after
301.66 s. The bisect reported 24,551,712 KiB after 72.37 s. These
are censored peaks. The elapsed times describe failure, so their
difference cannot price a successful build. The queue reported
signal 9 and OOM despite the nested time report showing exit
status zero. Neither log contains a theorem completion marker.

For diagnosis, give each of the 24 original statements its own
file. Preserve the unsplit decision, import, options and proposition.
All checks reference only shared dependencies. They never refer
to a previous sibling theorem. Each probe therefore checks the
same proposition independently in a fresh Lean process. The
file name encodes the lower index and column.

Compile each probe serially with the same RunHitAppend dependency
trace and memory limits as the full-file comparison. Keep status,
process RSS, cgroup peak and user, system and elapsed time per
probe. A killed single check identifies a theorem that can exhaust
the budget without earlier siblings. If every individual check
passes, compare their peaks with the full-file failure and measure
prefixes of the original order to locate the onset. This can
identify accumulation across checks. Fresh processes have
different allocation history from the original file. A passing
single check cannot certify its peak during packed builds or replay.
