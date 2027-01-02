# The paid continuation carries the bank to its physical failure handler

Fix a paid context `x : A5.Paid`, its physical launch, and a starting state of one
of the installed rows. Use the paid context's original scan, place, history and
counters throughout. The scan-free continuation has the following interface.

```lean
structure PaidFailure (x : Paid) (f : Stage) (t : MachineState) : Prop where
  site : FailureAt' t x.p f
  base : t.getReg .x2 = 0x18d0
  ix : t.getMem 0x18d0 = BitVec.ofNat 64 (x.i + 1)
  paid : (t.getMem 0x18d8).toNat = x.j + 1
  both : Both x.fs t
  carry : LogCap.Carry x.entry x.tree x.h (Signer.TopTokens.mark x.roots) t
  bank : BankFrom x.old t

def PaidHandlerStop (x : Paid) (s : MachineState) : Prop :=
  ∃ (t : MachineState) (qs : List Query), TimedCalls x.h image s t qs ∧
    (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
    (issued t = true ∨ ∃ f, PaidFailure x f t)
```

The live inequality, history length and order come from `x.scan`. The bank field
starts at `x.old`, the exact preceding scan state. Given the induction premise
`BankFrom x.tree x.old`, compose its kept frame with `PaidFailure.bank.kept`
using `BankFrom.move`.

## Lower row miss

Use `a5_report_timed` with the current row entry. Its bank is
`BankFrom x.old t` at the actual report. The mismatching model disjunct of
`AlignedAt` gives physical status zero. The success disjunct would give a
model terminal equality at `successPC l`, contrary to the chosen miss.

Apply `LogCap.lower_back` to the original scan, the current row request, the
report and the preserved count tables. Apply `caller_zero` at its actual caller
PC. Its four native steps leave the entire memory and stack unchanged.
The endpoint PC is `failurePC (failedStage row)`. Rewrite the saved place through
the memory equality, case splitting on the row. Carry the two counters and the
history through the same memory equality. Use `Carry.transfer` for the carry
and `BankFrom.extend` for the bank. Append these four steps as an empty-query
tape to the actual report tape. The report's existing off-message proof applies
to the whole list.

## Owner miss and success

Expose `Front.topBank` next to the ring and count tables in the result of
`launch_owner_timed_stop`. The ring is exactly the physical endpoint of the
HT0 reveal/advance suffix. Indeed, both ring witnesses are native stopped prefixes
from the same predecessor with fuel 359; compare the prefixes by determinism.

A miss already supplies the failure PC, stack, lower frame, count frame and kept
frame from that ring to the handler. Form the full retry state at the ring using
`OwnerStart.from_ring`. Move it to the handler using `OwnerStart.Retry.move`.
For the `SavedWord` component of `StableWord`, split it into `RetryWord` and
`pathSeed` and apply the corresponding alternatives of `LowerFrame.route`.
The `CountCell` component is exactly the exposed count frame. The history/log
component follows from the bitmap and log frames. The two counters come from
`Counter`, and the place word from `Frame.index_word`. The resulting saved place and handler PC
form `FailureAt' t x.p .owner`. Move the ring bank through the exposed kept
frame. The original paid Owner tape ends at exactly this handler. On success,
`packed` takes the typed result to the terminal state with `issued = true`
and provides an empty-query tail.

## Ordered composition and write

Use `a5_matched_handoff_timed` on each successful lower row and the native
handoff entry identifications. Stop at the first failed row, or run Owner after
all three rows pass. Prepend the actual query tape at each success; the
off-message predicate is preserved by append. This gives `PaidHandlerStop`
from the launch, for every paid level.

For a handler, the active-successor part of `KeptSteps.failure_exact` can be
exposed with its native `Steps` witness before projecting to `ExitLink`.
In the existing proof, these are the failure write, four-step slot guard, and
resume. The write only alters log words, so the bank is preserved before resume
and `ScanKept.reenter` preserves it on arrival at the Ready. The new history
adds exactly `(x.p,f)`.

For an inactive successor, if the new paid count is at least 15, use the
three-step slot guard directly to PC `0x136c`. Otherwise take the four-step
slot guard and the existing `resume_steps`, specializing `guardPC` with
`if_neg` of successor activity. Both routes have an empty-query tape and end
at physical rejection. No ending statement relies on selecting a candidate
Ready solely from the abstract retry counters.
