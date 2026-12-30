# Retry and initial entry at the capped slot test

## Approach

Retire the unconditional 26-slot execution results at the image switch.
Keep shared declarations in ResumeWrite, ResumeFrame, ResumePath,
RetryRoute, LowerFrame and RetryTrace. Use the capped window hypothesis
for the join. This permits checking the join independently of which
instruction list is currently installed.

## Estimate

At 0x1450 the two opening instructions read the paid count and set the
threshold to 15. The branch is instruction three. With fewer than 15
paid attempts the jump to 0x11cc is instruction four and the remaining
resume costs 33 ordinary instructions. Otherwise three instructions
reach 0x136c. Both branches take at most 37 ordinary instructions and
no hash blocks. Initial entry starts at 0x11cc with both counters zero
and costs 33. The failure and refusal prefixes still reserve 45 and 54
steps respectively before the continuation. These allowances are
part of the shared prefix interface. They include 13 steps for the
writer and 32 for the earlier retry. For the capped continuation add
37−32 = 5 to the budget, as in the room premise of retry_progress.
The direct case then costs at most 50, a zero-status caller at most
54, and the nine-step refusal route at most 59. The latter starts at
the refusal test, before the caller.

## Proof

Use CapSlots.slot_steps for the terminal case and its slot_more for
the four-step prefix in the continuing case. CapResume.retry_cut
already combines those facts with resume_steps and the guard. The
guard tests both the slot bound and the weighted salt index.
AfterWrite.finish packages this argument using the restored index,
paid count, stack and readiness proof. At initial entry use CapBoot's
boot_cut with the empty log and preserved carry. No conclusion about
the earlier resume instruction sequence is needed.

Keep the two low seed words and the packed words as separate alternatives.
The former support Seeded, while the latter transport the four quotient
words and zero pads in Carry. Lower handoffs supply equality of all
path pads. The failure arm of IndexedRetry.retry_progress combines the
saved stage, stack, counters, refusal frame and carry. It replaces the
old continuation through ResumeLink, ResumeSaved, ResumeHigh and the
choice, high, counted and retry progress proofs. Only CapSeeded defines
Seeded and only CapChoices defines all_choices.

## Check and cost

Check imports transitively, including the initial and retry consumers.
Exclude the old continuation and old boot modules from the capped
closure. The new join specializes AfterWrite.finish with the supplied
windows, then splits the resulting cut into its two alternatives. Readiness
implies the active guard, while the terminal alternative supplies its
negation and the reject PC. Each alternative adds a zero-cost next
step. This avoids unfolding the image or enumerating counters. Use the existing proofs
of packed address bounds and the shared prefix lemmas unchanged.
