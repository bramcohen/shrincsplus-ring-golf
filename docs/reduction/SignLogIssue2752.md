# Successful exit after entering HT2 at 2,752

## Approach

Use stopped executions of the submitted image, chained on the actual
machine state. Keep the normalized owner run separate. Compare the
exit instruction and its two argument registers only on a reached
successful tree path.

## Estimate

The step count is the sum of the four stopped runs plus one final
ECALL. The halt instruction is still pending when the stopped runner
returns. A compression bound cannot supply this instruction.

## Proof

From the physical HT2 entry run to the HT2 stopping predicate. From
that result run to the HT1 predicate, then analogously to HT0 and
finally to the owner stop or halt. The stopped-link theorem applies
even at an early stop. Add the four exit links. These calls do not
install any fresh memory or reset the actual log.

On the normalized side, composition and the reached query guards
remove the restrictions. Success of the visit implies all three
tree flags are true and the owner result is present at the target
carried by HT0. The owner program returns a value only for a pending
ECALL with mode one and exit code zero. Equality of the final fetched
instruction and the two halt registers transfers that check to the
physical path. Execute the halt and use the accumulated link for
any fuel at least one plus its step count.

SignLogIssue2752 keeps the reached query guards, comparison of halt
fields and instruction count as explicit premises. Neither equality
of the two memory states nor a repeated physical startup is used.
