# From the suffix walk to the priced walk at 2,752

[Audit 12 §3.2](VacuityAudit12_2752.md) asks for agreement at all
steps through Q − 2. The path argument gives it only through Q − 6,
on a service with the original issue type. The difference is exactly
four initial padding reads, including when Q = 6.

## Opening tickets

Fix the opening function o from the sampled starts and option table.
The [auxiliary programs](../../src/Uniform2752ReaderHonest.lean)
answer a signing call on m by running the original signing program
and encoding the pair of o(m) and its entire optional result. The
ticket still carries the opening on failure. The walk uses only the
sign component of these programs. Key generation and verification
remain those of the original submission in the kept-run argument.
The payload decoder recovers the original optional result by
`ticket_decodes`, without a success assumption.

## Exact agreement

Represent a suffix state by its encoded residual tree, the history
mapped through the ticket encoder with the four padding events at
the end, and the same release flags. The honest walk has this
representation at time four. The real padding word equals the
panel background. At an ask the two honest walks receive the same
word. At an issue the ticket equation gives the same next subtree
and the mapped event. The offers coincide by specialization, so
the release flags agree after the step.

The service walk has the same representation at time 4 + i by
[Specializes.synchronize](../../src/Uniform2752ReaderTicket.lean).
Equality of the original walks at i therefore gives equality of
the enlarged walks at 4 + i. The first four states follow directly
from the first answer and the cache. [Panel.priced_agreement](../../src/Uniform2752ReaderAgreement.lean)
applies the identity at every step, including the terminal state.

## The installed table

In [PreparedLeaf.padding_eq](../../src/Uniform2752ReaderLogAgreement.lean)
the padding address is outside the deep cells and the gates, and
is neither a form nor a framed query. Its initial word follows from
the same background assumption used for coupling. A scheduled
exchange can only affect free cells, so the installed word agrees
as well. Thus the priced agreement uses no separate padding premise.

For the signal theorem use the programs above, the second projection
of the ticket decoder, and the actual panel channel. This supplies
the decode and agreement premises. The kept execution, signing call
floor, signed-message binding and coverage premises remain separate.
