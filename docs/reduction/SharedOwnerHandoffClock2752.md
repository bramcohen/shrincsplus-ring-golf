# Time the actual Owner ring from the canonical paid scan

From a live selected canonical cut with the retained bank, the
existing canonical launch theorem gives both the Paid witness and
a tape from the actual cut to the HT2 entry. That tape has only
the scan digest query.

Suppose the three normalized HT rows pass. Apply the physical
matched handoff theorem to HT2 and use its endpoint for HT1.
Its normalized carry is the target of HT1. Repeat at HT1 for
HT0, and at HT0 for the Owner ring. Compose the three TimedCalls
tapes in this order. Keep the final nextReady and ordinary handoff
witness on the same endpoint. The entire paid tape is timed at
the canonical cut because the launch and all three handoffs start
at the actual preceding endpoint.

This exhibits a raw time for the Owner ring, at which the
scheduled hard bound can be applied if that time's ring state
is the canonical final-stage entry. It does not infer the
three pass hypotheses or identify the raw time with the
schedule's least stop. The latter needs exclusion of earlier
phase stops on the corresponding physical intervals.
