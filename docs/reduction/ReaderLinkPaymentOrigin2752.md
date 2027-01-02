# Recurring upper queries originate in the matching caller

Fix a last payment x from ReaderLinkLastPayment2752 for a query
q with row some A, where A is a top or suffix address. Take the
physical launch, preserving recurrence through its ordinary steps.

Suppose that for every reached caller of the three layers, q is
absent from its stopped execution whenever A equals the caller
address. Decompose each layer using Entry.commonBuild, setupSeek
and together as in readHeap. Keep the composition of the three
TracePrefix witnesses. Its length is bounded by reportSteps by
the request and caller budgets. Its list is the builder list
followed by the seek list and satisfies heapAllowed. If q were
in this list, permitted would identify A with the caller row,
and TracePrefix.contains at CYCLE_LIMIT would contradict the
assumed absence. Hence throughTrace passes recurrence to the
result state. A zero result yields Zero and thus FailedAt with
recurrence. A successful result passes recurrence to the next
caller by Search.readCarry and extends Chain.

After three successes the owner path has only permitted calls
at a leaf address. The hypothesis on A excludes that address.
Pass recurrence through the owner trace, then use the same
receipt split as readRing. Either FailedAt retains recurrence
or a returned offer retains recurrence. The former contradicts
last payment and the latter contradicts noOfferRead.

Therefore there is an actual Launch and Entry with Chain,
target parameter Payment.input, and q in its stopped caller list,
and the layer address equals A. For A = top d inversion rules
out HT0 and HT1 and gives x.p.2.2.2 = d. For A = suffix s only
HT1 is possible and x.p.2.2 = s. These are the two alternatives
of calledOn. The reasoning does not require the new message to
succeed. All address exclusions are exact constructor inequalities.
