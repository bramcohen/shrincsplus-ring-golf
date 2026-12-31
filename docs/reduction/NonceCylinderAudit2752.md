# Paid cylinder comparison audit

Conditional pass on the comparison and separation in
ReaderPaidCylinder2752 at 3d27100b0 against the R3uVisits
and R3uCalls interfaces at a4561e219. Keep the strengthened
coverage and continuation inductions of §§3 and 6. This audit
concerns the three paid fields only.

For two positive records the gluing hypothesis is exactly
agreement on list intersection. In fact at q in both lists
instantiate the *same* cell from the first coverage in both
seenMap formulae. Membership rewrites both conditionals.
Compatibility identifies the two values. Thus gluing is valid
even if a list asks q more than once. After transporting each
successful prefix to the glued function compare it only with
the corresponding start of the common run. The prefixes of
the two different starts need not be interchangeable.

In SignLogLowerReturnEnd2752 the some branch of FinishAt
contains Won and SelectedUpper. Only Won is needed to continue
a replayed endpoint. Its counterpart in the new run comes
from that run's own FinishAt. A zero counterpart ends at
missPC by extend_zero in four further instructions. Completing
both paths and evaluating with total fuel the sum of the two
lengths contradicts the distinct terminal PCs.

For two positive returns, write n < m for putatively different
return times and j for the earlier continuation length. At
fuel n+j+m a completed prefix through n+j uses at most n+j
steps, whereas the second prefix takes at least m. Hence
0 < m−n ≤ j. The three resultPC values from SignAttachedResult
are 0x1c88, 0x1e10 and 0x1f74. Each precedes its own path
window by 20 bytes and lies beyond the preceding one. The
three dispatch PCs callPC+8,+16,+24 differ from callPC+4.
Thus the strengthened window induction excludes another
resultPC at m−n, including the last offset. Equal length
prefixes from the same state and hash agree at zero slack.
The contradiction also works after exchanging the returns.
With equal lengths use the trace at zero slack for equality
of lists. Replay only required one-way agreement on the
successful list.

Now the common run supplies one G. For each row index apply
Won.shared to its two endpoints at that row's representative.
Use the two Picked witnesses and SameCells for equality of
Lower.label, then showsOpp twice. Equality modulo the carry
alone would not identify the full output array. This proves
the required uniqueness after transporting both endpoints
back by the same-start equalities.

For a zero record take its actual hash for the comparison.
fullBlock and matchesBlock give agreement at every success
cell. Its FinishRun must therefore have a positive tag.
This time use the zero record's own launch and setup to reach
that start. The report budget is necessary to convert the
completed path to treeRun at the fixed limit. This contradicts
the last conjunct of paidVisit. With zero defined as paidVisit
the PaidVisits projections reduce by identity. The argument
does not supply the separate TaggedLeaf producer, a successful
top tree, or the focused owner law.
