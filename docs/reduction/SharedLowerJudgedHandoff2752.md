# Preserve the judged offer tape through the A5 handoff

Fix a paid A5 entry and an oracle for its lower continuation. Use the
same builder, zero-heap setup, and paired run as the classified lower
return. Retain `I`, the final heap tag, and the lists of offers and search
packets from `together_with_judged_offers`. Keep the builder result and
builder packets from `commonBuildClassified` alongside them. The exact
physical report tape is the builder packets followed by the search
packets. The intervening setup calls no hash. The native receipt
relation has initial heap `H₀` and exactly this search list. The judged
relation uses the same offers and the same tag as the report path.

The target word at `0x18f0` belongs to `Safe`. The setup's frame includes
the builder and therefore takes the carry in the judged relation back to
the A5 entry. The report's flag comes from `FinishAt` on the same tag.
The empty tag gives register `x10 = 0`, and the populated tag gives
`x10 = 1`. Consequently `tag.isSome = true` is equivalent to the report
flag being one. Package the builder and search classification, the
native receipts, and this flag equivalence in one proposition indexed
by the report state and its tape. Forgetting the receipts yields the
existing `LowerPacketSplit` with its original witnesses.

Use that proposition together with `AlignedAt` as the payload of
`productOfReturns_with`. The typed native handoff retains the payload
at its report state. Its ordinary suffix adds no hash calls, so the
timed handoff and the judged offer split refer to the same raw packet
list. On the base success branch the report flag is one. This follows
from the existing matched-report success implication, or by excluding
the zero branch of `AlignedAt` using `base_zero`. The stored flag
equivalence then supplies the success premise for the screened clock
on the actual list. None of the projections require the builder packet
values or search packets to be reconstructed from an ordinal list.
