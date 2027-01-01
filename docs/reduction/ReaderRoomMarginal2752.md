# R.12 / R.14.1 — Room by exchanging two tables before restricting to live rows

Paper construction for #556. Source references and field counts measured
at 8dd9e3b6b7 and the posterior formula at 0193e4ac51. The count below
is exact. This targets ColumnLaw directly. It does not construct the
stronger ker_same and shifted_live fields in ConcretePopulationSpec.

## Choose the row before the desk

Take the matched table accessor liftedMemberTab2752, paidBase at the
common signing input, and the posterior of #573 with its actual start
formula. Use seed S and full salt A decoded at freshAtMember. Choose
a base menu with fixed recorded, examined, keep and fixed predicates
(for this construction all may be false), fixed point2752, profile
and cap. Use constant zero one and two. Set release by any fixed raw
and coin policy as in NonceTapePolicy2752. Pin the game as in #573.
Use orderedData with offerInputs first, then winnerRoom_iff to pass
to winnerOrdered. This choice addresses Room, not the separate proof
that a release policy prices a given verifier.

For **every** raw ticket, coin, h, S and A, form the ordered mask M
at the fixed halves by these same formulas. In particular the formulas
apply on an unusable h. Use raw and extend D ∅ h for memberScan,
keptScan, undo and offerCarryOf, the existential EligiblePaid test
for higher, ownerStartAt for start and ordinaryZeros for the ordered
snapshot. Use the default pair on a failed top scan. Define input via
pinnedRow, scanInput, MenuSource.build and compiled by their pointwise
bodies. A dummy sign payload suffices. No attempt is made to inhabit
Member at an ineligible row. For a Lean implementation abstract the
row fields first and specialize back at a member. On members these
expressions reduce to the ordered ones. The lifted permutation keeps
raw and coin and supplies h, S and A at the transported row.

## The mask is constant under its own overlay

Put g = overlay M h z. The following argument uses the old gate only.
The pointwise proofs in NonceOverlayCarry2752, NonceOverlayScan2752
and NonceOverlayCache2752 use attachment from preparation of the
ordinary menu, bank inclusion, and the indicated structural fields.
They require no successful signer, posterior indicator or old
eligibility. In detail take H equal to the extension of g on free
queries and G.T elsewhere. This gives Keeps. On D, H q = old q
implies new q = old q, by cases on free. Apply this to direct,
scheduled, scan and root reads. It preserves the packet map, kept
scan, pair, root cells, start and higher. By readDeep and labels_eq
the deep labels and zeros agree. For an active snapshot replay on
examined ranks using readMiddle and readExamined. For an inactive
place use extraRecorded and inactiveFocused, including the failure
case. Thus lookup and linkedPair agree by observeEq and presentBranch,
hence cache and quarterExam agree with the constant reply fields.

Check the actual predicate of freedom, without requiring equality of
the services. FreeDeep sees only kind, decode and gen, fixed by the
labels and all-sites flag. By Menu.disjoint, FreeGate is equivalently
a disjunction over families of a successful decode with failed Presc.
Indeed gateAt selects a decoding family if any, disjointness forces
the family, and functionality forces the cell. In fams4 compare:

* Quarter uses the same shape, zeros and examined test.
* Middle uses the same kind and matching source lists (#577).
* Recorded uses recordedCell (owner block and neither earlier decode)
  and the same recorded predicate, including extraRecorded.
* Upper uses the same keep, chain classifier, fixed predicate and
  chain packet. Chain prescription is equality to the mapped packet.

No answer function, grant, hidden test, selector, payload or posterior
decision is in these tests. Gen uses the same halves. This proves
M(g,S,A) = M(h,S,A). The same argument permits extra base predicates
if their agreement under this overlay is proved separately.

## A full sampler, including dead rows

For every fresh row e and auxiliary table z set

    sample i j e z = overlay M (physical i j e) z

using the replacement physical of #567 (originalAt with genuine seed
and salt overwrites only). For fixed tickets, coin and reserved prefix,
partition the decoder slots at h by (S,A). Each class has size

    N / (card (Loc → BitVec 256) * card (Message → BitVec 256)).

Indeed sum dk.count over the remaining outputs. For each fixed S,A
the posterior selector sum is one whether usable or dead, and dummy
factors sum out. In particular the class size is independent of h.
Index each class by the same finite ordinal, retaining the ordinal
rather than the decoded selector when h changes.

On the resulting coordinates exchange h and z on M only. This is an
involution by the preceding stability result. The first table becomes
g. All genuine writes and installation requests are off M. Therefore
physical(g,S,A) is exactly sample of the starting point. Next exchange
the genuine seed and salt table coordinates of g with the corresponding
auxiliary words as in #567. This second involution makes originalAt
of the resulting row equal to that physical table. Keep z as modified
by the first exchange and re-encode the ordinal at the final table and
auxiliaries. The composition is a permutation by reversing the two
exchanges in reverse order. It fixes coin. Counting preimages gives
ColumnLaw.law with the factor card (Tables D) from the final second
table. A changed tag, selector or eligibility at the image is harmless.

On a transported member, #569 identifies physical off M with installed
fixedTable. Thus sample on that member is exactly its placed overlay.
Apply room_of_transport with this sample and law, liftedMove2752,
liftedMove2752_coin and identity on replacement tables, exactly as in
the body of liftedRoom_of_columnLaw. This needs the matched permutation
from same' but **no** live preservation under the exchanges. Finally
apply winnerRoom_iff and tapePolicyDraw on this same base.

Integration gap: expose the direct law or Room as the consumer input
instead of deriving it only through ConcretePopulationSpec.colLaw.
The parameterized all-row definitions, marginal and ordered replay above
are paper arguments. No Lean build or stronger slotwise invariance claim.
