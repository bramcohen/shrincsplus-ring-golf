# Installing the verifier release at the actual history

Specialize the supply in release_pair at 4075861af to the usable grid
of [R9 §§2–3](ReaderR9Proof2752.md). Use exactly its Keep, I ∨ L,
η, prefixes, xsA and yA. This is a proof from the installed R6–7
placement and common-visit laws, the active sign and prefix laws and
the passing execution lists. It does not construct the physical
measure, prove those laws for arbitrary tables, or infer a call list
from an equality of final answers.

## A ticket at a strict prefix

In VerifierRelease with the variables of ReaderReleaseTrace2752, prove

```lean
theorem issued (es : History sz) {v} (hi : Event.issue m v ∈ es)
    (op : opening d r T m = some (z,y)) :
    y ∈ (historyCore d r T es).sd
```

Induct on es. Membership in [] is impossible. In a tail use
(later d r T e (valid d r T es)).grows and its sd inclusion. At
the head issue let c be the previous historyCore. The first equality
of askSign_ok at valid c followed by op identifies the result of
esignLookup T m (etouch d m r T c). Take the first two conclusions
of etouch_props and apply **the last conclusion** of esignLookup_props
to this equality. Its second conjunct is the goal. This accounts for
both varieties of repeated signature. The list need not acquire another
copy of y. There is no condition on v.

Let J es p be the set of b for which some issue m v in es has
opening d r T m = some (z,y) and Draw2754P.read P y = (p,b).
Given es <:+ endHistory, every member of J es p belongs to
gathered P (historyCore d r T endHistory).sd p. Transport the issue
membership along the suffix, apply issued there and use the same y.
Consequently Event.mem_mono with h mapped to ⟨h.val, inclusion h.property⟩
transports Mem over J directly to Mem over the final gathered helpers.

Here is why that is the right set for the channel. At an actual ask
unpack the recorded reverse suffix and discard its four oldest padding
entries. By unpack_record and map_append the result is exactly
es.map (annotate (opening d r T)), including tickets on absent replies.
Induct through this list. A read inserts nothing, an absent opening
inserts nothing, and a present routed opening inserts its read ticket
at its place. Thus at a valid active p the resulting set is J es p
(or a subset if a further record test is made). No current issue is
adjoined on asks. The dummy reads are unframed and update is identity
there. In particular no grant bit in the empty coordinate is needed.

Use the caps A of R9 §3.2. Induct on the finite saturation round
of [the service rule](ReaderServiceRule2752.md). A primitive mate or
terminal send uses its ticket in J and InC.mate or InC.leaf. A unary
step from e+1 to e cases on that membership and weakens the outer
inequality, preserving children. A binary step at j uses InC.join
on the two preceding child zeros at j+1 with bound A j. Old members
survive. The union at stabilization therefore maps to final Mem by
the inclusion above. At row 1 use sites 4o+2α+β and degrees 0…7,
at row 0 sites 2o+α and degrees 1…7 (stored index e−1). Half zero
is fixed and does not by itself imply membership.

## Supplying the records

Off I ∨ L on Keep extract the actual fresh tuple and log, using
[passing queries](ReaderPassingQueries2752.md) for Machine. Take
g to be the Scan2754P game for P with covered = event P, and r,T
the installed starts and decoderP table of that grid. The equations
list_eq and answer_eq reduce by the two branch tests and reverse
history recursion. covered is identity and alarm is the first
injection into η. For present apply [upper recovery](ReaderUpperRecovery2752.md)
to actual reads of the passing list. In particular use the recorded
active draw at HT0. At its recovered active owner the submitted
digest passes decoderP. The message packet is framed, hence cannot
be reassigned as a free deep or gate packet. Its background word
is h at that frame, giving some y. No signed hypothesis occurs here.

For rows use B=A except B 45=13+(last τ).c, where τ is the target
ticket. Use Id at the two oriented sites for equality of the actual
reconstructed operand to the selected label at that degree. Require
the corresponding degree bound, and use False outside these arrays.
The owner gives start in low-bit order. For unary or pair choose the
corresponding occurrence in the passing list. Given its read, take
its earliest uncached ask by prefix agreement. A free packet giving
the required output would give the single-cell alternative of η.
Use the other cases of R9 §3.2 Stage A at that very ask.

* For M identify the selected candidate by output separation among
  examined candidates at this location and the operand equations.
  UniqueM alone only counts matches. Failure of Skipped gives the
  required positive half or quarter predecessor, or both quarter
  zeros for the half join.
* For Q the ordered ring pin identifies both next zeros and the
  submitted ring nonce. Both zeros are released since the indexed
  input event failed.
* For deep packets equality to gen gives the actual one or two
  operands. Failure of the indexed input event gives availability
  for each operand. Keep the full degree-34 terminal value and
  zero-extended degree-35 seed.

Apply the strict-prefix argument to each such availability. Keep Id
as well as Mem. These are the two transitions of PacketRows. There
is no call at zero mate cut and no pair at row 45.

For writer fix the indicated issue and chosen equality. Take the
actual sign step by peeling terminal history until that occurrence.
The least inactive sign contradicts I by fits, so this step is active.
Use its active sign agreement and [linked producer](SignLogLinkedProducer2752.md)
at that execution. The first present opening is the paid entry by
the active sign law, including all skipped and failed trials. The
chosen equality identifies its salt, and d.reply at this same frame
identifies the digest, hence profile, ticket and schedule. Use its
physical packed witness w for the sign evaluation. Common visits
identify the ordered creations with the ones recovered above.
Use the signed part of upper recovery for offsets 46…130, lastTip,
four leaf nonces and the 41 quotient fields by sibling inversion in
encounter order. Given Ends for precisely these rows, its mate part
gives the 46 remaining marks, including incoming equalities at cut
zero. Its active part at 45 gives guard. At row 1 reuse the Q pair
implication at the active endpoint with its actual read to get the
nonce (retain this additional conclusion before projecting to pair).
Salt was already identified. These supply Fields without any inverse
from Mem to Id. This proves SameOpening for each issue, even though
no_issue subsequently excludes such an issue by freshness.

Finally on I ∨ L the specified xsA is empty. Thus release_pair's off
premise is immediate and this branch needs no fictitious Machine.
