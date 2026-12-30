# A Machine from the winning compiled tree

This discharges the log, freshness, acceptance and verifier transfer
inputs of machine_of_replay without a second replay. Work at the
compiler's actual h, pg, sk, tp, pk with pg.verify equal pointwise to
machinePrograms images2752.verify. Let es be a history containing
all the winning compiled tree's reads and no additional issue events.
This permits reversal and padding by arbitrary reads. Then

```lean
∃ (m : Message) (d : Decoded h m) (log : SigningLog size),
  Machine pg sk h m pk d es (needs d pk) log
```

First prove that the event list of hashTree with any continuation
returning done is exactly the queryList mapped by q ↦ read q (h q).
Induct on the oracle program. A bind with one hash query prepends
that event and recurses on the actual answer. By queryList_bind and
queryList_pure the history of finish at some v is therefore exactly
the verifier's hash history with any constant done continuation.
In particular it contains no issue.

Generalize the claim to playerTree at coin counter i and existing log L.
Require every entry of L to equal its sign evaluation. Require each
issue in es either to occur in L as a log entry or to occur as an
event in the remaining player tree. Require all reads of that tree
to belong to es. Induct on the player's oracle program.

* On coins move to i+1 and keep both invariants. On a hash query use
  the evaluated reply. The head is a read so cannot be an issue, and
  the tail's reads are still included.
* On a sign query append the evaluated entry to L. Old entries persist,
  the new entry satisfies the equation by definition, and the head
  event is exactly the new entry. The tail's reads still belong to es.
* At pure none the result cannot win. At pure (some v), hash_eval
  gives success of checkForgery, hence verification and freshness in
  L. By the event lemma every issue in es is now accounted for in L
  and all verifier reads are in es. Rewrite verification by the
  program equality and evalWithAnswerFn_map. Since the result has type
  Option Unit, isSome implies equality to some (). Apply accepted_iff
  to obtain d, d.encode = v.signature and the accepted candidate.
  Substitute this equality in freshness and the read inclusion and
  apply machine_of_replay.

The top-level specialization uses i = 0 and the empty log. No
assumption on a losing branch or extra hypothesis about deterministic
signing answers is required. Relating the actual service walk to the
reversal with padding remains a separate history equality.
