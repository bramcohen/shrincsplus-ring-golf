# One issued ticket at two hashes

Conditional pass for writer_of_issued in NonceIssue2752 at
`19424381bcabf6c4199c94ab3d64c6dc34a933f9`. The lookup and
literal comparison are hypotheses. The latter is still a
comparison with the verifier's decoded fields.

## A shared event suffices

Use these opens as in ReaderFirstIssue2752. Keep its implicit
arguments for sz, D, pg, sk, p, t, x and N. This consequence of
first_issue is independent of the payment proof.

~~~lean
theorem issue_agreement {H h : Hash} {m : Message} {v : Option (Signature sz)}
    (outer : ∀ i ≤ N, real pg sk H p t i = (p.machine t).run x i)
    (inner : ∀ i ≤ N, real pg sk h p t i = (p.machine t).run x i)
    (he : Event.issue m v ∈ past p t x N) :
    evalWithAnswerFn H (pg .sign (sk,m)) =
      evalWithAnswerFn h (pg .sign (sk,m))
~~~

Apply first_issue to outer and he and retain the full evaluation
equation. Apply it to inner and he and retain the restricted
evaluation equation. Compose the first with the inverse of the
second. The common intermediate is v, even for a failed signing.
No equality between the extracted times or sign continuations
is required. In writer_of_issued keep the node from either
application and use the other only for its equation.

## Active result and fields

Use all_active at the restricted hash. Its avoidance hypothesis is
clear.2.2 and fits consumes clear.1, clear.2.1 and clear.2.2.
The excluded launch implies w.I by hIL. The actual node therefore
gives a kept z with the restricted evaluation equal to some z.
By the preceding equality the full evaluation has that value.

The chosen salt and present cell reduce opening to some (saltOf d,y)
as in writer_at. Compose lookup in reverse with this calculation
and cancel some. This gives the equality in the direction expected
by bind. From the first projection take the wire salt of z and
substitute z = pack a. The IssueWire layout uses offsets 0 and 64
with widths 64 and 28, exactly the SaltReader application of
Verifier.Locate.salt_pack_cast. Taking ZMod.val reduces both
casts modulo the salt modulus. Both bounds come from the
respective salt indices. Reverse the resulting equality to
supply d.fields.salt.val = a.salt.val. Literals.fields then needs
only Ends S, precisely the remaining implication in SameOpening.
Use the packing equality backwards to rewrite some z in the full
evaluation.

The lookup argument is valid with the terminal scan and matched
table of [AuditReaderMask](AuditReaderMask2752.md). It cannot
itself supply the Literals premise. Neither a second issued
signature nor an unobserved table row identifies d.fields.
